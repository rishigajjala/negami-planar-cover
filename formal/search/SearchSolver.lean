import SearchDistances
import SearchSegments

/-!
# Initial charges and concrete solvers

The seed list may contain several charges at the same vertex. Taking the
minimum against the cap handles all such ties and vertices not in the list.
Distances to a goal are computed on reversed arcs at unchanged prices.
The two-stage initialization for the last mode uses the incoming and outgoing
segment bounds before charging the two rounded-down halves.
-/

namespace Negami.Search.Relax

variable {V L A : Type} {k : Scale} {G C : Edges V L} {d : V → Int}
  {items : List A} {bank : A → V} {charge : A → Int} {x : V}

def mirror (a : Edge V L) : Edge V L := {a with src := a.dst, dst := a.src}

def reversed (G : Edges V L) := G.map mirror

theorem Weights.reversed (ok : Weights G) : Weights (reversed G) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  exact ok e he

theorem as_reverse (hf : Forward (reversed G) d) : Reverse G d := by
  intro a ha
  rw [Int.add_comm]
  exact hf (mirror a) (List.mem_map.mpr ⟨a, ha, rfl⟩)

abbrev Engine (V L : Type) := Scale → Edges V L → (V → Int) → V → Int

def Exact (run : Engine V L) : Prop :=
  ∀ {k : Scale} {G : Edges V L} {d : V → Int},
    Weights G → Bounded k d → Solution k G d (run k G d)

variable {run : Engine V L} [DecidableEq V]

theorem queue_exact : Exact (queue : Engine V L) :=
  fun ok h => queue_spec ok h

theorem passes_exact : Exact (passes : Engine V L) :=
  fun ok h => passes_spec ok h

def seed (k : Scale) (bank : A → V) (charge : A → Int) : List A → V → Int
  | [], _ => k.cap
  | a :: as, x =>
    if bank a = x then min (charge a) (seed k bank charge as x)
    else seed k bank charge as x

theorem seed_bounded (k : Scale) (bank : A → V) (nn : ∀ a ∈ items, 0 ≤ charge a) :
    Bounded k (seed k bank charge items) := by
  intro x
  induction items with
  | nil => exact ⟨Int.le_of_lt k.cap_pos, Int.le_refl _⟩
  | cons a as ih =>
    have := nn a List.mem_cons_self
    specialize ih (fun e he => nn e (List.mem_cons_of_mem _ he))
    rw [seed]
    split <;> omega

theorem seed_le (k : Scale) (bank : A → V) (charge : A → Int) {a : A} (ha : a ∈ items) :
    seed k bank charge items (bank a) ≤ charge a := by
  induction items with
  | nil => simp at ha
  | cons e es ih =>
    rw [seed]
    rcases List.mem_cons.mp ha with rfl | mem
    · simp only [↓reduceIte]; omega
    · have := ih mem
      split <;> omega

theorem seed_attained (low : seed k bank charge items x < k.cap) :
    ∃ a ∈ items, bank a = x ∧ charge a = seed k bank charge items x := by
  induction items with
  | nil => simp [seed] at low
  | cons a as ih =>
    by_cases use : bank a = x ∧ charge a ≤ seed k bank charge as x
    · exact ⟨a, List.mem_cons_self, use.1, by rw [seed, ite_eq_left use.1]; omega⟩
    · have eq : seed k bank charge (a :: as) x = seed k bank charge as x := by
        rw [seed]
        split
        · next e => have : ¬charge a ≤ seed k bank charge as x := fun le => use ⟨e, le⟩
                    omega
        · rfl
      rw [eq] at low ⊢
      obtain ⟨e, he, w⟩ := ih low
      exact ⟨e, List.mem_cons_of_mem _ he, w⟩

theorem zero_bounded (k : Scale) (bank : A → V) (items : List A) :
    Bounded k (seed k bank (fun _ => 0) items) :=
  seed_bounded k bank (fun _ _ => Int.le_refl _)

def distances (run : Engine V L) (k : Scale) : Solver V L :=
  fun R G => ⟨run k G (seed k Prod.fst (fun _ => 0) R),
    run k (reversed G) (seed k Prod.snd (fun _ => 0) R)⟩

theorem distances_valid (exactRun : Exact run) (ok : Weights G) (k : Scale) (R : Roots V) :
    (distances run k R G).Valid R G := by
  have f := exactRun ok (zero_bounded k Prod.fst R)
  have b := exactRun ok.reversed (zero_bounded k Prod.snd R)
  refine ⟨⟨f.valid, as_reverse b.valid, fun a _ => (b.bounded a.dst).1⟩, ?_⟩
  intro r hr
  exact ⟨Int.le_trans (f.seed _) (seed_le k _ _ hr), Int.le_trans (b.seed _) (seed_le k _ _ hr)⟩

def preliminary (run : Engine V L) (k : Scale) (G C : Edges V L) : Dists V :=
  ⟨run k G (seed k Edge.dst (fun _ => 0) C),
   run k (reversed G) (seed k Edge.src Edge.price C)⟩

def incoming (k : Scale) (C : Edges V L) (first : Dists V) : V → Int :=
  seed k Edge.dst (fun a => first.f a.src + a.price) C

def secondary (run : Engine V L) (k : Scale) (G C : Edges V L)
    (first : Dists V) (into : V → Int) : Dists V :=
  ⟨run k G (seed k Edge.dst (fun a => into a.dst / 2) C),
   run k (reversed G) (seed k Edge.src (fun a => a.price + first.b a.dst / 2) C)⟩

def halves (run : Engine V L) (k : Scale) (G C : Edges V L) : Halves V :=
  let first := preliminary run k G C
  let into := incoming k C first
  ⟨first, into, secondary run k G C first into⟩

theorem halves_valid (exactRun : Exact run) (ok : Weights G) (cl : Weights C) (k : Scale) :
    (halves run k G C).Valid G C := by
  let first := preliminary run k G C
  let into := incoming k C first
  have f := exactRun ok (zero_bounded k Edge.dst C)
  have b := exactRun ok.reversed
    (seed_bounded k Edge.src (charge := Edge.price) (fun a ha => (cl a ha).2))
  have ib : Bounded k into := seed_bounded k Edge.dst (fun a ha =>
      Int.add_nonneg (f.bounded a.src).1 (cl a ha).2)
  have f' := exactRun ok (seed_bounded k Edge.dst (items := C)
    (charge := fun a => into a.dst / 2) (fun a _ => by have := ib a.dst; omega))
  have b' := exactRun ok.reversed (seed_bounded k Edge.src (items := C)
    (charge := fun a => a.price + first.b a.dst / 2) (fun a ha => by
      have := (cl a ha).2
      have nn : 0 ≤ first.b a.dst := (b.bounded a.dst).1
      omega))
  refine ⟨f.valid, as_reverse b.valid, ?_, ?_, ?_,
    ⟨f'.valid, as_reverse b'.valid, fun a _ => (b'.bounded a.dst).1⟩, ?_, ?_⟩
  · intro a ha
    exact Int.le_trans (f.seed _) (seed_le k _ _ ha)
  · intro a ha
    exact Int.le_trans (b.seed _) (seed_le k _ _ ha)
  · intro a ha
    exact seed_le k Edge.dst (fun e => first.f e.src + e.price) ha
  · intro a ha
    exact Int.le_trans (f'.seed _) (seed_le k _ _ ha)
  · intro a ha
    exact Int.le_trans (b'.seed _) (seed_le k _ _ ha)

end Negami.Search.Relax
