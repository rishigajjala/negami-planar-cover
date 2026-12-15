import Std

/-!
# Prices and walks

Integer prices are signed, including before the potential change. A step carries
its actual price, a lower bound over the choices for the same underlying arc,
and an arbitrary payload (e.g. an arc index and a phase). Vertices may already
include the mask. The potential then comes from the underlying token vertex.
-/

namespace Negami.Search

/-- The only inequalities on the two numerical constants used by the search. -/
structure Scale where
  cap : Int
  gamma : Int
  cap_pos : 0 < cap
  gamma_pos : 0 < gamma
  cap_le : cap ≤ 36 * gamma

def paper : Scale where
  cap := 2 * 1610612736
  gamma := 89478486
  cap_pos := by decide
  gamma_pos := by decide
  cap_le := by decide

theorem paper_rounding : paper.gamma = (paper.cap + 35) / 36 := by decide

structure Edge (V L : Type) where
  src : V
  dst : V
  label : L
  price : Int
  lower : Int
  deriving Repr, DecidableEq

variable {V U L : Type}

abbrev Edges (V L : Type) := List (Edge V L)
abbrev Roots (V : Type) := List (V × V)

/-- Edges and vertices may occur any number of times. -/
inductive Walk (G : Edges V L) : V → V → Edges V L → Prop where
  | nil (s : V) : Walk G s s []
  | cons {e : Edge V L} {t : V} {es : Edges V L}
      (he : e ∈ G) (tail : Walk G e.dst t es) : Walk G e.src t (e :: es)

def cost : Edges V L → Int
  | [] => 0
  | e :: es => e.price + cost es

def labels (es : Edges V L) : List L := es.map Edge.label

@[simp] theorem cost_append (es fs : Edges V L) : cost (es ++ fs) = cost es + cost fs := by
  induction es with
  | nil => simp [cost]
  | cons e es ih => simp [cost, ih, Int.add_assoc]

@[simp] theorem labels_append (es fs : Edges V L) :
    labels (es ++ fs) = labels es ++ labels fs := by simp [labels]

variable {G H es fs : Edges V L} {s t u : V} {e : Edge V L}

theorem Walk.mono (w : Walk G s t es) (sub : ∀ a ∈ G, a ∈ H) :
    Walk H s t es := by
  induction w with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (sub _ he) ih

theorem Walk.append (w : Walk G s t es) (q : Walk G t u fs) :
    Walk G s u (es ++ fs) := by
  induction w with
  | nil => exact q
  | cons he _ ih => exact .cons he (ih q)

theorem Walk.map (w : Walk G s t es) (vf : V → U) (ef : Edge V L → Edge U L)
    (src : ∀ a, (ef a).src = vf a.src) (dst : ∀ a, (ef a).dst = vf a.dst) :
    Walk (G.map ef) (vf s) (vf t) (es.map ef) := by
  induction w with
  | nil => exact .nil _
  | @cons a _ _ he _ ih =>
    rw [List.map_cons, ← src a]
    exact .cons (List.mem_map.mpr ⟨a, he, rfl⟩) (by rw [dst]; exact ih)

def Edge.reduce (p : V → Int) (a : Edge V L) : Edge V L :=
  { a with price := a.price + p a.src - p a.dst, lower := a.lower + p a.src - p a.dst }

theorem Walk.reduce (w : Walk G s t es) (p : V → Int) :
    Walk (G.map (Edge.reduce p)) s t (es.map (Edge.reduce p)) :=
  w.map id (Edge.reduce p) (fun _ => rfl) (fun _ => rfl)

theorem Walk.telescope (w : Walk G s t es) (p : V → Int) :
    cost (es.map (Edge.reduce p)) = cost es + p s - p t := by
  induction w with
  | nil => simp [cost]
  | cons _ _ ih => simp only [List.map_cons, cost, Edge.reduce, ih]; omega

@[simp] theorem labels_reduce (p : V → Int) (as : Edges V L) :
    labels (as.map (Edge.reduce p)) = labels as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [labels, Edge.reduce] at ih ⊢

/-- `post` is true just after an angle. The two disjuncts are the angle
and link clauses of (2), respectively, on the reduced lower prices. -/
def Priced (k : Scale) (post : V → Bool) (a : Edge V L) : Prop :=
  a.lower ≤ a.price ∧
  ((post a.src = false ∧ post a.dst = true ∧ k.gamma ≤ a.lower) ∨
   (post a.src = true ∧ post a.dst = false ∧ 0 ≤ a.lower))

def Prices (k : Scale) (post : V → Bool) (graph : Edges V L) : Prop :=
  ∀ a ∈ graph, Priced k post a

variable {k : Scale} {post : V → Bool}

theorem Priced.nonneg (h : Priced k post e) : 0 ≤ e.price := by
  have := k.gamma_pos
  rcases h with ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ <;> omega

theorem Prices.mono (h : Prices k post G) (sub : ∀ a ∈ H, a ∈ G) :
    Prices k post H := fun a ha => h a (sub a ha)

def angles (post : V → Bool) : Edges V L → Nat
  | [] => 0
  | a :: as => if post a.src then angles post as else angles post as + 1

theorem Walk.angle_bound (w : Walk G s t es) (ok : Prices k post G) :
    (angles post es : Int) * k.gamma ≤ cost es := by
  induction w with
  | nil => simp [angles, cost]
  | @cons a _ _ he _ ih =>
    rcases ok a he with ⟨_, ⟨hs, _, _⟩ | ⟨hs, _, _⟩⟩ <;>
      simp [angles, hs, cost, Int.add_mul] <;> omega

theorem Walk.nonneg (w : Walk G s t es) (ok : Prices k post G) :
    0 ≤ cost es := by
  induction w with
  | nil => exact Int.le_refl 0
  | cons he _ ih => exact Int.add_nonneg (ok _ he).nonneg ih

theorem Walk.alternates (w : Walk G s t es) (ok : Prices k post G) :
    es.length + (post t).toNat = 2 * angles post es + (post s).toNat := by
  induction w with
  | nil => simp [angles]
  | @cons a _ _ he _ ih =>
    rcases ok a he with ⟨_, ⟨hs, hd, _⟩ | ⟨hs, hd, _⟩⟩ <;>
      simp [angles, hs, hd] at ih ⊢ <;> omega

theorem Walk.at_most_35 (w : Walk G s t es) (ok : Prices k post G)
    (low : cost es < k.cap) : angles post es ≤ 35 := by
  have h := w.angle_bound ok
  have hcap := k.cap_le
  by_cases hmore : angles post es ≤ 35
  · exact hmore
  have hmul := Int.mul_le_mul_of_nonneg_right
    (show (36 : Int) ≤ (angles post es : Int) by omega) (Int.le_of_lt k.gamma_pos)
  omega

theorem Walk.at_most_70 (w : Walk G s t es) (ok : Prices k post G)
    (low : cost es < k.cap) (same : post s = post t) : es.length ≤ 70 := by
  have h := w.alternates ok
  rw [same] at h
  have := w.at_most_35 ok low
  omega

/-- The exterior bound uses no frame, mask or endpoint tests. -/
theorem exterior_nonneg (w : Walk G s s es) (p : V → Int)
    (ok : Prices k post (G.map (Edge.reduce p))) : 0 ≤ cost es := by
  have h := (w.reduce p).nonneg ok
  rw [w.telescope] at h
  omega

/-!
A ranking function for prefixes, including calls that end on the other
side of the bipartition. Every arc reduces the rank by at least one.
The nonnegative rank at any cheap prefix justifies a depth of 71 even
for a search starting just after an angle.
-/

def rank (k : Scale) (post : V → Bool) (x : V) (spent : Int) : Int :=

  2 * ((k.cap - 1 - spent) / k.gamma) + (if post x then 1 else 0)

def Room (k : Scale) (post : V → Bool) (x : V) (spent : Int) (fuel : Nat) : Prop :=
  rank k post x spent ≤ (fuel : Int)

theorem room_start (k : Scale) (post : V → Bool) (x : V) : Room k post x 0 71 := by
  have bound := k.cap_le
  have := Int.ediv_lt_of_lt_mul k.gamma_pos (show k.cap - 1 - 0 < 36 * k.gamma by omega)
  unfold Room rank
  split <;> omega

variable {spent : Int} {n : Nat}

theorem Priced.decreases (h : Priced k post e) (spent : Int) :
    rank k post e.dst (spent + e.price) < rank k post e.src spent := by
  rcases h with ⟨_, ⟨hs, ht, _⟩ | ⟨hs, ht, _⟩⟩
  · have step := Int.ediv_le_ediv k.gamma_pos
      (show k.cap - 1 - (spent + e.price) + 1 * k.gamma ≤ k.cap - 1 - spent by omega)
    rw [Int.add_mul_ediv_right _ _ (Int.ne_of_gt k.gamma_pos)] at step
    simp only [rank, hs, ht, Bool.false_eq_true, ↓reduceIte]
    omega
  · have step := Int.ediv_le_ediv k.gamma_pos
      (show k.cap - 1 - (spent + e.price) ≤ k.cap - 1 - spent by omega)
    simp only [rank, hs, ht, Bool.false_eq_true, ↓reduceIte]
    omega

theorem Room.next (h : Room k post e.src spent (n + 1)) (ok : Priced k post e) :
    Room k post e.dst (spent + e.price) n := by
  have hd := ok.decreases spent
  unfold Room at *
  omega

theorem Room.stop (h : Room k post e.src spent 0) (ok : Priced k post e) :
    k.cap ≤ spent + e.price := by
  have hd := ok.decreases spent
  unfold Room at h
  by_cases low : spent + e.price < k.cap
  · have := Int.ediv_nonneg (show 0 ≤ k.cap - 1 - (spent + e.price) by omega)
      (Int.le_of_lt k.gamma_pos)
    unfold rank at hd h
    split at hd <;> omega
  · omega

end Negami.Search
