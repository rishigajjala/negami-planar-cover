import SearchRaw
import SearchSolver

/-!
# Direct version of the two searches

These are executable definitions with no candidate-distance parameters or
fallbacks. The initial distances use a queue and each bisection uses full
scans. A true answer means the verifier would reject the certificate.
The equivalence theorems below concern unpruned witnesses at signed prices.
-/

namespace Negami.Search.Direct

open Relax

variable {V L P : Type} {k : Scale} {post : V → Bool} {F : Frames P L}
  {R : Roots V} {G C : Edges V L} {pass : Trail P L → Bool}
  [DecidableEq V]

def bisect (k : Scale) (leaf : Leaf V L) : Nat → Roots V → Edges V L → Bool
  | 0, _, _ => false
  | n + 1, pairs, arcs =>
    if pairs.isEmpty || arcs.isEmpty then false else
    let d := distances passes k pairs arcs
    let keep := d.keep k pairs
    let live := d.live k arcs
    match keep with
    | [] => false
    | [r] => leaf r live d.b
    | _ :: _ :: _ =>
      let i := keep.length / 2
      bisect k leaf n (keep.take i) live || bisect k leaf n (keep.drop i) live

theorem bisect_eq (leaf : Leaf V L) (n : Nat) (R : Roots V) (ok : Weights G) :
    bisect k leaf n R G = divide k (distances passes k) leaf n R G := by
  induction n generalizing R G with
  | zero => rfl
  | succ n ih =>
    rw [bisect, divide]
    have good := distances_valid passes_exact ok k R
    rw [Dists.checked_eq good]
    by_cases empty : G.isEmpty = true
    · simp [empty]
    cases R with
    | nil => simp [empty, Dists.keep]
    | cons r rs =>
      let d := distances passes k (r :: rs) G
      have sub : Weights (d.live k G) := fun a ha => ok a (List.mem_filter.mp ha).1
      simp only [List.isEmpty_cons, Bool.false_or, empty, Bool.false_eq_true, ↓reduceIte]
      generalize (distances passes k (r :: rs) G).keep k (r :: rs) = keep
      cases keep with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys =>
          have big : ¬(x :: y :: ys).length ≤ 1 := by simp
          simp only [big, ↓reduceIte]
          rw [ih _ sub, ih _ sub]

theorem distances_eq (ok : Weights G) (k : Scale) (R : Roots V) :
    distances queue k R G = distances passes k R G := by
  unfold distances
  rw [queue_eq_passes ok (zero_bounded k Prod.fst R),
      queue_eq_passes ok.reversed (zero_bounded k Prod.snd R)]

variable [DecidableEq P]

def ordinary (k : Scale) (F : Frames P L) (R : Roots V) (G : Edges V L) : Bool :=
  let d := distances queue k R G
  let live := d.initial k G
  let roots := endpoints live R
  bisect k (Memo.leaf k F) roots.length roots live

def many (k : Scale) (F : Frames P L) (pass : Trail P L → Bool) (G C : Edges V L) : Bool :=
  let h := halves queue k G C
  let live := h.final.initial k G
  let cl := h.closes k C
  let R := Layer.roots cl
  bisect k (Trace.leaf k F pass) R.length R (Layer.graph live cl)

theorem ordinary_eq (ok : Prices k post G) :
    ordinary k F R G = Negami.Search.ordinary k F (distances passes k) R G := by
  unfold ordinary Negami.Search.ordinary
  rw [distances_eq (weights ok), Dists.checked_eq (distances_valid passes_exact (weights ok) k R)]
  exact bisect_eq _ _ _ (fun a ha => weights ok a (List.mem_filter.mp ha).1)

theorem many_eq (ok : Prices k post G) (cl : Prices k post C) :
    many k F pass G C =
    Negami.Search.many k F pass (distances passes k) (halves queue k G C) G C := by
  unfold many Negami.Search.many
  rw [Halves.checked_eq (halves_valid queue_exact (weights ok) (weights cl) k)]
  exact bisect_eq _ _ _ (weights (Layer.prices
    (ok.mono (fun _ ha => (List.mem_filter.mp ha).1))
    (cl.mono (fun _ ha => (List.mem_filter.mp ha).1))))

theorem ordinary_iff (ok : Prices k post G) (sep : ∀ r ∈ R, r.1 ≠ r.2) :
    ordinary k F R G = true ↔ OrdinaryWitness k F R G := by
  rw [ordinary_eq ok]
  exact Negami.Search.ordinary_iff _ ok sep

theorem many_iff (ok : Prices k post G) (cl : Prices k post C) :
    many k F pass G C = true ↔ ManyWitness k F pass G C := by
  rw [many_eq ok cl]
  exact Negami.Search.many_iff _ _ ok cl

theorem ordinary_raw_iff (p : V → Int) (ok : Prices k post (G.map (Edge.reduce p)))
    (sep : ∀ r ∈ R, r.1 ≠ r.2) (same : ∀ r ∈ R, p r.1 = p r.2) :
    ordinary k F R (G.map (Edge.reduce p)) = true ↔ OrdinaryWitness k F R G := by
  rw [ordinary_eq ok]
  exact Negami.Search.ordinary_raw_iff _ p ok sep same

theorem many_raw_iff (p : V → Int) (ok : Prices k post (G.map (Edge.reduce p)))
    (cl : Prices k post (C.map (Edge.reduce p))) :
    many k F pass (G.map (Edge.reduce p)) (C.map (Edge.reduce p)) = true ↔
      ManyWitness k F pass G C := by
  rw [many_eq ok cl]
  exact Negami.Search.many_raw_iff _ _ p ok cl

end Negami.Search.Direct
