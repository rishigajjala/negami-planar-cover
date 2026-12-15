import SweepCycles

/-!
Euler accounting for a sequence of vertex expansions. The vertices of
a partial map are given as circular lists, with empty lists omitted. A
vertex split can cost one face and adds one vertex. Inserting a loop
provides two new face cycles before one transposition, so it adds at
least one face in net. Together these moves expand a vertex across a
new edge.
-/

namespace Negami.Frontier

open List Darts Weights

variable {D : Type} {p f : D → D} {d a b u v : List D}
    {A B F : List (List D)} {x y : D}

/-- Prepend a vertex if its rotation has at least one dart. -/
def cap : List D → List (List D) → List (List D)
  | [], A => A
  | x :: a, A => (x :: a) :: A

@[simp] theorem cap_nil (A : List (List D)) : cap [] A = A := rfl
@[simp] theorem cap_cons (x : D) (a : List D) (A : List (List D)) :
    cap (x :: a) A = (x :: a) :: A := rfl

theorem cap_nonempty (h : a ≠ []) : cap a A = a :: A := by
  cases a <;> simp_all

@[simp] theorem cap_flatten (a : List D) (A : List (List D)) :
    (cap a A).flatten = a ++ A.flatten := by cases a <;> rfl

/-- The prescribed rotations have positive Euler characteristic
whenever the support contains an edge. -/
def Admits (f : D → D) (A : List (List D)) : Prop :=
  ∃ d p F, Cycles p d A ∧ Cycles (f ∘ p) d F ∧
    (0 < d.length → d.length / 2 < A.length + F.length)

namespace Admits

theorem empty (f : D → D) : Admits f [] :=
  ⟨[], id, [], ⟨by simp, .rfl, by simp⟩, ⟨by simp, .rfl, by simp⟩, by simp⟩

theorem nodup (h : Admits f A) : A.flatten.Nodup := by
  obtain ⟨_, _, _, h, _⟩ := h
  exact h.flat

theorem reorder (h : Admits f A) (e : A ~ B) : Admits f B := by
  obtain ⟨d, p, F, r, s, t⟩ := h
  exact ⟨d, p, F, r.reorder e, s, by rw [← e.length_eq]; exact t⟩

theorem turn (h : Admits f (cap (a ++ b) A)) : Admits f (cap (b ++ a) A) := by
  by_cases ha : a ++ b = []
  · obtain ⟨rfl,rfl⟩ := append_eq_nil_iff.mp ha
    exact h
  have hb : b ++ a ≠ [] := fun e => ha (perm_append_comm.trans (Perm.of_eq e)).eq_nil
  rw [cap_nonempty ha] at h
  rw [cap_nonempty hb]
  obtain ⟨d, p, F, r, s, t⟩ := h
  exact ⟨d, p, F, r.rotate_first, s, t⟩

theorem split (h : Admits f (cap (a ++ b) A)) (hf : ∀ z, f (f z) = z) :
    Admits f (cap a (cap b A)) := by
  cases a with
  | nil => exact h
  | cons x a =>
    cases b with
    | nil => simpa using h
    | cons y b =>
      obtain ⟨d, p, F, r, s, t⟩ := h
      have hx : x ∈ d := r.sub (a := (x :: a) ++ y :: b) mem_cons_self (by simp)
      have hy : y ∈ d := r.sub (a := (x :: a) ++ y :: b) mem_cons_self (by simp)
      obtain ⟨F', s', cost⟩ := s.face_lower hf hx hy r.on
      refine ⟨_, _, _, r.cut_at, s', ?_⟩
      simp only [cons_append, cap_cons, length_cons] at t ⊢
      omega

/-- Add the two ends of a loop around a single cyclic interval. -/
theorem loop (h : Admits f (cap a A)) (hf : ∀ z, f (f z) = z)
    (xy : f x = y) (nd : (x :: y :: (a ++ A.flatten)).Nodup) :
    Admits f ((x :: (a ++ [y])) :: A) := by
  obtain ⟨d, p, F, r, s, t⟩ := h
  have e : a ++ A.flatten ~ d := by simpa only [cap_flatten] using r.cover
  have nd' := (e.cons y |>.cons x).nodup nd
  have yx : f y = x := by rw [← xy, hf]
  cases a with
  | nil =>
    obtain ⟨q, r', s'⟩ := r.paired s nd' xy yx
    refine ⟨_, _, _, r', s', ?_⟩
    simp only [cap_nil, length_cons] at t ⊢
    omega
  | cons z a =>
    have nd'' := (Perm.swap y x d).nodup nd'
    obtain ⟨q, r', s'⟩ := r.paired s nd'' yx xy
    have mz : z ∈ y :: x :: d :=
      mem_cons_of_mem _ (mem_cons_of_mem _ (e.subset (by simp)))
    obtain ⟨F', s'', cost⟩ := s'.face_lower hf (x := y) mem_cons_self mz r'.on
    have u : Cycles (swap y z ∘ q) (y :: x :: d) (([y] ++ x :: z :: a) :: A) :=
      r'.join_at
    refine ⟨_, _, _, u.rotate_first, s'', ?_⟩
    have pos := e.length_eq
    simp only [cap_cons, length_cons, length_append] at pos cost t ⊢
    omega

end Admits

end Negami.Frontier
