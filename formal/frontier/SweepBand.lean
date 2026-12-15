import SweepEuler

/-!
Expansion across a whole block of edges. The two ends of the block
have opposite orders. After the first edge, each further edge closes
a two-dart face. This is the positive case of the transposition lemma.
-/

namespace Negami.Frontier

open List Darts Weights

variable {D : Type} {f : D → D} {a b i : List D}
    {A : List (List D)} {x u : D}

namespace Admits

theorem edge (h : Admits f (cap (a ++ b) A)) (hf : ∀ z, f (f z) = z)
    (nd : (u :: f u :: ((a ++ b) ++ A.flatten)).Nodup) :
    Admits f ((u :: a) :: (b ++ [f u]) :: A) := by
  have ins := h.loop hf rfl nd
  have ins' : Admits f (cap ((u :: a) ++ (b ++ [f u])) A) := by
    simpa only [cons_append, append_assoc, cap_cons] using ins
  simpa only [cap_cons, cap_nonempty (show b ++ [f u] ≠ [] by simp)]
    using ins'.split hf

private theorem attach
    (h : Admits f ([f u] :: (b ++ [f x]) :: (u :: x :: a) :: A))
    (hf : ∀ z, f (f z) = z) :
    Admits f (((b ++ [f x]) ++ [f u]) :: (u :: x :: a) :: A) := by
  obtain ⟨d, p, F, r, s, t⟩ := h
  have around : Cycle p ([f x] ++ b) :=
    cycle_rotate (r.tail.cycle _ mem_cons_self)
  have fromU := chain_cons_iff.mp (cycle_start (r.tail.tail.cycle _ mem_cons_self))
  have ux : p u = x := (cons.inj fromU).1
  have fromX := chain_cons_iff.mp (cycle_start (show Cycle p (f x :: b) from around))
  cases e : b ++ [f x] with
  | nil => simp at e
  | cons z l =>
    rw [e] at r fromX
    have xz : p (f x) = z := (cons.inj fromX).1
    have reaches : Reach (f ∘ p) (f (f u)) (f z) := by
      have walk : Reach (f ∘ p) u ((f ∘ p) ((f ∘ p) u)) := .step (.step .refl)
      simpa [hf,ux,xz] using walk
    have ne : f (f u) ≠ f z := by
      intro eq
      have vz : f u = z := by simpa [hf] using congrArg f eq
      exact r.disjoint (x := f u) mem_cons_self (by simp [vz])
    have mu : f (f u) ∈ d := by
      rw [hf]
      exact r.sub (a := u :: x :: a) (by simp) mem_cons_self
    obtain ⟨F', s', gain⟩ := (s.cut_count mu reaches ne).1
    rw [← face_targets hf] at s'
    have joined : Cycles (swap (f u) z ∘ p) d
        (([f u] ++ z :: l) :: (u :: x :: a) :: A) := r.join_at
    refine ⟨_, _, _, joined.rotate_first, s', ?_⟩
    simp only [length_cons] at t ⊢
    omega

theorem parallel (h : Admits f ((x :: a) :: (b ++ [f x]) :: A))
    (hf : ∀ z, f (f z) = z)
    (nd : (u :: f u :: ((x :: a) ++ ((b ++ [f x]) ++ A.flatten))).Nodup) :
    Admits f ((u :: x :: a) :: ((b ++ [f x]) ++ [f u]) :: A) := by
  have k := edge (a := x :: a) (b := []) (A := (b ++ [f x]) :: A)
    (u := u) (f := f) (by simpa using h) hf (by simpa using nd)
  have j := attach (b := b) (x := x) (u := u) (a := a) (A := A)
    (k.reorder (perm_middle (l₁ := [[f u], b ++ [f x]]) (l₂ := A)).symm) hf
  exact j.reorder (.swap _ _ _)



/-- Replace one cyclic order by two orders joined by a reversed block
of paired darts. Empty blocks and empty sides are permitted. -/
theorem band (h : Admits f (cap (a ++ b) A)) (hf : ∀ z, f (f z) = z)
    (nd : ((i ++ a) ++ ((b ++ (i.map f).reverse) ++ A.flatten)).Nodup) :
    Admits f (cap (i ++ a) (cap (b ++ (i.map f).reverse) A)) := by
  induction i with
  | nil => simpa using h.split hf
  | cons u i ih =>
    have nd' : (u :: f u :: ((i ++ a) ++ ((b ++ (i.map f).reverse) ++ A.flatten))).Nodup := by
      have perm := (perm_middle (a := f u)
        (l₁ := (i ++ a) ++ (b ++ (i.map f).reverse)) (l₂ := A.flatten)).cons u
      simp only [cons_append, map_cons, reverse_cons, append_assoc] at nd perm ⊢
      exact perm.nodup nd
    have k := ih (nodup_cons.mp (nodup_cons.mp nd').2).2
    cases i with
    | nil =>
      simp only [nil_append, map_nil, reverse_nil, append_nil] at nd'
      simpa only [map_cons, map_nil, reverse_cons, reverse_nil, nil_append, cons_append,
        cap_cons, cap_nonempty (show b ++ [f u] ≠ [] by simp)]
        using (h.edge (u := u) hf (by rw [append_assoc]; exact nd'))
    | cons x i =>
      have ne : (b ++ (i.map f).reverse) ++ [f x] ≠ [] := by simp
      simp only [cons_append, map_cons, reverse_cons, ← append_assoc, cap_cons,
        cap_nonempty ne] at k
      have j := parallel (b := b ++ (i.map f).reverse) (a := i ++ a) (u := u)
        k hf (by simpa only [map_cons, reverse_cons, append_assoc, cons_append] using nd')
      have ne' : ((b ++ (i.map f).reverse) ++ [f x]) ++ [f u] ≠ [] := by simp
      simp only [cons_append, map_cons, reverse_cons, ← append_assoc, cap_cons,
        cap_nonempty ne']
      exact j

theorem interval {l r o : List D} (h : Admits f (cap (l ++ o ++ r) A))
    (hf : ∀ z, f (f z) = z)
    (nd : ((l ++ i ++ r) ++ ((o ++ (i.map f).reverse) ++ A.flatten)).Nodup) :
    Admits f (cap (l ++ i ++ r) (cap (o ++ (i.map f).reverse) A)) := by
  have h' : Admits f (cap ((r ++ l) ++ o) A) := by
    rw [append_assoc]
    exact h.turn
  have nd' : ((i ++ (r ++ l)) ++ ((o ++ (i.map f).reverse) ++ A.flatten)).Nodup := by
    rw [← append_assoc i]
    rw [append_assoc l] at nd
    exact (perm_append_comm.append_right _).nodup nd
  have k := h'.band hf nd'
  rw [← append_assoc i] at k
  rw [append_assoc l]
  exact k.turn

end Admits
end Negami.Frontier
