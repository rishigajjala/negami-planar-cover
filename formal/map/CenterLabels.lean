import Centers

/-!
Label constraints at a central triangle or square follow from
the four distinct neighbor labels at each corner.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} {H : Peripheral D} {a b c d : D}

/-- At the middle vertex b its two neighbors on the central polygon
and the two incident leaf tips supply the four different rays. -/
structure Corners (a b c x y : Letter) : Prop where
  abc : triple a b x
  across : a ≠ c
  prevAway : x ≠ c
  nextAway : y ≠ a
  tips : x ≠ y

theorem after_labels (_ha : H.Center a) (hb : H.Center b)
    (ab : H.turnBack a = b) (bc : H.turnBack b = c) :
    H.nbr (H.s b) = H.label (H.leaf b) ∧ H.nbr b = H.label c ∧
    H.nbr (H.r b) = H.label a ∧ H.nbr (H.r (H.r b)) = H.label (H.leaf a) := by
  refine ⟨hb.label_leaf.symm,by rw [← bc,H.label_back],?_,?_⟩
  · rw [← ab,H.r_back,H.nbr_m]
  · rw [← ab,H.r_back,leaf,H.lab_f]

theorem corners (ha : H.Center a) (hb : H.Center b) (ab : H.turnBack a = b)
    (bc : H.turnBack b = c) : Corners (H.label a) (H.label b) (H.label c)
      (H.label (H.leaf a)) (H.label (H.leaf b)) := by
  obtain ⟨z,p,q,r⟩ := after_labels ha hb ab bc
  have ⟨i,j,_,_,_,_⟩ := H.nbr_dist b
  have ⟨_,_,_,_,k,l⟩ := H.nbr_dist b
  have g := H.tri_labels hb.right
  rw [H.lab_r,q,r] at g
  rw [p,q] at i
  rw [p,r] at j
  rw [z,q] at k
  rw [z,r] at l
  exact ⟨⟨Ne.symm g.1,Ne.symm g.2.2,Ne.symm g.2.1⟩,Ne.symm i,Ne.symm j,Ne.symm k,l⟩

theorem claw_flip (ha : H.Center a) (hb : H.Center b) (ab : H.turnBack a = b)
    (bc : H.turnBack b = c) (tri : H.tri b = true) :
    opposite (H.label (H.leaf a)) (H.label c) := by
  have o := H.tri_neighbors tri hb.right
  have ⟨_,l,_,r⟩ := after_labels ha hb ab bc
  rw [l,r] at o
  exact ⟨o.1.symm,Ne.symm o.2⟩

namespace Corners

variable {a b c d x y z w : Letter}

theorem diag (p : Corners a b c x y) (q : Corners b c d y z)
    (r : Corners c d a z w) (s : Corners d a b w x) : opposite a c := by
  refine ⟨?_,p.across⟩
  by_cases e : axis a = axis c
  · exact e
  have abx := p.abc
  have bc := q.abc.1
  have cd := r.abc.1
  have daw := s.abc
  have xc : opposite c x := by
    refine ⟨?_,Ne.symm p.prevAway⟩
    obtain ⟨l,m,n⟩ := abx
    unfold axis at l m n bc e ⊢
    omega
  have wc : opposite c w := by
    refine ⟨?_,Ne.symm r.nextAway⟩
    obtain ⟨l,m,n⟩ := daw
    unfold axis at l m n cd e ⊢
    omega
  exact (s.tips ((opposite_unique wc).trans (opposite_unique xc).symm)).elim

theorem opp (p : Corners a b c x y) (q : Corners b c d y z)
    (r : Corners c d a z w) (s : Corners d a b w x) : opposite x y := by
  refine ⟨?_,p.tips⟩
  have e := (p.diag q r s).1
  have ⟨l,m,n⟩ := p.abc
  have ⟨_,i,j⟩ := q.abc
  unfold axis at l m n i j e ⊢
  omega

theorem repeat_tip (p : Corners a b c x y) (q : Corners b c d y z)
    (r : Corners c d a z w) (s : Corners d a b w x) : z = x := by
  have o := p.opp q r s
  have o' := q.opp r s p
  have h : opposite y x := ⟨o.1.symm,Ne.symm o.2⟩
  exact (opposite_unique o').trans (opposite_unique h).symm

end Corners

end Negami.Peripheral
