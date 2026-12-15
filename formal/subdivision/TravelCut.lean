import Travel

/-!
A polygonal chain between two points has a first straight part
disjoint from its remaining chain except for the joining point.
The original chain may backtrack, overlap itself, or have repeated
points. We shorten it by taking the last meeting with its first
closed segment.
-/

namespace Negami.Plane

open Set

variable {S L : Set Point} {x y z : Point} {n : Nat}

/-- Take the last point of a closed obstacle on one directed segment. -/
private theorem last_on_line (cl : IsClosed L) (hit : ∃ w ∈ seg x z, w ∈ L) :
    ∃ w ∈ seg x z, w ∈ L ∧ ∀ v ∈ seg w z, v ∉ L \ {w} := by
  let f : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap x z
  have cont : Continuous f := by
    change Continuous (fun t : ℝ => AffineMap.lineMap x z t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  let D : Set ℝ := Icc 0 1 ∩ f ⁻¹' L
  have compact : IsCompact D := isCompact_Icc.inter_right (cl.preimage cont)
  have range : seg x z = f '' Icc 0 1 := segment_eq_image_lineMap ℝ x z
  have nonempty : D.Nonempty := by
    obtain ⟨w,hw,h⟩ := hit
    rw [range] at hw
    obtain ⟨t,ht,rfl⟩ := hw
    exact ⟨t,ht,h⟩
  obtain ⟨t,ht,last⟩ := compact.exists_isMaxOn nonempty continuousOn_id
  refine ⟨f t,range.symm ▸ mem_image_of_mem f ht.1,ht.2,?_⟩
  have final : seg (f t) z = f '' Icc t 1 := by
    rw [← segment_eq_Icc ht.1.2,image_segment]
    simp [seg,f]
  rw [final]
  rintro _ ⟨u,hu,rfl⟩ h
  have le : u ≤ t := last (show u ∈ D from ⟨⟨ht.1.1.trans hu.1,hu.2⟩,h.1⟩)
  exact h.2 (mem_singleton_iff.mpr (congrArg f (le.antisymm hu.1)))

/-- The part after the last hit avoids the obstacle except for the
hit itself. No extra segment is needed. -/
theorem Travel.cut (h : Travel S x y n) (cl : IsClosed L) (avoid : y ∉ L) :
    Travel (S \ L) x y n ∨
    ∃ w ∈ L, ∃ k ≤ n, Travel (S \ (L \ {w})) w y k := by
  induction h with
  | nil mem => exact .inl (.nil ⟨mem,avoid⟩)
  | @cons x y z m line _ ih =>
    rcases ih avoid with rest | ⟨w,hw,k,b,r⟩
    · by_cases hit : ∃ w ∈ seg x z, w ∈ L
      · obtain ⟨w,hw,hL,after⟩ := last_on_line cl hit
        have sub := (convex_segment x z).segment_subset hw (right_mem_segment ℝ x z)
        refine .inr ⟨w,hL,m+1,le_rfl,.cons ?_ (rest.mono ?_)⟩
        · exact fun v hv => ⟨line (sub hv),after v hv⟩
        · exact fun _ g => ⟨g.1,fun p => g.2 p.1⟩
      · exact .inl (.cons (fun w hw => ⟨line hw,fun p => hit ⟨w,hw,p⟩⟩) rest)
    · exact .inr ⟨w,hw,k,Nat.le_succ_of_le b,r⟩

/-- Split a chain whose endpoints cannot be joined directly in S.
The new initial segment is nondegenerate and its interior and source
are removed from the region allowed for the remaining chain. -/
theorem Travel.split (h : Travel S x y n) (bad : ¬seg x y ⊆ S) :
    ∃ w, w ≠ x ∧ w ≠ y ∧ seg x w ⊆ S ∧
      ∃ m < n, Travel (S \ (seg x w \ {w})) w y m := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    cases h with
    | nil mem =>
      exact (bad (by simpa [seg] using mem)).elim
    | @cons x y z m line tail =>
      have pref {w : Point} (hw : w ∈ seg x z) : seg x w ⊆ seg x z :=
        (convex_segment x z).segment_subset (left_mem_segment ℝ x z) hw
      have avoid : y ∉ seg x z := fun p => bad ((pref p).trans line)
      rcases tail.cut (compact_seg _ _).isClosed avoid with r | ⟨w,hw,k,b,t⟩
      · have nz : z ∈ S \ seg x z := by
          cases r with
          | nil q => exact q
          | cons l _ => exact l (left_mem_segment ℝ _ _)
        exact (nz.2 (right_mem_segment ℝ _ _)).elim
      have lt : k < m + 1 := Nat.lt_succ_of_le b
      by_cases e : w = x
      · subst w
        obtain ⟨u,ux,uy,part,j,small,rest⟩ := ih k lt (t.mono sdiff_subset) bad
        exact ⟨u,ux,uy,part,j,small.trans lt,rest⟩
      refine ⟨w,e,fun eq => avoid (eq ▸ hw),(pref hw).trans line,k,lt,t.mono ?_⟩
      exact fun _ q => ⟨q.1,fun g => q.2 ⟨pref hw g.1,g.2⟩⟩

end Negami.Plane
