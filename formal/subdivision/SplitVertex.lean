import SplitDarts

/-!
A rotation at the inserted vertex is forced. The two outgoing darts
there form one additional vertex cycle.
-/

namespace Negami.Graph.SplitEdge

open List Darts Weights

variable {V W : Type} {G : Graph V} {H : Graph W} (S : G.SplitEdge H)

noncomputable def back (d : G.Dart) := H.flip (S.lift d)

theorem back_new {d : G.Dart} (c : S.Cut d) : ¬ S.Old (S.back d) :=
  fun p => p (S.split_dest c)

theorem back_inj {d e : G.Dart} (h : S.back d = S.back e) : d = e :=
  S.lift_inj (congrArg H.flip h)

theorem opposite_back (d : G.Dart) : S.back (G.flip d) ≠ S.back d :=
  fun e => G.flip_ne d (S.back_inj e)

theorem old_flip {a : H.Dart} (n : ¬ S.Old a) : S.Old (H.flip a) := by
  have src : a.val.1 = S.point := Classical.byContradiction n
  intro dst
  have edge := a.property
  change a.val.2 = S.point at dst
  rw [src,dst] at edge
  exact H.loopless _ edge

theorem new_form {a : H.Dart} (n : ¬ S.Old a) :
    ∃ d : G.Dart, S.Cut d ∧ a = S.back d := by
  obtain ⟨d,e⟩ := S.covered (S.old_flip n)
  refine ⟨d,?_,congrArg H.flip e.symm⟩
  apply Classical.byContradiction
  intro c
  have h : S.lift (G.flip d) = a := by rw [S.lift_flip c,e,H.flip_flip]
  exact n (h ▸ S.old_lift _)

theorem new_cases {a : H.Dart} (n : ¬ S.Old a) {d : G.Dart} (c : S.Cut d) :
    a = S.back d ∨ a = S.back (G.flip d) := by
  obtain ⟨e,ce,rfl⟩ := S.new_form n
  rcases c with rfl|rfl <;> rcases ce with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl rfl

variable (R : H.Rotation)

theorem rotate_source (a : H.Dart) : a.val.1 = (R.rot a).val.1 :=
  (R.cyclic a _).mp (.step .refl)

theorem old_rot (a : H.Dart) : S.Old (R.rot a) ↔ S.Old a := by
  unfold Old
  rw [← rotate_source]

theorem stable : Stable R.rot R.darts S.Old :=
  fun a _ => (S.old_rot R a).symm

private theorem forced_move {a b : H.Dart} (same : a.val.1 = b.val.1)
    (different : b ≠ a) : R.rot a ≠ a := by
  intro eq
  have t := (R.cyclic _ _).mpr same
  have fixed : ∀ d, Reach R.rot a d → d = a := by
    intro d r
    induction r with
    | refl => rfl
    | step _ ih => rw [ih,eq]
  exact different (fixed b t)

theorem swap {d : G.Dart} (c : S.Cut d) :
    R.rot (S.back d) = S.back (G.flip d) := by
  have ne : ¬ S.Old (R.rot (S.back d)) :=
    fun p => S.back_new c ((S.old_rot R _).mp p)
  apply (S.new_cases ne c).resolve_left
  exact forced_move R ((S.split_dest c).trans (S.split_dest ((S.cut_flip _).mpr c)).symm)
    (S.opposite_back d)

noncomputable def extra := [S.back S.edge,S.back (G.flip S.edge)]

theorem extra_cycles :
    Cycles R.rot (select (fun a => ¬ S.Old a) R.darts) [S.extra] := by
  have c : S.Cut S.edge := .inl rfl
  have k : S.Cut (G.flip S.edge) := .inr rfl
  have pair : S.extra.Nodup := by
    simp [extra,Ne.symm (S.opposite_back S.edge)]
  have nd : (select (fun a => ¬ S.Old a) R.darts).Nodup := R.once.sublist filter_sublist
  refine ⟨nd,?_,?_⟩
  · rw [flatten_singleton]
    apply (perm_ext_iff_of_nodup pair nd).mpr
    intro a
    rw [mem_select]
    simp only [extra,mem_cons,not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨R.all _,S.back_new c⟩
      · exact ⟨R.all _,S.back_new k⟩
    · exact fun h => S.new_cases h.2 c
  · intro a m
    obtain rfl := mem_singleton.mp m
    refine ⟨by simp [extra],S.back S.edge,?_⟩
    apply Chain.cons
    rw [S.swap R c]
    apply Chain.cons
    rw [S.swap R k,G.flip_flip]
    exact .nil _

end Negami.Graph.SplitEdge
