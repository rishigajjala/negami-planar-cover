import Subdivision
import DartReturn

/-!
The old directed edges correspond to the new darts based at old
vertices. For a split edge take the first of the two new segments.
The two remaining darts are based at the inserted point.
-/

namespace Negami.Graph.SplitEdge

open List Darts

variable {V W : Type} {G : Graph V} {H : Graph W} (S : G.SplitEdge H)

theorem ends_ne : S.edge.val.1 ≠ S.edge.val.2 := by
  intro e
  have a := S.edge.property
  rw [e] at a
  exact G.loopless _ a

def Cut (d : G.Dart) := d = S.edge ∨ d = G.flip S.edge

theorem cut_flip (d : G.Dart) : S.Cut (G.flip d) ↔ S.Cut d := by
  constructor
  · rintro (e|e)
    · exact .inr (congrArg G.flip e)
    · exact .inl (congrArg G.flip e)
  · rintro (rfl|rfl)
    · exact .inr rfl
    · exact .inl rfl

theorem cut_source {d e : G.Dart} (a : S.Cut d) (b : S.Cut e)
    (same : d.val.1 = e.val.1) : d = e := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · rfl
  · exact (S.ends_ne same).elim
  · exact (S.ends_ne same.symm).elim
  · rfl

noncomputable def dest (d : G.Dart) : W := by
  classical
  exact if S.Cut d then S.point else S.embed d.val.2

theorem split_dest {d : G.Dart} (c : S.Cut d) : S.dest d = S.point := by simp [dest,c]
theorem same_dest {d : G.Dart} (c : ¬ S.Cut d) : S.dest d = S.embed d.val.2 := by
  simp [dest,c]

theorem image_adj (d : G.Dart) : H.adj (S.embed d.val.1) (S.dest d) := by
  by_cases c : S.Cut d
  · rw [S.split_dest c]
    apply H.symm
    apply (S.new_adj _).mpr
    rcases c with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  rw [S.same_dest c,S.old_adj]
  exact ⟨d.property,fun e => c (.inl (Subtype.ext e)),fun e => c (.inr (Subtype.ext e))⟩

noncomputable def lift (d : G.Dart) : H.Dart := ⟨(S.embed d.val.1,S.dest d),S.image_adj d⟩

@[simp] theorem lift_src (d : G.Dart) : (S.lift d).val.1 = S.embed d.val.1 := rfl
@[simp] theorem lift_dst (d : G.Dart) : (S.lift d).val.2 = S.dest d := rfl

theorem lift_inj {d e : G.Dart} (eq : S.lift d = S.lift e) : d = e := by
  have src : d.val.1 = e.val.1 := S.inj _ _ (congrArg (fun a => a.val.1) eq)
  have dst : S.dest d = S.dest e := congrArg (fun a => a.val.2) eq
  by_cases a : S.Cut d <;> by_cases b : S.Cut e
  · exact S.cut_source a b src
  · rw [S.split_dest a,S.same_dest b] at dst
    exact (S.fresh _ dst.symm).elim
  · rw [S.same_dest a,S.split_dest b] at dst
    exact (S.fresh _ dst).elim
  · rw [S.same_dest a,S.same_dest b] at dst
    exact Subtype.ext (Prod.ext src (S.inj _ _ dst))

theorem lift_flip {d : G.Dart} (c : ¬ S.Cut d) : S.lift (G.flip d) = H.flip (S.lift d) := by
  have g : ¬ S.Cut (G.flip d) := fun h => c ((S.cut_flip _).mp h)
  apply Subtype.ext
  change (S.embed d.val.2,S.dest (G.flip d)) = (S.dest d,S.embed d.val.1)
  rw [S.same_dest g,S.same_dest c]
  rfl

def Old (d : H.Dart) : Prop := d.val.1 ≠ S.point

theorem old_lift (d : G.Dart) : S.Old (S.lift d) := S.fresh _

theorem covered {a : H.Dart} (h : S.Old a) : ∃ d, S.lift d = a := by
  rcases a with ⟨⟨x,y⟩,adj⟩
  obtain ⟨u,rfl⟩ := (S.onto x).resolve_left h
  rcases S.onto y with rfl|⟨v,rfl⟩
  · rcases (S.new_adj _).mp (H.symm adj) with rfl|rfl
    · refine ⟨S.edge,Subtype.ext (Prod.ext rfl (S.split_dest (.inl rfl)))⟩
    · refine ⟨G.flip S.edge,Subtype.ext (Prod.ext rfl (S.split_dest (.inr rfl)))⟩
  · obtain ⟨e,p,q⟩ := (S.old_adj _ _).mp adj
    let d : G.Dart := ⟨(u,v),e⟩
    have n : ¬ S.Cut d := by
      rintro (a|a)
      · exact p (congrArg Subtype.val a)
      · exact q (congrArg Subtype.val a)
    exact ⟨d,Subtype.ext (Prod.ext rfl (S.same_dest n))⟩

/-- The value off the retained set is immaterial. -/
noncomputable def drop (a : H.Dart) : G.Dart := by
  classical
  exact if h : S.Old a then (S.covered h).choose else S.edge

theorem lift_drop {a : H.Dart} (h : S.Old a) : S.lift (S.drop a) = a := by
  simp [drop,h,(S.covered h).choose_spec]

@[simp] theorem drop_lift (d : G.Dart) : S.drop (S.lift d) = d :=
  S.lift_inj (S.lift_drop (S.old_lift d))

theorem drop_inj {a b : H.Dart} (ha : S.Old a) (hb : S.Old b) (eq : S.drop a = S.drop b) :
    a = b := by rw [← S.lift_drop ha,← S.lift_drop hb,eq]

end Negami.Graph.SplitEdge
