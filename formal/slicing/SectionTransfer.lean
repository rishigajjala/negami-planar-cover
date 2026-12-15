import SectionChange

/-!
Two surviving darts are strictly ordered at the current section.
The same holds for a survivor and any outgoing dart. Each comparison
persists weakly to the next section by the no-reversal condition.
The order of two outgoing darts is already chosen at that section.
-/

namespace Negami.Graph.SectionDrawing

open List

variable {V Y : Type} {G : Graph V} {S : G.SectionDrawing Y}
  {x z : V} {xs : List V} {ds left ins outs right : List G.Dart}

theorem Block.strict (b : S.Block x ds left ins right)
    (p : S.Future (x :: xs)) (a : S.Active (x :: xs) ds)
    {ws : List G.Dart} (cut : ∀ d ∈ ws, d ∈ left ∨ d ∈ right)
    (nd : ws.Nodup) (weak : ws.Pairwise (S.Below x)) :
    ws.Pairwise fun d e => S.ylt (S.h d x) (S.h e x) := by
  apply (pairwise_and_iff.mpr (And.intro (show ws.Pairwise (· ≠ ·) from nd) weak)).imp_of_mem
  intro d e md me h
  obtain ⟨d0,d1⟩ := (b.surviving p a).mp (cut d md)
  obtain ⟨e0,e1⟩ := (b.surviving p a).mp (cut e me)
  exact S.lt_of_below h.2 (fun eq => h.1
    (S.separate d e x (p.earlier d0) (p.first d1) (p.earlier e0) (p.first e1) eq))

theorem Block.changed_order (b : S.Block x ds left ins right)
    (p : S.Future (x :: z :: xs)) (a : S.Active (x :: z :: xs) ds)
    (o : S.Outgoing x (z :: xs) outs) :
    (left ++ outs ++ right).Pairwise (S.Below z) := by
  have pw := a.order _ _ rfl
  have nd := a.nd
  rw [b.cut,pairwise_append,pairwise_append] at pw
  rw [b.cut,nodup_append,nodup_append] at nd
  have l := b.strict p a (fun _ m => Or.inl m) nd.1.1 pw.1.1
  have r := b.strict p a (fun _ m => Or.inr m) nd.2.1 pw.2.1
  have new_height (d : G.Dart) (m : d ∈ outs) : S.h d x = S.y x :=
    ((o.mem d).mp m).1 ▸ S.start d
  let R := fun d e => S.ylt (S.h d x) (S.h e x) ∨ S.Below z d e
  have both : (left ++ outs ++ right).Pairwise R := by
    rw [pairwise_append,pairwise_append]
    refine ⟨⟨l.imp (fun h => Or.inl h),(o.order _ _ rfl).imp (fun h => Or.inr h),?_⟩,
      r.imp (fun h => Or.inl h),?_⟩
    · intro d md e me
      left
      rw [new_height _ me]
      exact b.low _ md
    · intro d md e me
      left
      rcases mem_append.mp md with m|m
      · exact S.y_trans _ _ _ (b.low _ m) (b.high _ me)
      · rw [new_height _ m]
        exact b.high _ me
  apply both.imp_of_mem
  intro d e md me h
  obtain ⟨d0,d1⟩ := (b.changed_mem p a o d).mp md
  obtain ⟨e0,e1⟩ := (b.changed_mem p a o e).mp me
  exact h.elim (S.ordered d e x z (p.first mem_cons_self)
    (p.started d0) (p.tail.later d1) (p.started e0) (p.tail.later e1)) id

theorem Block.change (b : S.Block x ds left ins right)
    (p : S.Future (x :: xs)) (a : S.Active (x :: xs) ds) (o : S.Outgoing x xs outs) :
    S.Active xs (left ++ outs ++ right) := by
  refine ⟨b.changed_nd p a o,b.changed_mem p a o,?_⟩
  intro z zs e
  subst xs
  exact b.changed_order p a o

end Negami.Graph.SectionDrawing
