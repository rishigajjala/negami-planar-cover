import ArcDrawing

/-!
# A formulation using Mathlib's SimpleGraph and the real plane

An edge is a continuous curve on the closed real unit interval. Its
interior misses every vertex, and distinct unoriented edges have
disjoint interiors. These conditions suffice even if an individual
edge is allowed to meet itself.
-/
namespace Negami.Plane
open Set

variable {V : Type}

/-- A singleton and three pairs. -/
def K : SimpleGraph (Option (Fin 6)) where
  Adj i j := part i ≠ part j
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

def underlying (G : SimpleGraph V) : Graph V where
  adj := G.Adj
  symm h := h.symm
  loopless _ := G.irrefl

/-- Vertex coordinates, plus a parametrized curve for each ordered
adjacent pair. Nonedges are ignored. -/
def DrawsInPlane (G : SimpleGraph V) : Prop :=
  ∃ (p : V → ℝ × ℝ) (f : V → V → ℝ → ℝ × ℝ), Function.Injective p ∧
    (∀ u v, G.Adj u v → ContinuousOn (f u v) (Icc 0 1) ∧ f u v 0 = p u ∧ f u v 1 = p v) ∧
    (∀ u v, G.Adj u v → ∀ t ∈ Ioo (0:ℝ) 1, ∀ w, f u v t ≠ p w) ∧
    (∀ u v x y, G.Adj u v → G.Adj x y → ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1,
      f u v t = f x y s → (u = x ∧ v = y) ∨ (u = y ∧ v = x))

theorem cover {G : SimpleGraph V} {π : V → Option (Fin 6)} (onto : Function.Surjective π)
    (hoods : ∀ v, Set.BijOn π (G.neighborSet v) (K.neighborSet (π v))) :
    (underlying G).IsCover K1222 π where
  onto := onto
  maps u _ h := (hoods u).1 h
  lift u _ h := (hoods u).2.2 h
  unique u _ _ h k e := (hoods u).2.1 h k e

theorem DrawsInPlane.arcs {G : SimpleGraph V} (d : DrawsInPlane G) :
    ∃ p : V → Point, Nonempty (ArcDrawing (underlying G) p) := by
  obtain ⟨p,f,inj,edges,avoid,separate⟩ := d
  refine ⟨p,⟨⟨inj,fun a => f a.val.1 a.val.2,
    fun a => (edges _ _ a.property).1, fun a => (edges _ _ a.property).2.1,
    fun a => (edges _ _ a.property).2.2, ?_, ?_⟩⟩⟩
  · exact fun a v t lo hi => avoid _ _ a.property t ⟨lo,hi⟩ v
  · intro a b t s lo hi lo' hi' eq
    rcases separate _ _ _ _ a.property b.property t ⟨lo,hi⟩ s ⟨lo',hi'⟩ eq with h | h
    · exact .inl (Subtype.ext (Prod.ext h.1 h.2))
    · exact .inr (Subtype.ext (Prod.ext h.1 h.2))

end Negami.Plane
