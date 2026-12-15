import PlaneGraph
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
Identify the graph in the proof with Mathlib's complete multipartite
graph on four parts of sizes 1, 2, 2 and 2. The cover transports across
this isomorphism without changing its domain.
-/

namespace Negami.Plane
open SimpleGraph

abbrev Parts (i : Fin 4) := Fin (if i = 0 then 1 else 2)
abbrev Vertex := (i : Fin 4) × Parts i
abbrev base := completeMultipartiteGraph Parts

def encode : Vertex → KVertex
  | ⟨0,_⟩ => none
  | ⟨1,j⟩ => some (if j.val = 0 then 0 else 1)
  | ⟨2,j⟩ => some (if j.val = 0 then 2 else 3)
  | ⟨3,j⟩ => some (if j.val = 0 then 4 else 5)

theorem encode_bijective : Function.Bijective encode := by
  constructor
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    have inj : ∀ i j k l, encode ⟨i,j⟩ = encode ⟨k,l⟩ →
        (⟨i,j⟩ : Vertex) = ⟨k,l⟩ := by decide
    exact inj _ _ _ _ h
  · intro x
    have onto : ∀ x : KVertex, ∃ i j, encode ⟨i,j⟩ = x := by decide
    obtain ⟨i,j,e⟩ := onto x
    exact ⟨⟨i,j⟩,e⟩

theorem encode_adj (x y : Vertex) : K.Adj (encode x) (encode y) ↔ base.Adj x y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  change part (encode ⟨i,j⟩) ≠ part (encode ⟨k,l⟩) ↔ i ≠ k
  exact (by decide : ∀ i j k l, part (encode ⟨i,j⟩) ≠ part (encode ⟨k,l⟩) ↔ i ≠ k) i j k l

noncomputable def baseIso : base ≃g K :=
  { Equiv.ofBijective encode encode_bijective with map_rel_iff' := encode_adj _ _ }

theorem encode_neighborhoods {V : Type} (G : SimpleGraph V) (π : V → Vertex)
    (hoods : ∀ a, Set.BijOn π (G.neighborSet a) (base.neighborSet (π a))) :
    ∀ a, Set.BijOn (encode ∘ π) (G.neighborSet a) (K.neighborSet ((encode ∘ π) a)) := by
  intro a
  refine ⟨fun b h => (encode_adj _ _).mpr ((hoods a).1 h), ?_, ?_⟩
  · intro x hx y hy eq
    exact (hoods a).2.1 hx hy (encode_bijective.1 eq)
  · intro z hz
    obtain ⟨b,rfl⟩ := encode_bijective.2 z
    obtain ⟨v,mem,eq⟩ := (hoods a).2.2 ((encode_adj _ _).mp hz)
    exact ⟨v,mem,congrArg encode eq⟩

#print axioms baseIso

end Negami.Plane
