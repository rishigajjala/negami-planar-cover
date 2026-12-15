import DartCycles

/-!
# Finite planar covers in the rotation-system convention

An undirected graph is a symmetric irreflexive adjacency relation. Its
darts are ordered adjacent pairs. A rotation is one cycle on all darts
with a given initial vertex. Face circuits are the cycles of rotation
followed by reversal. We use the usual Euler condition on these counts
for planarity. Isolated vertices may be ignored throughout. Every vertex
of a cover of the graph below has incident edges.
-/
namespace Negami

open List Darts

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬adj x x

/-- The four partite classes are {none}, {0,1}, {2,3}, {4,5}, with
the latter six names understood as values of the constructor some. -/
abbrev KVertex := Option (Fin 6)

def part : KVertex → Nat
  | none => 3
  | some i => i.val / 2

def K1222 : Graph KVertex where
  adj a b := part a ≠ part b
  symm h := Ne.symm h
  loopless _ := fun h => h rfl

namespace Graph

variable {V W : Type} (G : Graph V) (H : Graph W)

/-- Surjectivity on vertices and a bijection from each neighborhood
onto the neighborhood of its image. -/
structure IsCover (π : V → W) : Prop where
  onto : ∀ b, ∃ x, π x = b
  maps : ∀ x y, G.adj x y → H.adj (π x) (π y)
  lift : ∀ x b, H.adj (π x) b → ∃ y, G.adj x y ∧ π y = b
  unique : ∀ x y z, G.adj x y → G.adj x z → π y = π z → y = z

abbrev Dart := {e : V × V // G.adj e.1 e.2}

def flip (a : G.Dart) : G.Dart := ⟨(a.val.2,a.val.1), G.symm a.property⟩

theorem flip_flip (a : G.Dart) : G.flip (G.flip a) = a := rfl

theorem flip_ne (a : G.Dart) : G.flip a ≠ a := by
  intro e
  have same : a.val.2 = a.val.1 := congrArg (fun b : G.Dart => b.val.1) e
  have adj := a.property
  rw [same] at adj
  exact G.loopless _ adj

/-- Usual graph reachability, including the walk of length zero. -/
inductive Walk (v : V) : V → Prop where
  | refl : Walk v v
  | step {x y} : Walk v x → G.adj x y → Walk v y

/-- A single dart for each component containing an edge. -/
def Representatives (cs : List G.Dart) : Prop :=
  cs.Pairwise (fun x y => ¬G.Walk x.val.1 y.val.1) ∧
  ∀ x : G.Dart, ∃ y ∈ cs, G.Walk y.val.1 x.val.1

/-- An explicit finite enumeration of darts and a permutation of them
whose orbits are precisely the sets of darts out of each vertex. -/
structure Rotation where
  darts : List G.Dart
  once : darts.Nodup
  all : ∀ x, x ∈ darts
  rot : G.Dart → G.Dart
  perm : On rot darts
  cyclic : ∀ x y, Reach rot x y ↔ x.val.1 = y.val.1

namespace Rotation

variable {G} (R : G.Rotation)

theorem flip_perm : On G.flip R.darts := by
  apply perm_of_size
  · exact Darts.nodup_map R.once fun x _ y _ e => congrArg G.flip e
  · exact fun _ _ => R.all _
  · exact length_map _

def face : G.Dart → G.Dart := G.flip ∘ R.rot

theorem face_perm : On R.face R.darts := R.flip_perm.comp R.perm

/-- Cycle counts are independent of the chosen decompositions by
Darts.Cycles.length_eq. -/
noncomputable def nodes := Classical.choose (R.perm.cycles R.once)
noncomputable def faces := Classical.choose (R.face_perm.cycles R.once)

theorem node_cycles : Cycles R.rot R.darts R.nodes := Classical.choose_spec (R.perm.cycles R.once)
theorem face_cycles : Cycles R.face R.darts R.faces :=
  Classical.choose_spec (R.face_perm.cycles R.once)

noncomputable def vertexCount := R.nodes.length
noncomputable def faceCount := R.faces.length
def edgeCount := R.darts.length / 2

end Rotation

/-- A genus-zero rotation on every nontrivial component. Counts are
taken before the exterior faces of the components are identified, so
the Euler characteristic is twice the component count. -/
def Planar : Prop :=
  ∃ (R : G.Rotation) (cs : List G.Dart), G.Representatives cs ∧
    R.vertexCount + R.faceCount = R.edgeCount + 2 * cs.length

def HasPlanarCover (B : Graph W) : Prop :=
  ∃ (V : Type) (G : Graph V) (π : V → W), G.IsCover B π ∧ G.Planar

end Graph
end Negami
