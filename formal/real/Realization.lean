import PlaneGraph

/-!
The usual realization of an abstract simple graph puts the vertices
at the standard basis vectors and joins adjacent vertices by straight
segments. A continuous injection from this space to the plane gives a
drawing in the sense used by the curve argument.
-/

noncomputable section

namespace Negami.Plane
open Set

variable {V : Type} {G : SimpleGraph V}

open Classical in
def vertex (a : V) : V → ℝ := fun x => if x = a then 1 else 0

def space (G : SimpleGraph V) : Set (V → ℝ) :=
  range vertex ∪ ⋃ a : V, ⋃ b : V, ⋃ (_ : G.Adj a b), _root_.segment ℝ (vertex a) (vertex b)

def wire (a b : V) (t : ℝ) : V → ℝ := (1 - t) • vertex a + t • vertex b

theorem vertex_mem (a : V) : vertex a ∈ space G := .inl ⟨a,rfl⟩

theorem wire_mem {a b : V} (h : G.Adj a b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    wire a b t ∈ space G := by
  right
  refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨h,?_⟩⟩⟩
  rw [segment_eq_image]
  exact ⟨t,ht,rfl⟩

theorem vertex_eq {a b : V} (eq : vertex a = vertex b) : a = b := by
  by_contra diff
  have h := congrFun eq a
  simp [vertex,diff] at h

theorem support {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (a b x : V) :
    wire a b t x ≠ 0 ↔ x = a ∨ x = b := by
  classical
  obtain ⟨lo,hi⟩ := ht
  by_cases e : x = a <;> by_cases f : x = b <;>
    simp [wire,vertex,e,f] <;> split <;> linarith

theorem wire_ne_vertex {a b : V} (h : G.Adj a b) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (v : V) : wire a b t ≠ vertex v := by
  intro eq
  have only (x : V) (e : x = a ∨ x = b) : x = v := by
    have hx := (support ht a b x).mpr e
    rw [eq] at hx
    by_contra ne
    simp [vertex,ne] at hx
  exact h.ne ((only a (.inl rfl)).trans (only b (.inr rfl)).symm)

theorem common_wire {a b x y : V} (h : G.Adj a b) {t u : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) (eq : wire a b t = wire x y u) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ends (w : V) (e : w = a ∨ w = b) : w = x ∨ w = y :=
    (support hu x y w).mp (by rw [← eq]; exact (support ht a b w).mpr e)
  rcases ends a (.inl rfl) with rfl | rfl
  · exact .inl ⟨rfl,(ends b (.inr rfl)).resolve_left (Ne.symm h.ne)⟩
  · exact .inr ⟨rfl,(ends b (.inr rfl)).resolve_right (Ne.symm h.ne)⟩

theorem draws_of_injection (f : space G → ℝ × ℝ) (continuous : Continuous f)
    (inj : Function.Injective f) : DrawsInPlane G := by
  classical
  let F (x : V → ℝ) := if h : x ∈ space G then f ⟨x,h⟩ else (0,0)
  have agree (x : V → ℝ) (hx : x ∈ space G) : F x = f ⟨x,hx⟩ := dite_eq_left hx
  have ct : ContinuousOn F (space G) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have g : (space G).domRestrict F = f := funext fun x => agree x x.property
    rw [g]; exact continuous
  have one : Set.InjOn F (space G) := by
    intro x hx y hy e
    rw [agree x hx,agree y hy] at e
    exact congrArg Subtype.val (inj e)
  refine ⟨F ∘ vertex,fun a b => F ∘ wire a b,?_,?_,?_,?_⟩
  · exact fun _ _ e => vertex_eq (one (vertex_mem _) (vertex_mem _) e)
  · intro a b h
    refine ⟨ct.comp (by unfold wire; fun_prop) (fun _ ht => wire_mem h ht), ?_, ?_⟩
    · simp [wire]
    · simp [wire]
  · intro a b h t ht v e
    exact wire_ne_vertex h ht v (one (wire_mem h (Ioo_subset_Icc_self ht)) (vertex_mem _) e)
  · intro a b x y h k t ht s hs e
    exact common_wire h ht hs
      (one (wire_mem h (Ioo_subset_Icc_self ht)) (wire_mem k (Ioo_subset_Icc_self hs)) e)

#print axioms draws_of_injection

end Negami.Plane
