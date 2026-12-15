import Travel

/-!
Give each undirected edge a region containing both endpoints. Distinct
edges may meet in the regions only at vertices, and the only vertices
in a region are the two endpoints. We will connect the two endpoints by
a polygonal chain in that region and then remove its self-intersections.
-/

namespace Negami.Plane
open Set Metric Topology

variable {V : Type} {G : Graph V} {p : V → Point}

def Same (a b c d : V) := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem same_darts {a b : G.Dart} :
    Same a.val.1 a.val.2 b.val.1 b.val.2 ↔ a = b ∨ a = G.flip b := by
  constructor
  · rintro (⟨h,k⟩ | ⟨h,k⟩)
    · exact .inl (Subtype.ext (Prod.ext h k))
    · exact .inr (Subtype.ext (Prod.ext h k))
  · rintro (rfl | rfl)
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩

theorem segment_formula (x y : Point) (t : ℝ) :
    segment x y t = x + t • (y - x) := by
  apply Prod.ext <;>
    simp [segment,mix,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_comm]

theorem segment_range (x y : Point) :
    seg x y = segment x y '' Icc 0 1 := by
  rw [seg,segment_eq_image' ℝ]
  exact congrArg (fun f : ℝ → Point => f '' Icc 0 1)
    (funext fun t => (segment_formula x y t).symm)

theorem segment_point (x y : Point) {t : ℝ} (h : 0 ≤ t) (k : t ≤ 1) :
    segment x y t ∈ seg x y := by
  rw [segment_range]
  exact ⟨t,⟨h,k⟩,rfl⟩

theorem segment_dist (x y : Point) {t : ℝ} (h : 0 ≤ t) :
    dist (segment x y t) x = t * dist y x := by
  rw [segment_formula,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg h,dist_eq_norm]

theorem segment_ne {x y : Point} (ne : x ≠ y) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    segment x y t ≠ x ∧ segment x y t ≠ y := by
  have dist := segment_dist x y lo.le
  have pos := dist_pos.mpr (Ne.symm ne)
  constructor
  · intro e
    rw [e,dist_self] at dist
    exact (mul_pos lo pos).ne dist
  · intro e
    rw [e] at dist
    exact (mul_lt_of_lt_one_left pos hi).ne dist.symm

theorem link_preconnected {A U : Set Point} (conn : IsPreconnected A)
    (region : IsOpen U) (inside : A ⊆ U) {x y : Point} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ n, Travel U x y n := by
  refine conn.induction₂ (fun x y => ∃ n, Travel U x y n) ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp region a (inside ha)
    have near : ∀ᶠ b in 𝓝[A] a, b ∈ ball a r :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds _ hr)
    exact near.mono fun b hb =>
      ⟨1,Travel.one (((convex_ball a r).segment_subset (mem_ball_self hr) hb).trans sub)⟩
  · rintro _ _ _ _ _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.append k⟩
  · rintro _ _ _ _ ⟨_,h⟩
    exact ⟨_,h.reverse⟩

structure Regions (G : Graph V) (p : V → Point) where
  inj : Function.Injective p
  area : V → V → Set Point
  symm : ∀ a b, G.adj a b → area a b = area b a
  start : ∀ a b, G.adj a b → p a ∈ area a b
  incident : ∀ a b, G.adj a b → ∀ v, p v ∈ area a b → v = a ∨ v = b
  meet : ∀ a b c d, G.adj a b → G.adj c d → ∀ x, x ∈ area a b → x ∈ area c d →
    (∀ v, x ≠ p v) → Same a b c d

namespace Regions

variable (R : Regions G p)

def joined := ∀ a b, G.adj a b → ∃ n, Travel (R.area a b) (p a) (p b) n
def direct := ∀ a b, G.adj a b → seg (p a) (p b) ⊆ R.area a b

theorem finish (a b : V) (h : G.adj a b) : p b ∈ R.area a b := by
  rw [R.symm a b h]
  exact R.start _ _ (G.symm h)

theorem interior_not_vertex (h : R.direct) (a : G.Dart) (v : V) (t : ℝ)
    (lo : 0 < t) (hi : t < 1) : edge p a t ≠ p v := by
  have ne : p a.val.1 ≠ p a.val.2 := fun e => G.loopless _ ((R.inj e) ▸ a.property)
  have diff := segment_ne ne lo hi
  have mem := h _ _ a.property (segment_point (p a.val.1) (p a.val.2) lo.le hi.le)
  intro eq
  rcases R.incident _ _ a.property v (eq ▸ (show edge p a t ∈ _ from mem)) with rfl | rfl
  · exact diff.1 eq
  · exact diff.2 eq

theorem straight (h : R.direct) : Straight G p := by
  refine ⟨R.inj,R.interior_not_vertex h,?_⟩
  intro a b t u lo hi lo' hi' eq
  have left : edge p a t ∈ R.area a.val.1 a.val.2 :=
    h _ _ a.property (segment_point _ _ lo.le hi.le)
  have right : edge p b u ∈ R.area b.val.1 b.val.2 :=
    h _ _ b.property (segment_point _ _ lo'.le hi'.le)
  rw [← eq] at right
  exact same_darts.mp (R.meet _ _ _ _ a.property b.property _ left right
    (fun v => R.interior_not_vertex h a v t lo hi))

end Regions
end Negami.Plane
