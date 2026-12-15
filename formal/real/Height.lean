import Straight

/-!
The height of an edge at a vertical section is affine in the section
coordinate. A strict reversal of two heights gives an explicit common
interior point. This does not need a generic-position assumption on
lines containing distinct segments.
-/
noncomputable section

namespace Negami.Plane
open Graph

variable {V : Type} {G : Graph V} (p : V → Point)

def firstX (a : G.Dart) := (p a.val.1).1
def lastX (a : G.Dart) := (p a.val.2).1
def param (a : G.Dart) (x : ℝ) := (x - firstX p a) / (lastX p a - firstX p a)
def height (a : G.Dart) (x : ℝ) := (edge p a (param p a x)).2

theorem initial (a : G.Dart) : height p a (firstX p a) = (p a.val.1).2 := by
  simp [height,edge,segment,mix,param]

variable {p}

theorem final_height (a : G.Dart) (ne : firstX p a ≠ lastX p a) :
    height p a (lastX p a) = (p a.val.2).2 := by
  simp [height,edge,segment,mix,param,div_self (sub_ne_zero.mpr ne.symm)]

theorem section_point (a : G.Dart) (x : ℝ) (ne : firstX p a ≠ lastX p a) :
    edge p a (param p a x) = (x, height p a x) := by
  apply Prod.ext
  case snd => rfl
  change firstX p a + (lastX p a - firstX p a) *
    ((x - firstX p a) / (lastX p a - firstX p a)) = x
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
  ring

theorem interior {a : G.Dart} {x : ℝ}
    (u : firstX p a < x) (v : x < lastX p a) :
    0 < param p a x ∧ param p a x < 1 := by
  have pos := sub_pos.mpr (lt_trans u v)
  exact ⟨div_pos (sub_pos.mpr u) pos, (div_lt_one pos).mpr (by linarith)⟩

theorem dir_ne (xy : Function.Injective (fun v => (p v).1)) (a : G.Dart) :
    firstX p a ≠ lastX p a := by
  intro E
  have adj := a.property
  rw [xy E] at adj
  exact G.loopless _ adj

theorem Straight.avoid (h : Straight G p) {a : G.Dart} {v : V}
    (s : firstX p a < (p v).1) (e : (p v).1 < lastX p a) :
    height p a (p v).1 ≠ (p v).2 := by
  intro bad
  obtain ⟨lo,hi⟩ := interior s e
  apply h.avoids a v _ lo hi
  rw [section_point a _ (ne_of_lt (lt_trans s e)),bad]

theorem Straight.separate (h : Straight G p) {a b : G.Dart} {x : ℝ}
    (s : firstX p a < x) (e : x < lastX p a) (s' : firstX p b < x) (e' : x < lastX p b)
    (eq : height p a x = height p b x) : a = b := by
  obtain ⟨lo,hi⟩ := interior s e
  obtain ⟨lo',hi'⟩ := interior s' e'
  have eq' : edge p a (param p a x) = edge p b (param p b x) := by
    rw [section_point a _ (ne_of_lt (lt_trans s e)),
        section_point b _ (ne_of_lt (lt_trans s' e')),eq]
  rcases h.apart _ _ _ _ lo hi lo' hi' eq' with same | swap
  · exact same
  · rw [swap] at s
    exact False.elim (lt_asymm e' s)

theorem affine_height (a : G.Dart) (x z t : ℝ) :
    height p a (mix x z t) = mix (height p a x) (height p a z) t := by
  simp only [height,edge,segment,mix,param,div_eq_mul_inv]
  ring

theorem mix_inside {x z t : ℝ} (xz : x < z) (lt : 0 < t) (ht : t < 1) :
    x < mix x z t ∧ mix x z t < z := by
  unfold mix
  constructor
  · exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr xz) lt)
  · have h := mul_lt_mul_of_pos_left ht (sub_pos.mpr xz)
    linarith

theorem meet {a b c d : ℝ} (l : a < b) (r : d < c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ mix a c t = mix b d t := by
  have pos : 0 < (b-a)+(c-d) := by linarith
  let t := (b-a) / ((b-a)+(c-d))
  have eq : t * ((b-a)+(c-d)) = b-a := div_mul_cancel₀ _ (ne_of_gt pos)
  refine ⟨t,div_pos (sub_pos.mpr l) pos,(div_lt_one pos).mpr (by linarith),?_⟩
  unfold mix
  linarith

theorem Straight.ordered (h : Straight G p) {a b : G.Dart} {x z : ℝ}
    (lt : x < z) (s : firstX p a ≤ x) (e : z ≤ lastX p a)
    (s' : firstX p b ≤ x) (e' : z ≤ lastX p b) (l : height p a x < height p b x) :
    ¬height p b z < height p a z := by
  intro r
  obtain ⟨t,lo,hi,eq⟩ := meet l r
  obtain ⟨left,right⟩ := mix_inside lt lo hi
  rw [← affine_height,← affine_height] at eq
  have same := h.separate (lt_of_le_of_lt s left) (lt_of_lt_of_le right e)
    (lt_of_le_of_lt s' left) (lt_of_lt_of_le right e') eq
  exact (ne_of_lt l) (by rw [same])

def Straight.sections (h : Straight G p) (xy : Function.Injective (fun v => (p v).1))
    (vs : List V) (all : ∀ v, v ∈ vs) : G.SectionDrawing ℝ where
  xs := vs
  all := all
  xlt a b := (p a).1 < (p b).1
  x_irrefl a := lt_irrefl _
  x_trans _ _ _ := lt_trans
  x_total a b := by
    rcases lt_trichotomy (p a).1 (p b).1 with l | eq | r
    · exact .inr (.inl l)
    · exact .inl (xy eq)
    · exact .inr (.inr r)
  ylt a b := a < b
  y_irrefl a := lt_irrefl _
  y_trans _ _ _ := lt_trans
  y_total a b := by
    rcases lt_trichotomy a b with l | eq | r
    · exact .inr (.inl l)
    · exact .inl eq
    · exact .inr (.inr r)
  y v := (p v).2
  h d v := height p d (p v).1
  start d := initial p d
  finish d := final_height d (dir_ne xy d)
  avoid _ _ := h.avoid
  separate _ _ _ := h.separate
  ordered _ _ _ _ lt s e s' e' :=
    h.ordered lt (le_of_not_gt s) (le_of_not_gt e) (le_of_not_gt s') (le_of_not_gt e')

theorem Straight.section_drawing (h : Straight G p) (vs : List V) (all : ∀ v, v ∈ vs) :
    Nonempty (G.SectionDrawing ℝ) := by
  obtain ⟨q,H,xy⟩ := h.generic vs all
  exact ⟨H.sections xy vs all⟩

#print axioms Straight.section_drawing

end Negami.Plane
