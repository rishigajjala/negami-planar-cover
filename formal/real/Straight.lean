import Sections
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A straight drawing in ℝ², with no general position hypotheses. A shear
can be chosen that separates the horizontal coordinates of the vertices.
It takes each point with parameter t to the point with that same parameter
on the sheared segment, so all three conditions on the drawing persist.
-/

noncomputable section

namespace Negami.Plane

open Graph
abbrev Point := ℝ × ℝ

def mix (x y t : ℝ) := x + (y - x) * t

def segment (p q : Point) (t : ℝ) : Point := (mix p.1 q.1 t, mix p.2 q.2 t)

variable {V : Type} {G : Graph V} (p : V → Point)

def edge (a : G.Dart) (t : ℝ) := segment (p a.val.1) (p a.val.2) t

/-- An embedding by closed straight segments. The only allowed
coincidences of different edges are their shared endpoints. -/
structure Straight (G : Graph V) (p : V → Point) : Prop where
  injective : Function.Injective p
  avoids : ∀ (a : G.Dart) (v : V) (t : ℝ), 0 < t → t < 1 → edge p a t ≠ p v
  apart : ∀ (a b : G.Dart) (t u : ℝ), 0 < t → t < 1 → 0 < u → u < 1 →
    edge p a t = edge p b u → a = b ∨ a = G.flip b

def shear (s : ℝ) (z : Point) : Point := (z.1 + s*z.2,z.2)

theorem shear_inj (s : ℝ) : Function.Injective (shear s) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  simp only [shear, Prod.mk.injEq] at eq
  obtain ⟨a,rfl⟩ := eq
  exact Prod.ext (add_right_cancel a) rfl

theorem shear_edge (s : ℝ) (a : G.Dart) (t : ℝ) :
    edge (shear s ∘ p) a t = shear s (edge p a t) := by
  apply Prod.ext
  · simp only [edge,segment,mix,shear,Function.comp_apply]; ring
  · rfl

variable {p}

theorem Straight.sheared (h : Straight G p) (s : ℝ) : Straight G (shear s ∘ p) := by
  refine ⟨(shear_inj s).comp h.injective, ?_, ?_⟩
  · intro a v t lo hi eq
    rw [shear_edge] at eq
    exact h.avoids a v t lo hi (shear_inj s eq)
  · intro a b t u lt ht lu hu eq
    rw [shear_edge,shear_edge] at eq
    exact h.apart a b t u lt ht lu hu (shear_inj s eq)

private theorem upper (xs : List ℝ) : ∃ x : ℝ, ∀ y ∈ xs, y < x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨max a c + 1,?_⟩
    intro y hy
    have more : max a c < max a c + 1 := by linarith
    rcases List.mem_cons.mp hy with rfl | mem
    · exact lt_of_le_of_lt (le_max_left _ _) more
    · exact lt_trans (lt_of_lt_of_le (hc _ mem) (le_max_right _ _)) more

def exceptional (x y : Point) := (y.1 - x.1) / (x.2 - y.2)

private theorem distinct {s : ℝ} {x y : Point} (neq : exceptional x y < s)
    (eq : (shear s x).1 = (shear s y).1) : x = y := by
  change x.1 + s*x.2 = y.1 + s*y.2 at eq
  by_cases h : x.2 = y.2
  · apply Prod.ext _ h
    rw [h] at eq
    exact add_right_cancel eq
  · apply False.elim (ne_of_gt neq ?_)
    exact (eq_div_iff (sub_ne_zero.mpr h)).mpr (by linarith)

theorem Straight.generic (h : Straight G p) (vs : List V) (all : ∀ v, v ∈ vs) :
    ∃ q : V → Point, Straight G q ∧ Function.Injective (fun v => (q v).1) := by
  let xs := vs.flatMap (fun v => vs.map (fun w => exceptional (p v) (p w)))
  obtain ⟨s,hs⟩ := upper xs
  refine ⟨shear s ∘ p, h.sheared s, ?_⟩
  intro v w eq
  have bad : exceptional (p v) (p w) ∈ xs :=
    List.mem_flatMap.mpr ⟨v,all _,List.mem_map.mpr ⟨w,all _,rfl⟩⟩
  exact h.injective (distinct (hs _ bad) eq)

end Negami.Plane
