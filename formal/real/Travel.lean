import ArcDrawing

/-! Polygonal chains in a set, with their number of straight segments. -/

namespace Negami.Plane
open Set Metric Topology

noncomputable abbrev seg (x y : Point) := _root_.segment ℝ x y

inductive Travel (S : Set Point) : Point → Point → Nat → Prop where
  | nil {x : Point} (mem : x ∈ S) : Travel S x x 0
  | cons {x y z : Point} {n : Nat} (line : seg x z ⊆ S) (tail : Travel S z y n) :
      Travel S x y (n+1)

variable {S T : Set Point} {x y z : Point} {n m : Nat}

theorem Travel.mono (h : Travel S x y n) (sub : S ⊆ T) : Travel T x y n := by
  induction h with
  | nil a => exact .nil (sub a)
  | cons line _ ih => exact .cons (line.trans sub) ih

theorem Travel.one (line : seg x y ⊆ S) : Travel S x y 1 :=
  .cons line (.nil (line (right_mem_segment ℝ x y)))

theorem Travel.append (a : Travel S x y n) (b : Travel S y z m) : Travel S x z (m+n) := by
  induction a with
  | nil => exact b
  | cons line _ ih => exact .cons line (ih b)

theorem Travel.reverse (a : Travel S x y n) : Travel S y x n := by
  induction a with
  | nil p => exact .nil p
  | cons line _ ih =>
    rw [seg,segment_symm] at line
    rw [Nat.add_comm]
    exact ih.append (Travel.one line)

theorem compact_seg (x y : Point) : IsCompact (seg x y) := by
  rw [seg,segment_eq_image' ℝ]
  exact isCompact_Icc.image (by fun_prop)

end Negami.Plane
