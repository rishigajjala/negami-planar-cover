import Straight
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UnitInterval

/-!
A drawing by continuous curves in the real plane. An edge can be
parametrized on [0,1]. No regularity is imposed on its approach to
either endpoint. We do not need injectivity of a single curve, or
compatibility of the two choices of direction for the same edge.
-/
noncomputable section
namespace Negami.Plane

open Set
variable {V : Type} {G : Graph V} {p : V → Point}

structure ArcDrawing (G : Graph V) (p : V → Point) where
  injective : Function.Injective p
  curve : G.Dart → ℝ → Point
  continuous : ∀ a, ContinuousOn (curve a) (Icc 0 1)
  start : ∀ a, curve a 0 = p a.val.1
  finish : ∀ a, curve a 1 = p a.val.2
  avoids : ∀ (a : G.Dart) (v : V) (t : ℝ), 0 < t → t < 1 → curve a t ≠ p v
  apart : ∀ (a b : G.Dart) (t u : ℝ), 0 < t → t < 1 → 0 < u → u < 1 →
    curve a t = curve b u → a = b ∨ a = G.flip b

/-- The middle of each edge avoids the open disks at all vertices.
The two terminal points of this middle are on the appropriate spheres. -/
structure Trimmed (A : ArcDrawing G p) where
  r : V → ℝ
  pos : ∀ v, 0 < r v
  sep : ∀ u v, u ≠ v → r u + r v < dist (p u) (p v)
  mid : G.Dart → Set Point
  left : G.Dart → Point
  right : G.Dart → Point
  compact : ∀ a, IsCompact (mid a)
  connected : ∀ a, IsPreconnected (mid a)
  sub : ∀ a, mid a ⊆ A.curve a '' Ioo 0 1
  outside : ∀ a x, x ∈ mid a → ∀ v, r v ≤ dist x (p v)
  left_mem : ∀ a, left a ∈ mid a
  right_mem : ∀ a, right a ∈ mid a
  left_dist : ∀ a, dist (left a) (p a.val.1) = r a.val.1
  right_dist : ∀ a, dist (right a) (p a.val.2) = r a.val.2

end Negami.Plane
