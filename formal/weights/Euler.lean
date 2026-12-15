import Incidence

/-! The integer accounting step after validation of local and face weights. -/

namespace Negami.Weights

open List

def D : Int := 1610612736

def limit (d : Nat) : Int := ((d : Int) - 2) * D

variable {P : Type}

theorem sum_limits (nodes : List (List P)) :
    total (fun q => limit q.length) nodes =
      ((nodes.flatten.length : Int) - 2 * (nodes.length : Int)) * D := by
  induction nodes with
  | nil => simp [total]
  | cons q qs ih =>
    rw [total, ih, flatten_cons, length_append, length_cons, Int.natCast_add, Int.natCast_succ]
    unfold limit D
    omega

namespace Incidence

variable (M : Incidence P)

theorem budget (euler : M.Euler) :
    total (fun q => limit q.length) M.nodes =
      ((M.faces.length : Int) - 2) * (2 * D) := by
  have n : M.nodes.flatten.length = M.ports.length := M.atNodes.length_eq
  rw [sum_limits, n, M.count_ports]
  unfold Euler at euler
  unfold D
  omega

theorem impossible (euler : M.Euler) (angle port side : P → Int)
    (both : ∀ e ∈ M.links, side e.1 + side e.2 ≤ port e.1 + port e.2)
    (node : ∀ q ∈ M.nodes, M.nodeMass angle port q ≤ limit q.length)
    (outside : 0 ≤ M.faceMass angle side M.outer)
    (inside : ∀ u ∈ M.bounded, 2 * D ≤ M.faceMass angle side u) : False := by
  have upper := Int.le_trans (M.comparison angle port side both) (total_le node)
  have lower : total (fun _ => 2 * D) M.bounded ≤
      total (M.faceMass angle side) M.bounded := total_le inside
  rw [M.budget euler, faces, length_cons, total] at upper
  rw [total_const] at lower
  unfold D at upper lower
  omega

end Incidence

end Negami.Weights
