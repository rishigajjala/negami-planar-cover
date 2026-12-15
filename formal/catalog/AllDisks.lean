import DiskTests

namespace Negami.Physical
open Words Weights Concrete List

theorem all_lengths (covers : StripCases accepts) {m : Nat} (size : 2 ≤ m)
    (rev : Bool) (l r : Fin 3) (s t : Bool) (p : Frame) :
    Fit (strip m rev l r s t p) := by
  by_cases h : m < 14
  · exact accepts_base (covers ⟨m,by omega⟩ size rev l r s t p (frames_all p))
  let n := 14 + (m-14) % 6
  let k := (m-14) / 6
  have lo : 14 ≤ n := by unfold n; omega
  have hi : n < 20 := by unfold n; omega
  have eq : m = n+6*k := by unfold n k; omega
  have ok := covers ⟨n,hi⟩ (by change 2 ≤ n; omega) rev l r s t p (frames_all p)
  rw [eq, grow_strip lo]
  exact accepts_fit ok (.inr (decide_eq_true lo))

theorem opposite.symm {a b : Letter} (h : opposite a b) : opposite b a :=
  ⟨h.1.symm,Ne.symm h.2⟩

theorem all_disks (small : localComplete = true) (long : stripComplete = true)
    {xs : Disk} (valid : ValidDisk xs) : Fit xs := by
  have base := localCases_ok accepts small
  have paths := stripCases_ok accepts long
  cases valid with
  | retained4 neighbors order =>
      exact Fit.turn order (accepts_base (base.1 _ _ _ _ _ neighbors).1)
  | retained3 neighbors different order =>
      exact Fit.turn order (accepts_base ((base.1 _ _ _ _ _ neighbors).2 _ different))
  | one distinct order =>
      exact Fit.turn order (accepts_base (base.2 _ _ _ distinct _ _ _).1)
  | three distinct ox oy oz order =>
      rw [opposite_unique ox.symm, opposite_unique oy.symm, opposite_unique oz.symm] at order
      exact Fit.turn order (accepts_base (base.2 _ _ _ distinct _ _ _).2.1)
  | four distinct ac bd xy zx wy order =>
      rw [zx,wy,opposite_unique ac,opposite_unique bd,opposite_unique xy] at order
      exact Fit.turn order (accepts_base ((base.2 _ _ _ distinct _ _ _).2.2 _))
  | path size order =>
      exact Fit.turn order (all_lengths paths size _ _ _ _ _ _)

end Negami.Physical
