import ArcTrim
import Regions

/-!
Replace the trimmed portions at both ends of a curve by radial
segments. Two such segments from the same center can only meet
away from the center if their endpoints on the sphere agree.
-/

noncomputable section
namespace Negami.Plane.Trimmed

open Set

variable {V : Type} {G : Graph V} {p : V → Point} {A : ArcDrawing G p}
    (T : Trimmed A) {a b : G.Dart} {x : Point}

def spokes (a : G.Dart) : Set Point :=
  seg (p a.val.1) (T.left a) ∪ seg (p a.val.2) (T.right a)

theorem spokes_compact (a : G.Dart) : IsCompact (T.spokes a) :=
  (compact_seg _ _).union (compact_seg _ _)

theorem mid_meet (h : x ∈ T.mid a) (k : x ∈ T.mid b) :
    a = b ∨ a = G.flip b := by
  obtain ⟨s, ⟨s0,s1⟩, es⟩ := T.sub _ h
  obtain ⟨t, ⟨t0,t1⟩, et⟩ := T.sub _ k
  exact A.apart a b s t s0 s1 t0 t1 (es.trans et.symm)

private theorem radial (h : x ∈ T.spokes a) :
    ∃ v, (v = a.val.1 ∨ v = a.val.2) ∧
      ∃ y ∈ T.mid a, dist y (p v) = T.r v ∧
        ∃ t ∈ Icc (0 : ℝ) 1, segment (p v) y t = x := by
  rcases h with h | h
  · rw [segment_range] at h
    exact ⟨_, .inl rfl, _, T.left_mem _, T.left_dist _, h⟩
  · rw [segment_range] at h
    exact ⟨_, .inr rfl, _, T.right_mem _, T.right_dist _, h⟩

private theorem short {v : V} {y : Point} {t : ℝ}
    (hy : dist y (p v) = T.r v) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (segment (p v) y t) (p v) ≤ T.r v := by
  rw [segment_dist _ _ ht.1, hy]
  exact mul_le_of_le_one_left (T.pos v).le ht.2

private theorem same_center {u v : V}
    (hu : dist x (p u) ≤ T.r u) (hv : dist x (p v) ≤ T.r v) : u = v := by
  by_contra ne
  have tri := dist_triangle (p u) x (p v)
  rw [dist_comm (p u) x] at tri
  exact (T.sep u v ne).not_ge (tri.trans (add_le_add hu hv))

theorem spokes_vertex (v : V) (h : p v ∈ T.spokes a) :
    v = a.val.1 ∨ v = a.val.2 := by
  obtain ⟨w, hw, y, _, hy, t, ht, eq⟩ := T.radial h
  have near := T.short hy ht
  rw [eq] at near
  have same := T.same_center (u := v) (by rw [dist_self]; exact (T.pos _).le) near
  exact same.symm ▸ hw

theorem mid_spokes (h : x ∈ T.mid a) (k : x ∈ T.spokes b) :
    a = b ∨ a = G.flip b := by
  obtain ⟨v, _, y, hy, dy, t, ht, eq⟩ := T.radial k
  have out := T.outside _ _ h v
  rw [← eq, segment_dist _ _ ht.1, dy] at out
  have one : t = 1 := ht.2.eq_of_not_lt
    (fun lt => (mul_lt_of_lt_one_left (T.pos v) lt).not_ge out)
  rw [one, segment_formula, one_smul, add_sub_cancel] at eq
  exact T.mid_meet h (eq ▸ hy)

theorem spokes_meet (h : x ∈ T.spokes a) (k : x ∈ T.spokes b)
    (nv : ∀ v, x ≠ p v) : a = b ∨ a = G.flip b := by
  obtain ⟨u, _, y, hy, dy, s, hs, es⟩ := T.radial h
  obtain ⟨v, _, z, hz, dz, t, ht, et⟩ := T.radial k
  have left := T.short dy hs
  have right := T.short dz ht
  rw [es] at left
  rw [et] at right
  obtain rfl := T.same_center left right
  have ds := segment_dist (p u) y hs.1
  have dt := segment_dist (p u) z ht.1
  rw [es, dy] at ds
  rw [et, dz] at dt
  obtain rfl := mul_right_cancel₀ (T.pos u).ne' (ds.symm.trans dt)
  have nz : s ≠ 0 := by
    intro zero
    rw [zero,segment_formula,zero_smul,add_zero] at es
    exact nv u es.symm
  have line := es.trans et.symm
  rw [segment_formula, segment_formula] at line
  have yz : y = z := sub_left_inj.mp (smul_right_injective Point nz (add_left_cancel line))
  exact T.mid_meet (yz ▸ hy) hz

end Negami.Plane.Trimmed
