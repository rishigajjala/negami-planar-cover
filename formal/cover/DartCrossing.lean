import DartEuler

/-!
If the second permutation moves a dart out of a face, or two of its
orbits interlace inside that face, charge a defect to the face. The
loss in the Euler count controls the total number of defective faces.
No planar separation theorem is used.
-/

namespace Negami.Darts

open List Weights Classical

variable {D : Type} {p q : D → D} {d a b c u v : List D}
    {A B C : List (List D)} {x y z w : D}

def Tame (q : D → D) (a : List D) : Prop :=
  Closed q a ∧ ∀ x y z w, [x,y,z,w] <+ a → Reach q x z → Reach q y w → Reach q x y

noncomputable def defects (q : D → D) (A : List (List D)) : Nat :=
  (A.filter (fun a => decide (¬Tame q a))).length

@[simp] theorem defects_nil (q : D → D) : defects q [] = 0 := rfl

theorem defects_cons (q : D → D) (a : List D) (A : List (List D)) :
    defects q (a :: A) = defects q A + if Tame q a then 0 else 1 := by
  by_cases h : Tame q a <;> simp [defects, h]

theorem defects_append (q : D → D) (A B : List (List D)) :
    defects q (A ++ B) = defects q A + defects q B := by
  simp [defects]

theorem defects_perm (q : D → D) (h : A ~ B) : defects q A = defects q B :=
  (h.filter _).length_eq

theorem defects_zero (q : D → D) (A : List (List D)) :
    defects q A = 0 ↔ ∀ a ∈ A, Tame q a := by
  simp [defects, filter_eq_nil_iff]

theorem defects_limit (q : D → D) (a : List D) (A : List (List D)) :
    defects q (a :: A) ≤ defects q A + 1 := by
  rw [defects_cons]
  split <;> omega

theorem Tame.back (hx : x ∉ a) (hy : y ∉ a) (h : Tame (swap x y ∘ q) a) :
    Tame q a := by
  have eq (z : D) (hz : z ∈ a) : (swap x y ∘ q) z = q z := by
    have t := h.1 hz
    have f := swap_fix (x := x) (y := y) (z := swap x y (q z))
      (fun he => hx (he ▸ (show swap x y (q z) ∈ a from t)))
      (fun he => hy (he ▸ (show swap x y (q z) ∈ a from t)))
    simpa using f.symm
  have hc : Closed q a := fun z hz => by rw [← eq z hz]; exact h.1 hz
  refine ⟨hc, ?_⟩
  intro x₁ y₁ z₁ w₁ hs h₁ h₂
  have mx : x₁ ∈ a := hs.subset (by simp)
  have my : y₁ ∈ a := hs.subset (by simp)
  have t := h.2 _ _ _ _ hs (h₁.congr hc mx (fun z hz => (eq z hz).symm))
    (h₂.congr hc my (fun z hz => (eq z hz).symm))
  exact t.congr h.1 mx eq

theorem defects_retain (q : D → D) (hx : x ∉ A.flatten) (hy : y ∉ A.flatten) :
    defects q A ≤ defects (swap x y ∘ q) A := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons a A ih =>
    simp only [flatten_cons, mem_append, not_or] at hx hy
    have lo := ih hx.2 hy.2
    have keep := Tame.back (q := q) hx.1 hy.1
    rw [defects_cons, defects_cons]
    split <;> split <;> first | omega | contradiction | exact False.elim (by solve_by_elim)

private theorem sub_cut (h : x :: u <+ a) : ∃ l r, a = l ++ x :: r ∧ u <+ r := by
  obtain ⟨s, t, rfl, hxs, sub⟩ := cons_sublist_iff.mp h
  obtain ⟨l, r, rfl⟩ := append_of_mem hxs
  exact ⟨l, r ++ t, by simp, sub.trans (sublist_append_right _ _)⟩

theorem cross_cut (h : [x,y,z,w] <+ a) :
    ∃ l u v, a = l ++ (x :: (u ++ z :: v)) ∧ y ∈ u ∧ w ∈ v := by
  obtain ⟨l, r, rfl, s⟩ := sub_cut h
  obtain ⟨l', r', rfl, s'⟩ := sub_cut s
  obtain ⟨l'', r'', rfl, s''⟩ := sub_cut s'
  exact ⟨l, l' ++ y :: l'', r'', by simp, by simp, singleton_sublist.mp s''⟩

theorem Cycles.cross_avoid (hq : Cycles q d B) (hx : x ∈ d) (hy : y ∈ d)
    (same : Reach q x z) (diff : ¬Reach q x y) (r : Reach q y w) :
    Reach (swap x z ∘ q) y w := by
  obtain ⟨t, ht, my⟩ := hq.locate hy
  have mx : x ∉ t := fun h => diff (cycle_reach (hq.cycle _ ht) h my)
  have mz : z ∉ t := fun h => mx ((hq.move same hx).mem (cycle_closed (hq.cycle _ ht)) h)
  have cl := cycle_closed (hq.cycle _ ht)
  refine r.congr cl my ?_
  intro a ha
  exact (swap_fix (x := x) (y := z) (z := q a) (fun e => mx (e ▸ cl ha)) (fun e => mz (e ▸ cl ha))).symm

theorem Cycles.loss_step (hp : Cycles p d A) (hq : Cycles q d B)
    (h : defects q A ≠ 0) :
    ∃ x y A' B', Cycles (p ∘ swap x y) d A' ∧ Cycles (swap x y ∘ q) d B' ∧
      B'.length = B.length + 1 ∧
      defects q A + A'.length ≤ defects (swap x y ∘ q) A' + A.length + 1 := by
  rw [ne_eq, defects_zero] at h
  simp only [not_forall, exists_prop] at h
  obtain ⟨a, ha, bad⟩ := h
  obtain ⟨T, e, hT⟩ := hp.front ha
  by_cases cl : Closed q a
  · have alt := mt (And.intro cl) bad
    simp only [not_forall, exists_prop] at alt
    obtain ⟨x, y, z, w, hs, hxz, hyw, hxy⟩ := alt
    have mx : x ∈ a := hs.subset (by simp)
    have my : y ∈ a := hs.subset (by simp)
    have mz : z ∈ a := hs.subset (by simp)
    have nd := (hp.part ha).sublist hs
    have hxne : x ≠ z := fun he => (nodup_cons.mp nd).1 (by simp [he])
    obtain ⟨B', hB, nB⟩ := (hq.cut_count (hp.sub ha mx) hxz hxne).1
    have hyw' := hq.cross_avoid (hp.sub ha mx) (hp.sub ha my) hxz hxy hyw
    obtain ⟨l, u, v, eq, yu, wv⟩ := cross_cut hs
    have re : a ~ ((x :: u) ++ z :: (v ++ l)) := by
      rw [eq]
      simpa using (perm_append_comm (l₁ := l) (l₂ := x :: (u ++ z :: v)))
    have path : Chain p x ((x :: u) ++ z :: (v ++ l)) x := by
      have hc := hp.cycle _ ha
      rw [eq] at hc
      simpa using cycle_rebase hc
    have hA := (hT.cut re path).2
    have notok : ¬Tame (swap x z ∘ q) (z :: u) := by
      intro ht
      have hw : w ∈ z :: u := hyw'.mem ht.1 (mem_cons_of_mem _ yu)
      exact hA.disjoint hw (mem_flatten.mpr ⟨_, mem_cons_self, by simp [wv]⟩)
    have keep := defects_retain q (hT.disjoint mx) (hT.disjoint mz)
    refine ⟨x, z, _, _, hA, hB, nB, ?_⟩
    rw [defects_perm q e, e.length_eq, defects_cons, ite_eq_right bad,
      defects_cons, ite_eq_right notok, defects_cons]
    simp only [length_cons]
    split <;> omega
  · unfold Closed at cl
    simp only [not_forall, exists_prop] at cl
    obtain ⟨x, mx, escape⟩ := cl
    have hx := hp.sub ha mx
    have hy := hq.on.closed hx
    have ne : x ≠ q x := fun he => escape (he ▸ mx)
    obtain ⟨B', hB, nB⟩ := (hq.cut_count hx (.step .refl) ne).1
    obtain ⟨b, hb, my⟩ := hp.locate hy
    have hbt : b ∈ T := (mem_cons.mp (e.subset hb)).resolve_left (fun he => escape (he ▸ my))
    obtain ⟨R, e', _⟩ := hT.tail.front hbt
    have er := e.trans (e'.cons a)
    have hR := hp.reorder er
    obtain ⟨c, _, hA⟩ := (hR.join mx my).2
    have keep := defects_retain q
      (A := R) (x := x) (fun hm => hR.disjoint mx (mem_append_right b hm)) (hR.tail.disjoint my)
    refine ⟨x, q x, _, _, hA, hB, nB, ?_⟩
    rw [defects_perm q er, er.length_eq, defects_cons, ite_eq_right bad, defects_cons, defects_cons]
    simp only [length_cons]
    split <;> split <;> omega

/-- Each defective face costs at least one unit in the Euler count. -/
theorem defects_bound (hp : Cycles p d A) (hq : Cycles q d B)
    (ht : Cycles (p ∘ q) d C) :
    B.length + C.length + defects q A ≤ d.length + A.length := by
  suffices aux : ∀ (n : Nat) {p q : D → D} {A B : List (List D)},
      d.length < B.length + n → Cycles p d A → Cycles q d B →
      Cycles (p ∘ q) d C → B.length + C.length + defects q A ≤ d.length + A.length by
    exact aux (d.length+1) (by omega) hp hq ht
  intro n
  induction n with
  | zero =>
    intro p q A B hn _ hq _
    have := hq.length_le
    omega
  | succ n ih =>
    intro p q A B hn hp hq ht
    by_cases h : defects q A = 0
    · obtain ⟨k, hk⟩ := loss_even hp hq ht
      omega
    obtain ⟨x,y,A',B',hA,hB,nB,step⟩ := hp.loss_step hq h
    have next := ih (B := B') (by omega) hA hB (ht.transfer x y)
    omega

end Negami.Darts
