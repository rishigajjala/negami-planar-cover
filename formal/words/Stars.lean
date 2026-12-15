import Intervals

/-! The six-letter alphabet and consequences of a partition into full stars. -/

namespace Negami.Words

open List

abbrev Letter := Fin 6
abbrev Word := List Letter

/-- A star sees each of the six labels exactly once. -/
structure Perfect (w : Word) : Prop where
  nodup : w.Nodup
  covers : ∀ i : Letter, i ∈ w

def alphabet : Word := [0, 1, 2, 3, 4, 5]

theorem Perfect.length {w : Word} (h : Perfect w) : w.length = 6 := by
  have h₁ := h.nodup.length_le_of_subset (l₂ := alphabet)
    (fun ⦃i⦄ _ => (by decide : ∀ x : Letter, x ∈ alphabet) i)
  have h₂ := (by decide : alphabet.Nodup).length_le_of_subset
    (l₂ := w) (fun ⦃i⦄ _ => h.covers i)
  exact Nat.le_antisymm h₁ h₂

theorem Perfect.one {w : Word} (h : Perfect w) (i : Letter) : w.count i = 1 := by
  rw [nodup_iff_count_eq_ite.mp h.nodup, ite_eq_left (h.covers i)]

theorem Perfect.perm {w v : Word} (h : Perfect w) (p : w ~ v) : Perfect v :=
  ⟨p.nodup h.nodup, fun i => p.subset (h.covers i)⟩

/-- At most three distinct marked labels. The certificate uses the first
three positions for this witness whenever the word has length at least 3. -/
def Sparse (w : Word) : Prop := ∃ t : Word, t.length ≤ 3 ∧ w ⊆ t

theorem Sparse.sub {w v : Word} (h : Sparse w) (s : v ⊆ w) : Sparse v := by
  obtain ⟨t, ht, hw⟩ := h
  exact ⟨t, ht, fun _ hi => hw (s hi)⟩

theorem Sparse.short {w : Word} (h : Sparse w) (d : w.Nodup) : w.length ≤ 3 := by
  obtain ⟨t, ht, hw⟩ := h
  exact Nat.le_trans (d.length_le_of_subset hw) ht

theorem Sparse.not_perfect {w : Word} (h : Sparse w) (p : Perfect w) : False := by
  have h₁ := h.short p.nodup
  have h₂ := p.length
  omega

/-- The data entering the comparison test. -/
def Balanced (w : Word) : Prop := ∃ q : Nat, ∀ i : Letter, w.count i = q

variable {α β : Type} [DecidableEq β] {w v : List α}
    {group : α → β} {label : α → Letter}

def fiber (group : α → β) (g : β) (w : List α) :=
  w.filter (fun x => decide (group x = g))

/-- Each nonempty group of the partition uses all labels, without repeats. -/
def Stars (group : α → β) (label : α → Letter) (w : List α) : Prop :=
  ∀ x ∈ w, Perfect ((fiber group (group x) w).map label)

theorem Stars.perm (h : Stars group label w) (p : w ~ v) : Stars group label v :=
  fun x hx => (h x (p.symm.subset hx)).perm ((p.filter _).map _)

theorem Stars.block {g : β} {a r : List α}
    (h : Stars group label (a ++ r)) (ha : Block group g a r) :
    Perfect (a.map label) := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_nil a ha.nonempty
  have hstar := h x (mem_append_left r hx)
  have hin : fiber group g a = a :=
    filter_eq_self.mpr (fun y hy => decide_eq_true (ha.inside y hy))
  have hout : fiber group g r = [] :=
    filter_eq_nil_iff.mpr (fun y hy => by simp [ha.away y hy])
  rw [ha.inside x hx] at hstar
  unfold fiber at *
  simpa [filter_append, hin, hout] using hstar

theorem Stars.rest {a r : List α} (h : Stars group label (a ++ r))
    (sep : ∀ y ∈ a, ∀ x ∈ r, group y ≠ group x) :
    Stars group label r := by
  intro x hx
  have hstar := h x (mem_append_right a hx)
  have hout : fiber group (group x) a = [] :=
    filter_eq_nil_iff.mpr (fun y hy => by simp [sep y hy x hx])
  unfold fiber at *
  simpa [filter_append, hout] using hstar

/-- The common count follows from the partition, independently of
noncrossing and of the choice of two consecutive groups. -/
theorem Stars.balanced (h : Stars group label w) : Balanced (w.map label) := by
  suffices aux : ∀ n : Nat, ∀ v : List α, v.length ≤ n → Stars group label v →
      Balanced (v.map label) from aux w.length w (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro v hv _
    have he : v = [] := by simpa using hv
    subst v
    exact ⟨0, by simp⟩
  | succ n ih =>
    intro v hv hs
    by_cases hvn : v = []
    · subst v
      exact ⟨0, by simp⟩
    obtain ⟨x, hx⟩ := exists_mem_of_ne_nil v hvn
    let a := fiber group (group x) v
    let r := v.filter (fun y => !(decide (group y = group x)))
    have hp : a ++ r ~ v := filter_append_perm _ _
    have ha : Perfect (a.map label) := hs x hx
    have hr : Stars group label r := by
      apply (hs.perm hp.symm).rest
      intro y hy z hz he
      have hy' : group y = group x := of_decide_eq_true (mem_filter.mp hy).2
      have hz' : group z ≠ group x := by
        simpa using (mem_filter.mp hz).2
      exact hz' (he.symm.trans hy')
    have hrn : r.length ≤ n := by
      have hlen := hp.length_eq
      have h₆ := ha.length
      simp only [length_map, length_append] at h₆ hlen
      omega
    obtain ⟨q, hq⟩ := ih r hrn hr
    refine ⟨1 + q, fun i => ?_⟩
    rw [← (hp.map label).count_eq, map_append, count_append, ha.one, hq]

end Negami.Words
