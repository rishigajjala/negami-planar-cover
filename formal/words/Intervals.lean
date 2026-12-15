import Std

/-!
The marked word is a list of occurrences. The map `group` records their
partition. A group can have any positive size here. In particular no
fixed bound on the size of the word or the number of groups is used.
-/

namespace Negami.Words

open List

variable {α β : Type} {group : α → β} {w : List α}

/-- No two distinct groups alternate at four positions. -/
def Noncrossing (group : α → β) (w : List α) : Prop :=
  ∀ a b c d, [a, b, c, d] <+ w → group a = group c → group b = group d →
    group a = group b

theorem Noncrossing.sub {v : List α} (hw : Noncrossing group w) (hv : v <+ w) :
    Noncrossing group v :=
  fun a b c d h => hw a b c d (h.trans hv)

/-- Rotating the cut preserves the four-position test. -/
theorem Noncrossing.rotate {p q : List α} (h : Noncrossing group (p ++ q)) :
    Noncrossing group (q ++ p) := by
  intro a b c d hsub hac hbd
  obtain ⟨u, v, heq, hu, hv⟩ := sublist_append_iff.mp hsub
  have hrot := hv.append hu
  cases u with
  | nil =>
    simp at heq
    subst v
    exact h a b c d (by simpa using hrot) hac hbd
  | cons x u =>
    cases u with
    | nil =>
      simp at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hac.trans (h _ _ _ _ hrot hbd hac.symm).symm
    | cons y u =>
      cases u with
      | nil =>
        simp at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        exact hac.trans ((h _ _ _ _ hrot hac.symm hbd.symm).trans hbd.symm)
      | cons z u =>
        cases u with
        | nil =>
          simp at heq
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
          exact (h _ _ _ _ hrot hbd.symm hac).symm.trans hbd.symm
        | cons t u =>
          simp at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          exact h _ _ _ _ hrot hac hbd

/-- All the members of group g, together, with none in the complement. -/
structure Block (group : α → β) (g : β) (middle outside : List α) : Prop where
  nonempty : middle ≠ []
  inside : ∀ x ∈ middle, group x = g
  away : ∀ x ∈ outside, group x ≠ g

/-- First take a whole block in the tail. If the head belongs to this
block, then either it extends the block or the intervening gap is nonempty.
A whole block of that gap cannot occur again after the gap. -/
theorem linear_block (hn : w ≠ []) (hnc : Noncrossing group w) :
    ∃ g p a s, w = p ++ (a ++ s) ∧ Block group g a (s ++ p) := by
  suffices aux : ∀ n : Nat, ∀ v : List α, v.length ≤ n → v ≠ [] → Noncrossing group v →
      ∃ g p a s, v = p ++ (a ++ s) ∧ Block group g a (s ++ p) from
    aux w.length w (Nat.le_refl _) hn hnc
  intro n
  induction n with
  | zero =>
    intro v hv hvn
    simp at hv
    contradiction
  | succ n ih =>
    intro v hv hvn h
    obtain ⟨x, t, rfl⟩ := exists_cons_of_ne_nil hvn
    simp only [length_cons, Nat.succ_le_succ_iff] at hv
    by_cases ht : t = []
    · subst t
      exact ⟨group x, [], [x], [], rfl, by simp, by simp, by simp⟩
    obtain ⟨g, p, a, s, rfl, ha⟩ := ih t hv ht (h.sub (sublist_cons_self _ _))
    by_cases hx : group x = g
    · by_cases hp : p = []
      · subst p
        refine ⟨g, [], x :: a, s, rfl, by simp, ?_, ha.away⟩
        intro y hy
        rcases mem_cons.mp hy with rfl | hya
        · exact hx
        exact ha.inside y hya
      have hplen : p.length ≤ n := by
        simp only [length_append] at hv
        omega
      have hncP : Noncrossing group p :=
        h.sub ((sublist_append_left p (a ++ s)).cons x)
      obtain ⟨k, l, b, r, rfl, hb⟩ := ih p hplen hp hncP
      obtain ⟨y, hy⟩ := exists_mem_of_ne_nil b hb.nonempty
      have hyp : y ∈ l ++ (b ++ r) := by simp [hy]
      have hyk := hb.inside y hy
      have hyg := ha.away y (mem_append_right s hyp)
      obtain ⟨z, hz⟩ := exists_mem_of_ne_nil a ha.nonempty
      refine ⟨k, x :: l, b, r ++ (a ++ s), by simp [append_assoc], hb.nonempty, hb.inside, ?_⟩
      intro u hu huk
      simp only [mem_append, mem_cons] at hu
      rcases hu with (hr | ha' | hs) | rfl | hl
      · exact hb.away u (mem_append_left l hr) huk
      · exact hyg (hyk.trans (huk.symm.trans (ha.inside u ha')))
      · have hsub : [x, y, z, u] <+ x :: ((l ++ (b ++ r)) ++ (a ++ s)) :=
          ((singleton_sublist.mpr hyp).append
            ((singleton_sublist.mpr hz).append (singleton_sublist.mpr hs))).cons_cons x
        have heq := h x y z u hsub (hx.trans (ha.inside z hz).symm) (hyk.trans huk.symm)
        exact hyg (heq.symm.trans hx)
      · exact hyg (hyk.trans (huk.symm.trans hx))
      · exact hb.away u (mem_append_right r hl) huk
    · refine ⟨g, x :: p, a, s, rfl, ha.nonempty, ha.inside, ?_⟩
      intro u hu
      simp only [mem_append, mem_cons] at hu
      rcases hu with hs | rfl | hp
      · exact ha.away u (mem_append_left p hs)
      · exact hx
      · exact ha.away u (mem_append_right s hp)

/-- Lemma 9. The first block `a` lies wholly inside the given linear cut.
The complement `s ++ p`, taken in circular order, contains the second
whole block `b`. This allows the second block to cross that cut. -/
theorem two_cyclic_blocks (hnc : Noncrossing group w)
    (many : ∃ x ∈ w, ∃ y ∈ w, group x ≠ group y) :
    ∃ g k p a s l b r,
      w = p ++ (a ++ s) ∧ s ++ p = l ++ (b ++ r) ∧
      g ≠ k ∧ Block group g a (s ++ p) ∧ Block group k b (r ++ (a ++ l)) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := many
  have hwn : w ≠ [] := by intro h; simp [h] at hx
  obtain ⟨g, p, a, s, rfl, ha⟩ := linear_block hwn hnc
  have hsp : s ++ p ≠ [] := by
    intro he
    obtain ⟨rfl, rfl⟩ := append_eq_nil_iff.mp he
    simp at hx hy
    exact hxy ((ha.inside x hx).trans (ha.inside y hy).symm)
  have hnc' : Noncrossing group (s ++ p) := by
    have hc := hnc.rotate
    rw [append_assoc] at hc
    exact hc.sub (sublist_append_right a _)
  obtain ⟨k, l, b, r, hsplit, hb⟩ := linear_block hsp hnc'
  have hgk : g ≠ k := by
    obtain ⟨z, hz⟩ := exists_mem_of_ne_nil b hb.nonempty
    have hzg := ha.away z (by rw [hsplit]; simp [hz])
    exact fun he => hzg ((hb.inside z hz).trans he.symm)
  refine ⟨g, k, p, a, s, l, b, r, rfl, hsplit, hgk, ha, hb.nonempty, hb.inside, ?_⟩
  intro u hu
  simp only [mem_append] at hu
  rcases hu with hr | hau | hl
  · exact hb.away u (mem_append_left l hr)
  · exact fun he => hgk ((ha.inside u hau).symm.trans he)
  · exact hb.away u (mem_append_right r hl)

end Negami.Words
