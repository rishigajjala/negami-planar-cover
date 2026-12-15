import DartCycles

/-!
Cut and join for permutation cycles. Both conventions for composing a
transposition are used. Swapping targets cuts before the two named
darts. Swapping sources cuts just after them.
-/

namespace Negami.Darts

open List Weights Classical

variable {D : Type} {p q : D → D} {d a b c u v : List D}
    {A B : List (List D)} {x y z : D}

noncomputable def swap (x y z : D) : D :=
  if z = x then y else if z = y then x else z

@[simp] theorem swap_l (x y : D) : swap x y x = y := by simp [swap]

@[simp] theorem swap_r (x y : D) : swap x y y = x := by
  by_cases h : y = x <;> simp [swap, h]

theorem swap_fix (hx : z ≠ x) (hy : z ≠ y) : swap x y z = z := by simp [swap, hx, hy]

@[simp] theorem swap_swap (x y z : D) : swap x y (swap x y z) = z := by
  by_cases hx : z = x
  · simp [hx]
  by_cases hy : z = y
  · simp [hy]
  · rw [swap_fix hx hy, swap_fix hx hy]

theorem swap_on (nd : d.Nodup) (hx : x ∈ d) (hy : y ∈ d) : On (swap x y) d := by
  apply perm_of_size (nodup_map nd _)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_map.mp ht
    unfold swap
    split
    · exact hy
    · split <;> assumption
  · simp
  · intro a _ b _ e
    simpa using congrArg (swap x y) e

theorem chain_iff : Chain p x d y ↔ x :: d.map p = d ++ [y] := by
  refine ⟨Chain.shift, ?_⟩
  induction d generalizing x with
  | nil =>
    intro h
    simp at h
    subst y
    exact .nil _
  | cons a d ih =>
    intro h
    simp only [map_cons, cons_append, cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact .cons (ih h)

theorem chain_cons_iff : Chain p x (x :: d) y ↔ (x :: d).map p = d ++ [y] := by
  rw [chain_iff]
  simp

theorem chain_post (h : Chain p x (x :: d) y) (e : ∀ z ∈ d, q z = z) :
    Chain (q ∘ p) x (x :: d) (q y) := by
  rw [chain_cons_iff, ← map_map, chain_cons_iff.mp h, map_append]
  have eq : d.map q = d := by simpa using map_congr_left (g := id) e
  simp [eq]

theorem chain_pre (h : Chain p x (x :: d) y) (e : ∀ z ∈ d, q z = z)
    (hz : q z = x) : Chain (p ∘ q) z (z :: d) y := by
  rw [chain_cons_iff, ← map_map, map_cons, hz]
  have eq : d.map q = d := by simpa using map_congr_left (g := id) e
  rw [eq]
  exact chain_cons_iff.mp h

theorem cycle_rebase (h : Cycle p (u ++ (x :: v))) :
    Chain p x ((x :: v) ++ u) x := by
  obtain ⟨_, path⟩ := h.closed
  obtain ⟨_, l, r⟩ := path.split
  cases r with
  | cons tail => exact (Chain.cons tail).append l

theorem cycle_root (h : Cycle p a) (hx : x ∈ a) :
    ∃ u, a ~ x :: u ∧ Chain p x (x :: u) x := by
  obtain ⟨l, r, rfl⟩ := append_of_mem hx
  exact ⟨_, perm_append_comm, cycle_rebase h⟩

theorem chain_pair (h : Chain p x ((x :: u) ++ y :: v) x) :
    Chain p x (x :: u) y ∧ Chain p y (y :: v) x := by
  obtain ⟨_, l, r⟩ := h.split
  cases r with
  | cons tail => exact ⟨l, .cons tail⟩

theorem pair_avoid (h : ((x :: u) ++ y :: v).Nodup) :
    (∀ z ∈ u, swap x y z = z) ∧ (∀ z ∈ v, swap x y z = z) := by
  obtain ⟨hu, hv, hd⟩ := nodup_append.mp h
  obtain ⟨hxu, _⟩ := nodup_cons.mp hu
  obtain ⟨hyv, _⟩ := nodup_cons.mp hv
  refine ⟨fun z hz => swap_fix (fun he => hxu (he ▸ hz)) ?_,
    fun z hz => swap_fix ?_ (fun he => hyv (he ▸ hz))⟩
  · exact hd z (mem_cons_of_mem _ hz) y mem_cons_self
  · exact (hd x mem_cons_self z (mem_cons_of_mem _ hz)).symm

theorem first_two {x y : D} (u v : List D) :
    ((x :: u) ++ y :: v) ~ ((y :: u) ++ x :: v) :=
  (Perm.cons _ perm_middle).trans ((Perm.swap _ _ _).trans (Perm.cons _ perm_middle.symm))

theorem Cycles.replace_one (h : Cycles p d (a :: A))
    (eq : ∀ x ∈ A.flatten, p x = q x) (e : B.flatten ~ a)
    (hb : ∀ b ∈ B, Cycle q b) : Cycles q d (B ++ A) := by
  refine ⟨h.nodup, ?_, ?_⟩
  · rw [flatten_append]
    exact (e.append_right _).trans h.cover
  intro b hm
  rcases mem_append.mp hm with hm | hm
  · exact hb _ hm
  · exact (h.tail.congr eq).cycle _ hm

theorem Cycles.replace_two (h : Cycles p d (a :: b :: A))
    (eq : ∀ x ∈ A.flatten, p x = q x) (e : c ~ a ++ b) (hc : Cycle q c) :
    Cycles q d (c :: A) := by
  refine ⟨h.nodup, ?_, ?_⟩
  · simp only [flatten_cons] at *
    have T := e.append_right A.flatten
    rw [append_assoc] at T
    exact T.trans h.cover
  intro u hu
  rcases mem_cons.mp hu with rfl | hu
  · exact hc
  · exact (h.tail.tail.congr eq).cycle _ hu

theorem Cycles.cut (h : Cycles p d (a :: A))
    (e : a ~ ((x :: u) ++ y :: v)) (r : Chain p x ((x :: u) ++ y :: v) x) :
    Cycles (swap x y ∘ p) d ((x :: u) :: (y :: v) :: A) ∧
    Cycles (p ∘ swap x y) d ((y :: u) :: (x :: v) :: A) := by
  have hx : x ∈ a := e.symm.subset (by simp)
  have hy : y ∈ a := e.symm.subset (by simp)
  have avoid (z : D) (hz : z ∈ A.flatten) : swap x y z = z :=
    swap_fix (fun he => h.disjoint hx (he ▸ hz)) (fun he => h.disjoint hy (he ▸ hz))
  obtain ⟨eu, ev⟩ := pair_avoid (e.nodup (h.part mem_cons_self))
  obtain ⟨lu, lv⟩ := chain_pair r
  constructor
  · refine h.replace_one (B := [x :: u, y :: v])
      (fun z hz => (avoid _ (h.tail.on.closed hz)).symm) ?_ ?_
    · simpa using e.symm
    · intro b hb
      simp only [mem_cons, not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨by simp, _, by simpa using chain_post lu eu⟩
      · exact ⟨by simp, _, by simpa using chain_post lv ev⟩
  · refine h.replace_one (B := [y :: u, x :: v])
      (fun z hz => by simp [avoid z hz]) ?_ ?_
    · simpa using (first_two u v).trans e.symm
    · intro b hb
      simp only [mem_cons, not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨by simp, y, chain_pre lu eu (swap_r _ _)⟩
      · exact ⟨by simp, x, chain_pre lv ev (swap_l _ _)⟩

theorem Cycles.cut_count (h : Cycles p d A) (hx : x ∈ d)
    (hr : Reach p x y) (hne : x ≠ y) :
    (∃ B, Cycles (swap x y ∘ p) d B ∧ B.length = A.length + 1) ∧
    (∃ B, Cycles (p ∘ swap x y) d B ∧ B.length = A.length + 1) := by
  obtain ⟨a, ha, mx⟩ := h.locate hx
  have my := (h.class_iff ha mx).mp hr
  obtain ⟨A', e, h'⟩ := h.front ha
  obtain ⟨u, eu, ru⟩ := cycle_root (h.cycle _ ha) mx
  have hy : y ∈ u := (mem_cons.mp (eu.subset my)).resolve_left hne.symm
  obtain ⟨l, r, rfl⟩ := append_of_mem hy
  obtain ⟨c, c'⟩ := h'.cut (u := l) (v := r) eu ru
  exact ⟨⟨_, c, by simp [e.length_eq]⟩, ⟨_, c', by simp [e.length_eq]⟩⟩

theorem Cycles.join (h : Cycles p d (a :: b :: A))
    (hx : x ∈ a) (hy : y ∈ b) :
    (∃ c, c ~ a ++ b ∧ Cycles (swap x y ∘ p) d (c :: A)) ∧
    (∃ c, c ~ a ++ b ∧ Cycles (p ∘ swap x y) d (c :: A)) := by
  obtain ⟨u, eu, lu⟩ := cycle_root (h.cycle _ mem_cons_self) hx
  obtain ⟨v, ev, lv⟩ := cycle_root (h.tail.cycle _ mem_cons_self) hy
  have e := eu.append ev
  have nd : (a ++ b).Nodup := by
    have nd := h.flat
    rw [flatten_cons, flatten_cons, ← append_assoc] at nd
    exact (nodup_append.mp nd).1
  obtain ⟨hu, hv⟩ := pair_avoid (e.nodup nd)
  have avoid (z : D) (hz : z ∈ A.flatten) : swap x y z = z :=
    swap_fix (fun he => h.disjoint hx (mem_flatten.mpr (by
      obtain ⟨t, ht, hzt⟩ := mem_flatten.mp hz
      exact ⟨t, mem_cons_of_mem _ ht, he ▸ hzt⟩)))
      (fun he => h.tail.disjoint hy (he ▸ hz))
  constructor
  · refine ⟨_, e.symm, h.replace_two
      (fun _ hz => (avoid _ (h.tail.tail.on.closed hz)).symm) e.symm ⟨by simp, x, ?_⟩⟩
    have left := chain_post lu hu
    have right := chain_post lv hv
    rw [swap_l] at left
    rw [swap_r] at right
    exact left.append right
  · have e' := (first_two u v).trans e.symm
    refine ⟨_, e', h.replace_two
      (fun z hz => by simp [avoid z hz]) e' ⟨by simp, y, ?_⟩⟩
    exact (chain_pre lu hu (swap_r _ _)).append (chain_pre lv hv (swap_l _ _))

theorem Cycles.separate (h : Cycles p d A) (hx : x ∈ d)
    (hy : y ∈ d) (hn : ¬Reach p x y) :
    ∃ a b R, A ~ a :: b :: R ∧ x ∈ a ∧ y ∈ b ∧ Cycles p d (a :: b :: R) := by
  obtain ⟨a, ha, mx⟩ := h.locate hx
  obtain ⟨b, hb, my⟩ := h.locate hy
  obtain ⟨S, e, hS⟩ := h.front ha
  have ms : b ∈ S := (mem_cons.mp (e.subset hb)).resolve_left (fun he =>
    hn (cycle_reach (h.cycle _ ha) mx (he ▸ my)))
  obtain ⟨R, e', _⟩ := hS.tail.front ms
  have t := e.trans (e'.cons a)
  exact ⟨_, _, _, t, mx, my, h.reorder t⟩

theorem Cycles.join_count (h : Cycles p d A) (hx : x ∈ d)
    (hy : y ∈ d) (hn : ¬Reach p x y) :
    (∃ B, Cycles (swap x y ∘ p) d B ∧ B.length + 1 = A.length) ∧
    (∃ B, Cycles (p ∘ swap x y) d B ∧ B.length + 1 = A.length ∧
      Reach (p ∘ swap x y) x y) := by
  obtain ⟨a, b, R, e, mx, my, hR⟩ := h.separate hx hy hn
  obtain ⟨⟨c, _, hc⟩, ⟨c', ec', hc'⟩⟩ := hR.join mx my
  refine ⟨⟨_, hc, by simp [e.length_eq]⟩, ⟨_, hc', by simp [e.length_eq], ?_⟩⟩
  exact cycle_reach (hc'.cycle _ mem_cons_self)
    (ec'.symm.subset (mem_append_left b mx)) (ec'.symm.subset (mem_append_right a my))

end Negami.Darts
