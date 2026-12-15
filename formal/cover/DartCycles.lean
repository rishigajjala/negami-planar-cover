import Incidence

/-!
Finite permutations represented by disjoint cycles. The support is an
explicit finite list. A function need only permute that support. This
allows restriction to components without changing the ambient dart type.
-/

namespace Negami.Darts

open List Weights

variable {D E : Type} {p q : D → D} {d a b c : List D}
    {A B : List (List D)} {x y z : D}

theorem prefix_perm (h : a.Nodup) (s : a ⊆ d) :
    ∃ b, d ~ a ++ b := by
  classical
  induction a generalizing d with
  | nil => exact ⟨d, .rfl⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := nodup_cons.mp h
    have hxd := s (mem_cons_self (a := x) (l := xs))
    obtain ⟨b, hb⟩ := ih (d := d.erase x) hn (by
      intro y hy
      exact (mem_erase_of_ne (a := y) (b := x) (fun he => hx (he ▸ hy))).mpr (s (mem_cons_of_mem _ hy)))
    exact ⟨b, (perm_cons_erase hxd).trans (hb.cons _)⟩

theorem perm_of_size (h : a.Nodup) (s : a ⊆ d) (e : a.length = d.length) : a ~ d := by
  obtain ⟨b, hb⟩ := prefix_perm h s
  have l := hb.length_eq
  rw [length_append] at l
  have : b = [] := eq_nil_of_length_eq_zero (by omega)
  simpa [this] using hb.symm

theorem nodup_map {f : D → E} (hn : d.Nodup)
    (hi : ∀ x ∈ d, ∀ y ∈ d, f x = f y → x = y) : (d.map f).Nodup := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := nodup_cons.mp hn
    refine nodup_cons.mpr ⟨?_, ih hxs (fun a ha b hb =>
      hi a (mem_cons_of_mem _ ha) b (mem_cons_of_mem _ hb))⟩
    intro h
    obtain ⟨y, hy, eq⟩ := mem_map.mp h
    exact hx ((hi y (mem_cons_of_mem _ hy) x mem_cons_self eq) ▸ hy)

theorem map_inj {f : D → E} (hn : (d.map f).Nodup)
    (hx : x ∈ d) (hy : y ∈ d) (e : f x = f y) : x = y := by
  induction d with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨head, tail⟩ := nodup_cons.mp hn
    rcases mem_cons.mp hx with rfl | hx' <;> rcases mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (head (mem_map.mpr ⟨_, hy', e.symm⟩))
    · exact False.elim (head (mem_map.mpr ⟨_, hx', e⟩))
    · exact ih tail hx' hy'

theorem map_nd {f : D → E} (hn : (d.map f).Nodup) : d.Nodup := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h, ht⟩ := nodup_cons.mp hn
    exact nodup_cons.mpr ⟨fun hx => h (mem_map_of_mem hx), ih ht⟩

theorem parts_nd (h : A.flatten.Nodup) (ha : a ∈ A) : a.Nodup := by
  obtain ⟨l, r, rfl⟩ := append_of_mem ha
  simp only [flatten_append, flatten_cons, nodup_append] at h
  exact h.2.1.1

theorem parts_sep (h : (a :: A).flatten.Nodup) (hb : b ∈ A)
    (hx : x ∈ a) (hy : y ∈ b) : x ≠ y :=
  (nodup_append.mp h).2.2 x hx y (mem_flatten.mpr ⟨_, hb, hy⟩)

def On (p : D → D) (d : List D) : Prop := d.map p ~ d

def Closed (p : D → D) (d : List D) : Prop := ∀ ⦃x⦄, x ∈ d → p x ∈ d

theorem On.closed (h : On p d) : Closed p d :=
  fun _ hx => Perm.subset h (mem_map_of_mem hx)

theorem On.surj (h : On p d) (hx : x ∈ d) : ∃ y ∈ d, p y = x :=
  mem_map.mp (Perm.subset (Perm.symm h) hx)

theorem On.inj (h : On p d) (nd : d.Nodup) (hx : x ∈ d) (hy : y ∈ d)
    (he : p x = p y) : x = y :=
  map_inj (Perm.nodup (Perm.symm h) nd) hx hy he

theorem On.comp (hp : On p d) (hq : On q d) : On (p ∘ q) d := by
  unfold On at *
  rw [← map_map]
  exact (hq.map p).trans hp

theorem On.restrict (hp : On p d) (nd : d.Nodup) (s : a ⊆ d)
    (ha : a.Nodup) (h : Closed p a) : On p a := by
  apply perm_of_size (nodup_map ha (fun _ hx _ hy => hp.inj nd (s hx) (s hy)))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact h hy
  · simp

inductive Reach (p : D → D) (x : D) : D → Prop where
  | refl : Reach p x x
  | step {y : D} : Reach p x y → Reach p x (p y)

theorem Reach.trans (h : Reach p x y) (k : Reach p y z) : Reach p x z := by
  induction k with
  | refl => exact h
  | step _ ih => exact .step ih

theorem Reach.mem (h : Reach p x y) (ha : Closed p a) (hx : x ∈ a) : y ∈ a := by
  induction h with
  | refl => exact hx
  | step _ ih => exact ha ih

theorem Reach.congr (h : Reach p x y) (ha : Closed p a) (hx : x ∈ a)
    (he : ∀ x ∈ a, p x = q x) : Reach q x y := by
  induction h with
  | refl => exact .refl
  | step h ih =>
    rw [he _ (h.mem ha hx)]
    exact .step ih

theorem chain_congr (h : Chain p x a y) (he : ∀ z ∈ a, p z = q z) :
    Chain q x a y := by
  induction h with
  | nil => exact .nil _
  | @cons z y zs tail ih =>
    apply Chain.cons
    rw [← he z mem_cons_self]
    exact ih (fun u hu => he _ (mem_cons_of_mem _ hu))

theorem cycle_congr (h : Cycle p a) (he : ∀ z ∈ a, p z = q z) : Cycle q a := by
  obtain ⟨x, hx⟩ := h.closed
  exact ⟨h.nonempty, x, chain_congr hx he⟩

theorem chain_map {f : D → E} {g : E → E} (h : Chain p x a y)
    (he : ∀ z ∈ a, f (p z) = g (f z)) : Chain g (f x) (a.map f) (f y) := by
  induction h with
  | nil => exact .nil _
  | @cons z y zs tail ih =>
    apply Chain.cons
    rw [← he z mem_cons_self]
    exact ih (fun u hu => he _ (mem_cons_of_mem _ hu))

theorem cycle_map {f : D → E} {g : E → E} (h : Cycle p a)
    (he : ∀ z ∈ a, f (p z) = g (f z)) : Cycle g (a.map f) := by
  obtain ⟨x, hx⟩ := h.closed
  exact ⟨by simpa using h.nonempty, f x, chain_map hx he⟩

theorem chain_reach (h : Chain p x a y) (hz : z ∈ a) : Reach p x z := by
  induction h with
  | nil => simp at hz
  | cons _ ih =>
    rcases mem_cons.mp hz with rfl | hz
    · exact .refl
    · exact (Reach.step Reach.refl).trans (ih hz)

theorem cycle_reach (h : Cycle p a) (hx : x ∈ a) (hy : y ∈ a) : Reach p x y := by
  obtain ⟨b, hb, path⟩ := h.root hx
  exact chain_reach path (hb.subset hy)

theorem cycle_closed (h : Cycle p a) : Closed p a := On.closed h.perm

theorem cycle_perm (ha : Cycle p a) (hb : Cycle p b) (na : a.Nodup) (nb : b.Nodup)
    (hx : x ∈ a) (hy : x ∈ b) : a ~ b := by
  apply (perm_ext_iff_of_nodup na nb).mpr
  intro y
  exact ⟨fun hz => (cycle_reach ha hx hz).mem (cycle_closed hb) hy,
    fun hz => (cycle_reach hb hy hz).mem (cycle_closed ha) hx⟩

/-- Witnesses for the cycle decomposition of a permutation. -/
structure Cycles (p : D → D) (d : List D) (A : List (List D)) : Prop where
  nodup : d.Nodup
  cover : A.flatten ~ d
  cycle : ∀ a ∈ A, Cycle p a

theorem Cycles.flat (h : Cycles p d A) : A.flatten.Nodup := h.cover.symm.nodup h.nodup

theorem Cycles.part (h : Cycles p d A) (ha : a ∈ A) : a.Nodup :=
  parts_nd h.flat ha

theorem Cycles.sub (h : Cycles p d A) (ha : a ∈ A) : a ⊆ d :=
  fun _ hx => h.cover.subset (mem_flatten.mpr ⟨_, ha, hx⟩)

theorem Cycles.locate (h : Cycles p d A) (hx : x ∈ d) : ∃ a ∈ A, x ∈ a :=
  mem_flatten.mp (h.cover.symm.subset hx)

theorem Cycles.on (h : Cycles p d A) : On p d := by
  have aux (xs : List (List D)) (hc : ∀ a ∈ xs, Cycle p a) :
      xs.flatten.map p ~ xs.flatten := by
    induction xs with
    | nil => exact .rfl
    | cons a xs ih =>
      rw [flatten_cons, map_append]
      exact (hc a mem_cons_self).perm.append (ih (fun _ hb => hc _ (mem_cons_of_mem _ hb)))
  exact ((h.cover.symm.map p).trans (aux A h.cycle)).trans h.cover

theorem Cycles.reorder (h : Cycles p d A) (e : A ~ B) : Cycles p d B :=
  ⟨h.nodup, e.symm.flatten.trans h.cover, fun _ hb => h.cycle _ (e.symm.subset hb)⟩

theorem Cycles.cast (h : Cycles p d A) (e : d ~ a) : Cycles p a A :=
  ⟨e.nodup h.nodup, h.cover.trans e, h.cycle⟩

theorem Cycles.congr (h : Cycles p d A) (eq : ∀ x ∈ d, p x = q x) : Cycles q d A :=
  ⟨h.nodup, h.cover, fun _ ha => cycle_congr (h.cycle _ ha) (fun _ hx => eq _ (h.sub ha hx))⟩

theorem Cycles.length_le (h : Cycles p d A) : A.length ≤ d.length := by
  have aux (xs : List (List D)) (hc : ∀ a ∈ xs, Cycle p a) :
      xs.length ≤ xs.flatten.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have hp := length_pos_iff.mpr (hc a mem_cons_self).nonempty
      have ht := ih (fun _ hb => hc _ (mem_cons_of_mem _ hb))
      rw [length_cons, flatten_cons, length_append]
      omega
  exact Nat.le_trans (aux A h.cycle) (Nat.le_of_eq h.cover.length_eq)

theorem Cycles.length_eq (h : Cycles p d A) (k : Cycles p d B) :
    A.length = B.length := by
  induction A generalizing d B with
  | nil =>
    have e : d = [] := h.cover.nil_eq.symm
    have t := k.length_le
    simp [e] at t
    simp [t]
  | cons a A ih =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h.cycle a mem_cons_self).nonempty
    obtain ⟨b, hb, hy⟩ := k.locate (h.sub mem_cons_self hx)
    have e := cycle_perm (h.cycle _ mem_cons_self) (k.cycle _ hb)
      (h.part mem_cons_self) (k.part hb) hx hy
    obtain ⟨l, r, rfl⟩ := append_of_mem hb
    have k' := k.reorder (perm_middle (a := b) (l₁ := l) (l₂ := r))
    have t : A.flatten ~ (l ++ r).flatten := by
      apply (perm_append_left_iff a).mp
      exact (h.cover.trans k'.cover.symm).trans (e.symm.append_right _)
    have ha : Cycles p A.flatten A :=
      ⟨(nodup_append.mp h.flat).2.1, .rfl, fun _ he => h.cycle _ (mem_cons_of_mem _ he)⟩
    have hb' : Cycles p A.flatten (l ++ r) :=
      ⟨ha.nodup, t.symm, fun _ he => k'.cycle _ (mem_cons_of_mem _ he)⟩
    have len := ih ha hb'
    simp only [length_cons, length_append] at len ⊢
    omega


theorem On.find_cycle (hp : On p d) (hd : d ≠ []) :
    ∃ a, Cycle p a ∧ a.Nodup ∧ a ⊆ d := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hd
  suffices aux : ∀ (n : Nat) {a : List D} {y : D},
      d.length < a.length + n → Chain p x a y → a.Nodup → a ⊆ d → y ∈ d →
      ∃ b, Cycle p b ∧ b.Nodup ∧ b ⊆ d from
    aux (d.length + 1) (by simp) (.nil _) (by simp) (by simp) hx
  intro n
  induction n with
  | zero =>
    intro a y h _ nd sub _
    have := nd.length_le_of_subset sub
    omega
  | succ n ih =>
    intro a y h path nd sub hy
    by_cases he : y ∈ a
    · obtain ⟨u, v, rfl⟩ := append_of_mem he
      obtain ⟨_, _, path⟩ := path.split
      cases path with
      | cons tail =>
        exact ⟨_, ⟨by simp, _, .cons tail⟩, (nodup_append.mp nd).2.1,
          fun _ hz => sub (mem_append_right u hz)⟩
    · have more := path.append (.cons (.nil _))
      refine ih (a := a ++ [y]) (by simp; omega) more ?_ ?_ (hp.closed hy)
      · simp [nodup_append, nd]
        exact fun _ hz heq => he (heq ▸ hz)
      · intro z hz
        rcases mem_append.mp hz with hz | hz
        · exact sub hz
        · simpa using (mem_singleton.mp hz) ▸ hy

theorem On.cycles (hp : On p d) (nd : d.Nodup) : ∃ A, Cycles p d A := by
  suffices aux : ∀ (n : Nat) {a : List D}, a.length ≤ n → On p a →
      a.Nodup → ∃ A, Cycles p a A by
    exact aux d.length (Nat.le_refl _) hp nd
  intro n
  induction n with
  | zero =>
    intro a h _ _
    have : a = [] := eq_nil_of_length_eq_zero (by omega)
    subst a
    exact ⟨[], ⟨by simp, .rfl, by simp⟩⟩
  | succ n ih =>
    intro a h ha nda
    by_cases he : a = []
    · subst a
      exact ⟨[], ⟨by simp, .rfl, by simp⟩⟩
    obtain ⟨u, hu, nu, su⟩ := ha.find_cycle he
    obtain ⟨v, e⟩ := prefix_perm nu su
    have nv := (nodup_append.mp (e.nodup nda)).2.1
    have hv : On p v := by
      have eq := ((e.symm.map p).trans ha).trans e
      rw [map_append] at eq
      exact (perm_append_left_iff u).mp ((hu.perm.symm.append_right _).trans eq)
    have hl := e.length_eq
    have hn := length_pos_iff.mpr hu.nonempty
    rw [length_append] at hl
    obtain ⟨A, hA⟩ := ih (a := v) (by omega) hv nv
    refine ⟨u :: A, nda, ((hA.cover.append_left u).trans e.symm), ?_⟩
    intro b hb
    rcases mem_cons.mp hb with rfl | hb
    · exact hu
    · exact hA.cycle _ hb

theorem Cycles.append (h : Cycles p a A) (k : Cycles p b B)
    (nd : (a ++ b).Nodup) : Cycles p (a ++ b) (A ++ B) := by
  refine ⟨nd, ?_, ?_⟩
  · rw [flatten_append]
    exact h.cover.append k.cover
  · intro l hl
    rcases mem_append.mp hl with hl | hl
    · exact h.cycle _ hl
    · exact k.cycle _ hl

theorem Cycles.front (h : Cycles p d A) (ha : a ∈ A) :
    ∃ B, A ~ a :: B ∧ Cycles p d (a :: B) := by
  obtain ⟨l, r, rfl⟩ := append_of_mem ha
  exact ⟨_, perm_middle, h.reorder perm_middle⟩

theorem Cycles.tail (h : Cycles p d (a :: A)) : Cycles p A.flatten A :=
  ⟨(nodup_append.mp h.flat).2.1, .rfl, fun _ hb => h.cycle _ (mem_cons_of_mem _ hb)⟩

theorem Cycles.disjoint (h : Cycles p d (a :: A)) (hx : x ∈ a) :
    x ∉ A.flatten :=
  fun hx' => (nodup_append.mp h.flat).2.2 x hx x hx' rfl

theorem Cycles.unique (h : Cycles p d A) (ha : a ∈ A) (hb : b ∈ A)
    (hx : x ∈ a) (hy : x ∈ b) : a = b := by
  obtain ⟨B, e, k⟩ := h.front ha
  rcases mem_cons.mp (e.subset hb) with hba | hf
  · exact hba.symm
  · exact False.elim (k.disjoint hx (mem_flatten.mpr ⟨_, hf, hy⟩))

theorem Cycles.class_iff (h : Cycles p d A) (ha : a ∈ A) (hx : x ∈ a) :
    Reach p x y ↔ y ∈ a :=
  ⟨fun r => r.mem (cycle_closed (h.cycle _ ha)) hx, cycle_reach (h.cycle _ ha) hx⟩

theorem Cycles.move (h : Cycles p d A) (r : Reach p x y) (hx : x ∈ d) :
    Reach p y x := by
  obtain ⟨a, ha, hm⟩ := h.locate hx
  exact cycle_reach (h.cycle _ ha) ((h.class_iff ha hm).mp r) hm

theorem Cycles.ne_of_two (h : Cycles p d A) (hc : 1 < A.length) :
    ∃ x ∈ d, ∃ y ∈ d, ¬Reach p x y := by
  match A with
  | [] | [_] => simp at hc
  | a :: b :: A =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h.cycle a mem_cons_self).nonempty
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (h.cycle b (by simp)).nonempty
    exact ⟨x, h.sub mem_cons_self hx, y, h.sub (by simp) hy, fun r =>
      h.disjoint ((h.class_iff mem_cons_self hx).mp r) (mem_flatten.mpr ⟨b, by simp, hy⟩)⟩

theorem Cycles.of_id (hd : d.Nodup) : Cycles id d (d.map (fun x => [x])) := by
  refine ⟨hd, ?_, ?_⟩
  · induction d with
    | nil => exact .rfl
    | cons x xs ih =>
      exact (ih (nodup_cons.mp hd).2).cons _
  · intro a ha
    obtain ⟨x, _, rfl⟩ := mem_map.mp ha
    exact ⟨by simp, x, .cons (.nil x)⟩

end Negami.Darts
