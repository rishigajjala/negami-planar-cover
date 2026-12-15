import DartComponent

/-!
First-return permutations on retained darts. A first return can skip
any finite number of discarded darts. Every old cycle meeting the
retained set becomes one cycle, in precisely the filtered order.
-/

namespace Negami.Darts

open List Weights Classical

variable {D E : Type} {p q : D → D} {d a b c u v : List D}
    {A B : List (List D)} {P : D → Prop} {x y z : D}

def First (p : D → D) (P : D → Prop) (x y : D) : Prop :=
  P y ∧ ∃ l, Chain p (p x) l y ∧ ∀ t ∈ l, ¬ P t

theorem First.now (h : P (p x)) : First p P x (p x) :=
  ⟨h, [], .nil _, by simp⟩

theorem First.skip_one (h : ¬ P (p x)) (k : P (p (p x))) : First p P x (p (p x)) :=
  ⟨k, [p x], .cons (.nil _), by simp [h]⟩

theorem First.skip_two (h : ¬ P (p x)) (k : ¬ P (p (p x))) (l : P (p (p (p x)))) :
    First p P x (p (p (p x))) :=
  ⟨l, [p x,p (p x)], .cons (.cons (.nil _)), by simp [h,k]⟩

theorem chain_prefix (h : Chain p x a y) (k : Chain p x b z)
    (ha : ∀ w ∈ a, ¬ P w) (hz : P z) : ∃ r, b = a ++ r ∧ Chain p y r z := by
  induction h generalizing b with
  | nil => exact ⟨_, rfl, k⟩
  | cons tail ih =>
    cases k with
    | nil => exact False.elim (ha _ mem_cons_self hz)
    | cons tail' =>
      obtain ⟨r, rfl, path⟩ := ih tail' (fun _ hm => ha _ (mem_cons_of_mem _ hm))
      exact ⟨r, rfl, path⟩

theorem chain_return (h : Chain p x a y) (hx : P x) (hy : P y)
    (first : ∀ z ∈ a, P z → First p P z (q z)) :
    Chain q x (select P a) y := by
  suffices aux : ∀ (n : Nat) {a : List D} {x : D}, a.length ≤ n →
      Chain p x a y → P x → (∀ z ∈ a, P z → First p P z (q z)) →
      Chain q x (select P a) y by
    exact aux a.length (Nat.le_refl _) h hx first
  intro n
  induction n with
  | zero =>
    intro a x hl h _ _
    have he : a = [] := eq_nil_of_length_eq_zero (by omega)
    subst a
    cases h
    exact .nil _
  | succ n ih =>
    intro a x hl h hx first
    cases h with
    | nil => exact .nil _
    | @cons x _ xs tail =>
      obtain ⟨hy', l, path, nl⟩ := first _ mem_cons_self hx
      obtain ⟨r, rfl, rest⟩ := chain_prefix path tail nl hy
      have e : select P l = [] := filter_eq_nil_iff.mpr
        (fun z hz he => nl z hz (of_decide_eq_true he))
      rw [select_yes hx, select_append, e, nil_append]
      simp only [length_cons, length_append] at hl
      exact .cons (ih (by omega) rest hy'
        (fun z hz => first z (mem_cons_of_mem _ (mem_append_right _ hz))))

theorem cycle_rotate (h : Cycle p (a ++ b)) : Cycle p (b ++ a) := by
  obtain ⟨_, path⟩ := h.closed
  obtain ⟨_, l, r⟩ := path.split
  exact ⟨fun h' => h.nonempty ((perm_append_comm.trans (Perm.of_eq h')).eq_nil),
    _, r.append l⟩

theorem cycle_return (h : Cycle p a) (meet : ∃ x ∈ a, P x)
    (first : ∀ z ∈ a, P z → First p P z (q z)) : Cycle q (select P a) := by
  obtain ⟨x, hx, px⟩ := meet
  obtain ⟨l, r, rfl⟩ := append_of_mem hx
  have path := chain_return (cycle_rebase h) px px
    (q := q) (fun z hz => first _ (perm_append_comm.subset hz))
  rw [select_append] at path ⊢
  exact cycle_rotate ⟨by simp [select_yes px], x, path⟩

theorem Cycles.retained (h : Cycles p d A) (meet : ∀ a ∈ A, ∃ x ∈ a, P x)
    (first : ∀ z ∈ d, P z → First p P z (q z)) :
    Cycles q (select P d) (A.map (select P)) := by
  refine ⟨h.nodup.sublist filter_sublist, ?_, ?_⟩
  · have e := h.cover.filter (fun x => decide (P x))
    rw [filter_flatten] at e
    exact e
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact cycle_return (h.cycle _ ha) (meet a ha)
      (fun _ hz => first _ (h.sub ha hz))

theorem Cycles.rename {f : D → E} {g : E → E} (h : Cycles p d A)
    (nd : (d.map f).Nodup) (comm : ∀ z ∈ d, f (p z) = g (f z)) :
    Cycles g (d.map f) (A.map (List.map f)) := by
  refine ⟨nd, ?_, ?_⟩
  · have e := h.cover.map f
    rw [map_flatten] at e
    exact e
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact cycle_map (h.cycle _ ha) (fun _ hz => comm _ (h.sub ha hz))

theorem map_perm {f : D → E} {g : E → D} {e : List E}
    (nd : d.Nodup) (ne : e.Nodup)
    (forward : ∀ x ∈ d, f x ∈ e ∧ g (f x) = x)
    (back : ∀ y ∈ e, g y ∈ d ∧ f (g y) = y) :
    d.map f ~ e := by
  have ni : (d.map f).Nodup := nodup_map nd (fun x hx y hy eq =>
    (forward x hx).2.symm.trans ((congrArg g eq).trans (forward y hy).2))
  apply (perm_ext_iff_of_nodup ni ne).mpr
  intro t
  constructor
  · intro ht
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ht
    exact (forward x hx).1
  · exact fun ht => mem_map.mpr ⟨_, back _ ht⟩

theorem select_select {Q : D → Prop} :
    select P (select Q d) = select (fun x => Q x ∧ P x) d := by
  simp [select,filter_filter,Bool.and_comm]

theorem select_congr {Q : D → Prop} (e : ∀ x ∈ d, P x ↔ Q x) : select P d = select Q d := by
  apply filter_congr
  intro x hx
  simp [e x hx]

end Negami.Darts
