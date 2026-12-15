import DartSwap

/-!
The Euler inequality for a connected pair of permutations. The proof
counts cycles only. A transposition joining two orbits of the first
permutation can be transferred from the second without changing the
product or the generated connectedness.
-/

namespace Negami.Darts

open List Weights Classical

variable {D : Type} {p q : D → D} {d a b c : List D}
    {A B C : List (List D)} {x y z : D} {P : D → Prop}

def Stable (p : D → D) (d : List D) (P : D → Prop) : Prop :=
  ∀ x ∈ d, P x ↔ P (p x)

theorem Stable.reach (h : Stable p d P) (hp : Closed p d) (hx : x ∈ d)
    (r : Reach p x y) : P x ↔ P y := by
  induction r with
  | refl => rfl
  | step r ih => exact ih.trans (h _ (r.mem hp hx))

theorem Cycles.stable (h : Cycles p d A) (ha : a ∈ A) :
    Stable p d (fun x => x ∈ a) := by
  intro x hx
  refine ⟨fun hx => cycle_closed (h.cycle _ ha) hx, ?_⟩
  intro he
  exact (h.move (.step .refl) hx).mem (cycle_closed (h.cycle _ ha)) he

theorem Cycles.stable_of_closed (h : Cycles p d A) (c : Closed p a) :
    Stable p d (fun x => x ∈ a) := by
  intro x hx
  exact ⟨fun hx => c hx, fun he => (h.move (.step .refl) hx).mem c he⟩

structure Connected (p q : D → D) (d : List D) : Prop where
  ne : d ≠ []
  same : ∀ P : D → Prop, Stable p d P → Stable q d P →
    ∀ x ∈ d, ∀ y ∈ d, P x → P y

theorem Connected.cross (h : Connected p q d) (hp : Cycles p d A)
    (hq : Cycles q d B) (hc : 1 < A.length) :
    ∃ x ∈ d, ¬Reach p x (q x) := by
  obtain ⟨a, ha, b, hb, hn⟩ := hp.ne_of_two hc
  obtain ⟨u, hu, hx⟩ := hp.locate ha
  apply Classical.byContradiction
  intro bad
  have eq (x : D) (hm : x ∈ d) : Reach p x (q x) :=
    Classical.byContradiction (fun no => bad ⟨x, hm, no⟩)
  have cl : Closed q u := fun _ hy =>
    (eq _ (hp.sub hu hy)).mem (cycle_closed (hp.cycle _ hu)) hy
  exact hn ((hp.class_iff hu hx).mpr
    (h.same _ (hp.stable hu) (hq.stable_of_closed cl) _ ha _ hb hx))

theorem Connected.transfer (h : Connected p q d) (hp : Cycles p d A)
    (hx : x ∈ d) (hy : y ∈ d) (r : Reach (p ∘ swap x y) x y) :
    Connected (p ∘ swap x y) (swap x y ∘ q) d := by
  refine ⟨h.ne, ?_⟩
  intro P h₁ h₂
  have s := swap_on hp.nodup hx hy
  have e := h₁.reach (hp.on.comp s).closed hx r
  have eq (u : D) : P (swap x y u) ↔ P u := by
    by_cases a : u = x
    · simpa [a] using e.symm
    by_cases b : u = y
    · simpa [b] using e
    · rw [swap_fix a b]
  apply h.same
  · intro u hu
    have t := h₁ (swap x y u) (s.closed hu)
    simpa using (eq u).symm.trans t
  · intro u hu
    exact (h₂ u hu).trans (eq _)

theorem Cycles.transfer (h : Cycles (p ∘ q) d C) (x y : D) :
    Cycles ((p ∘ swap x y) ∘ (swap x y ∘ q)) d C :=
  h.congr (by intro u _; simp)

/-- The loss upon composing with a permutation is nonnegative and even. -/
theorem loss_even (hp : Cycles p d A) (hq : Cycles q d B)
    (ht : Cycles (p ∘ q) d C) :
    ∃ k : Nat, d.length + A.length = B.length + C.length + 2*k := by
  suffices aux : ∀ (n : Nat) {p q : D → D} {A B : List (List D)},
      d.length < B.length + n → Cycles p d A → Cycles q d B →
      Cycles (p ∘ q) d C → ∃ k : Nat, d.length + A.length = B.length + C.length + 2*k by
    exact aux (d.length+1) (by omega) hp hq ht
  intro n
  induction n with
  | zero =>
    intro p q A B n _ hq _
    have := hq.length_le
    omega
  | succ n ih =>
    intro p q A B hn hp hq ht
    by_cases fix : ∀ x ∈ d, q x = x
    · have e₁ := (hq.congr (q := id) fix).length_eq (Cycles.of_id hq.nodup)
      have e₂ := (ht.congr (q := p) (by intro x hx; simp [fix x hx])).length_eq hp
      rw [length_map] at e₁
      exact ⟨0, by omega⟩
    simp only [not_forall, exists_prop] at fix
    obtain ⟨x, hx, e⟩ := fix
    obtain ⟨B', hB, nB⟩ := (hq.cut_count hx (.step .refl) (Ne.symm e)).1
    have next := ht.transfer x (q x)
    by_cases r : Reach p x (q x)
    · obtain ⟨A', hA, nA⟩ := (hp.cut_count hx r (Ne.symm e)).2
      obtain ⟨k, hk⟩ := ih (B := B') (by omega) hA hB next
      exact ⟨k, by omega⟩
    · obtain ⟨A', hA, nA, _⟩ := (hp.join_count hx (hq.on.closed hx) r).2
      obtain ⟨k, hk⟩ := ih (B := B') (by omega) hA hB next
      exact ⟨k+1, by omega⟩

theorem euler_bound (hp : Cycles p d A) (hq : Cycles q d B)
    (ht : Cycles (p ∘ q) d C) (conn : Connected p q d) :
    A.length + B.length + C.length ≤ d.length + 2 := by
  suffices aux : ∀ (n : Nat) {p q : D → D} {A B : List (List D)},
      A.length ≤ n → Cycles p d A → Cycles q d B →
      Cycles (p ∘ q) d C → Connected p q d →
      A.length + B.length + C.length ≤ d.length + 2 by
    exact aux A.length (Nat.le_refl _) hp hq ht conn
  intro n
  induction n with
  | zero =>
    intro p q A B hn hp hq ht _
    obtain ⟨k, hk⟩ := loss_even hp hq ht
    omega
  | succ n ih =>
    intro p q A B hn hp hq ht conn
    by_cases e : 1 < A.length
    · obtain ⟨x, hx, r⟩ := conn.cross hp hq e
      have hy := hq.on.closed hx
      have ne : x ≠ q x := by
        intro ex
        apply r
        exact (show x = q x from ex) ▸ (Reach.refl : Reach p x x)
      obtain ⟨A', hA, nA, same⟩ := (hp.join_count hx hy r).2
      obtain ⟨B', hB, nB⟩ := (hq.cut_count hx (.step .refl) ne).1
      have next := ih (A := A') (by omega) hA hB (ht.transfer x (q x))
          (conn.transfer hp hx hy same)
      omega
    · obtain ⟨k, hk⟩ := loss_even hp hq ht
      omega

theorem euler_sphere (hp : Cycles p d A) (hq : Cycles q d B)
    (ht : Cycles (p ∘ q) d C) (conn : Connected p q d)
    (positive : d.length < A.length + B.length + C.length) :
    A.length + B.length + C.length = d.length + 2 := by
  have up := euler_bound hp hq ht conn
  obtain ⟨k, even⟩ := loss_even hp hq ht
  omega

end Negami.Darts
