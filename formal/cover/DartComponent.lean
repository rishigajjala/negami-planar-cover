import DartCrossing

/-!
The defect budget is additive when cutting the peripheral map into
components. A positive remainder selects a spherical component with
at most one defective face.
-/

namespace Negami.Darts

open List Weights Classical

variable {D : Type} {p q r : D → D} {d a : List D} {A B C : List (List D)}
    {P : D → Prop}

theorem Stable.comp (hp : Stable p d P) (hq : Stable q d P) (cl : Closed q d) :
    Stable (p ∘ q) d P := fun x hx => (hq x hx).trans (hp _ (cl hx))

theorem Stable.neg (h : Stable p d P) : Stable p d (fun x => ¬ P x) :=
  fun x hx => not_congr (h x hx)

noncomputable def select (P : D → Prop) (d : List D) : List D :=
  d.filter (fun x => decide (P x))

@[simp] theorem mem_select {x : D} : x ∈ select P d ↔ x ∈ d ∧ P x := by
  simp [select]

theorem select_yes {x : D} (h : P x) : select P (x :: d) = x :: select P d := by
  simp [select, h]

theorem select_no {x : D} (h : ¬ P x) : select P (x :: d) = select P d := by
  simp [select, h]

theorem select_append (P : D → Prop) (l r : List D) :
    select P (l ++ r) = select P l ++ select P r := by simp [select]

theorem select_perm (P : D → Prop) (d : List D) :
    d ~ select P d ++ select (fun x => ¬ P x) d := by
  simpa [select] using (filter_append_perm (fun x => decide (P x)) d).symm

theorem Cycles.uniform (h : Cycles p d A) (s : Stable p d P)
    (ha : a ∈ A) (x : D) (hx : x ∈ a) :
    (∀ y ∈ a, P y) ↔ P x := by
  refine ⟨fun k => k x hx, fun k y hy => ?_⟩
  exact (s.reach h.on.closed (h.sub ha hx) (cycle_reach (h.cycle _ ha) hx hy)).mp k

theorem Cycles.selected (h : Cycles p d A) (s : Stable p d P) :
    Cycles p (select P d) (select (fun a => ∀ x ∈ a, P x) A) := by
  have aux (T : List (List D)) (sub : T ⊆ A) :
      (select (fun a => ∀ x ∈ a, P x) T).flatten = select P T.flatten := by
    induction T with
    | nil => rfl
    | cons a T ih =>
      have ht : T ⊆ A := fun _ ht => sub (mem_cons_of_mem _ ht)
      have ha : a ∈ A := sub mem_cons_self
      by_cases k : ∀ x ∈ a, P x
      · have eq : select P a = a :=
          filter_eq_self.mpr (fun x hx => decide_eq_true (k x hx))
        specialize ih ht
        rw [select_yes (P := fun a => ∀ x ∈ a, P x) k, flatten_cons, flatten_cons,
          select_append, ih, eq]
      · have eq : select P a = [] :=
          filter_eq_nil_iff.mpr (fun x hx => (fun e =>
            k ((h.uniform s ha x hx).mpr (of_decide_eq_true e))))
        specialize ih ht
        rw [select_no (P := fun a => ∀ x ∈ a, P x) k, flatten_cons,
          select_append, ih, eq, nil_append]
  refine ⟨h.nodup.sublist (filter_sublist), ?_, ?_⟩
  · rw [aux A (by exact fun _ hx => hx)]
    exact h.cover.filter _
  · exact fun _ ha => h.cycle _ (mem_select.mp ha).1

theorem Cycles.halves (h : Cycles p d A) (s : Stable p d P) :
    ∃ A₁ A₂, A ~ A₁ ++ A₂ ∧ Cycles p (select P d) A₁ ∧
      Cycles p (select (fun x => ¬ P x) d) A₂ := by
  refine ⟨_, _, ?_, h.selected s, h.selected s.neg⟩
  have eq : select (fun a => ¬ ∀ x ∈ a, P x) A = select (fun a => ∀ x ∈ a, ¬ P x) A := by
    apply filter_congr
    intro a ha
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h.cycle _ ha).nonempty
    simp only [h.uniform s ha x hx, h.uniform s.neg ha x hx]
  rw [← eq]
  exact select_perm _ _

/-- An actual submap. Incidence cycles of the submap are literal
members of the original cycle lists, in their original orders. -/
structure Island (p q r : D → D) (d : List D) (A B C : List (List D)) where
  carrier : List D
  first : List (List D)
  second : List (List D)
  faces : List (List D)
  sub : carrier ⊆ d
  first_sub : first ⊆ A
  second_sub : second ⊆ B
  faces_sub : faces ⊆ C
  left : Cycles p carrier first
  right : Cycles q carrier second
  both : Cycles (p ∘ q) carrier faces
  connected : Connected p q carrier
  sphere : first.length + second.length + faces.length = carrier.length + 2
  few : defects r faces ≤ 1

theorem Island.enlarge {d' : List D} {A' B' C' : List (List D)}
    (h : Island p q r d' A' B' C') (hd : d' ⊆ d)
    (ha : A' ⊆ A) (hb : B' ⊆ B) (hc : C' ⊆ C) :
    Nonempty (Island p q r d A B C) :=
  ⟨⟨h.carrier,h.first,h.second,h.faces, fun _ hx => hd (h.sub hx),
    fun _ hx => ha (h.first_sub hx), fun _ hx => hb (h.second_sub hx),
    fun _ hx => hc (h.faces_sub hx),h.left,h.right,h.both,h.connected,h.sphere,h.few⟩⟩

theorem component (hp : Cycles p d A) (hq : Cycles q d B)
    (ht : Cycles (p ∘ q) d C) (h : d.length + defects r C < A.length + B.length + C.length) :
    Nonempty (Island p q r d A B C) := by
  suffices aux : ∀ (n : Nat) {d : List D} {A B C : List (List D)},
      d.length ≤ n → Cycles p d A → Cycles q d B → Cycles (p ∘ q) d C →
      d.length + defects r C < A.length + B.length + C.length →
      Nonempty (Island p q r d A B C) by
    exact aux d.length (Nat.le_refl _) hp hq ht h
  intro n
  induction n with
  | zero =>
    intro d A B C n hp hq ht h
    have := hp.length_le
    have := hq.length_le
    have := ht.length_le
    omega
  | succ n ih =>
    intro d A B C hn hp hq ht h
    have ne : d ≠ [] := by
      intro hd
      have := hp.length_le
      have := hq.length_le
      have := ht.length_le
      have : d.length = 0 := by simp [hd]
      omega
    by_cases conn : Connected p q d
    · have eq := euler_sphere hp hq ht conn (by omega)
      exact ⟨⟨d,A,B,C,Subset.refl _,Subset.refl _,Subset.refl _,Subset.refl _,
        hp,hq,ht,conn,eq,by omega⟩⟩
    have bad : ¬∀ P : D → Prop, Stable p d P → Stable q d P →
        ∀ x ∈ d, ∀ y ∈ d, P x → P y := fun t => conn ⟨ne,t⟩
    simp only [not_forall, exists_prop] at bad
    obtain ⟨P, hs, ks, x, hx, y, hy, px, ny⟩ := bad
    obtain ⟨A₁,A₂,ea,hA₁,hA₂⟩ := hp.halves hs
    obtain ⟨B₁,B₂,eb,hB₁,hB₂⟩ := hq.halves ks
    obtain ⟨C₁,C₂,ec,hC₁,hC₂⟩ := ht.halves (hs.comp ks hq.on.closed)
    have ed := select_perm P d
    have ld := ed.length_eq
    rw [length_append] at ld
    have lx := length_pos_of_mem (mem_select.mpr ⟨hx,px⟩)
    have ly := length_pos_of_mem ((mem_select (P := fun z => ¬P z)).mpr ⟨hy,ny⟩)
    rw [ea.length_eq, eb.length_eq, ec.length_eq, defects_perm r ec, defects_append,
      length_append, length_append, length_append] at h
    by_cases go : (select P d).length + defects r C₁ < A₁.length + B₁.length + C₁.length
    · obtain ⟨t⟩ := ih (by omega) hA₁ hB₁ hC₁ go
      exact t.enlarge (fun _ h => ed.symm.subset (mem_append_left _ h))
        (fun _ h => ea.symm.subset (mem_append_left _ h))
        (fun _ h => eb.symm.subset (mem_append_left _ h))
        (fun _ h => ec.symm.subset (mem_append_left _ h))
    · obtain ⟨t⟩ := ih (by omega) hA₂ hB₂ hC₂ (by omega)
      exact t.enlarge (fun _ h => ed.symm.subset (mem_append_right _ h))
        (fun _ h => ea.symm.subset (mem_append_right _ h))
        (fun _ h => eb.symm.subset (mem_append_right _ h))
        (fun _ h => ec.symm.subset (mem_append_right _ h))

theorem select_island {R F : List (List D)} (hp : Cycles p d A)
    (hq : Cycles q d B) (ht : Cycles (p ∘ q) d C) (hr : Cycles r d R)
    (hf : Cycles ((p ∘ q) ∘ r) d F)
    (positive : 2*d.length < A.length + B.length + R.length + F.length) :
    Nonempty (Island p q r d A B C) := by
  have budget := defects_bound ht hr hf
  exact component hp hq ht (by omega)

end Negami.Darts
