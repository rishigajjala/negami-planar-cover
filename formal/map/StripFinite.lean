import StripTraverse

/-!
A forward or backward front that cannot finish would generate an
infinite progression of such fronts. The step is injective, whereas
the initial shoulder cannot be the image of an earlier step.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

private theorem finite_guard {A : Type} {u : List A} (nd : u.Nodup)
    (cover : ∀ a, a ∈ u) {f g : A → A} (inv : ∀ a, g (f a) = a)
    {P Q : A → Prop} (closed : ∀ a, P a → P (f a) ∧ Q (f a)) {a : A} (ha : P a) : Q a := by
  classical
  apply Classical.byContradiction
  intro h
  let w := u.filter (fun b => decide (P b))
  have wmem (b : A) : b ∈ w ↔ P b :=
    by simp [w,cover]
  have mw : (w.map f).Nodup :=
    nd_map (j := g) (nd.sublist (filter_sublist ..)) (fun b _ => inv b)
  have sub : a :: w.map f ⊆ w := by
    intro b hb
    rcases mem_cons.mp hb with rfl | hb
    · exact (wmem _).mpr ha
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
    exact (wmem _).mpr (closed x ((wmem x).mp hx)).1
  have no : a ∉ w.map f := by
    intro mem
    obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
    exact h (closed x ((wmem x).mp hx)).2
  have size := (nodup_cons.mpr ⟨no,mw⟩).length_le_of_subset sub
  simp at size
  omega

variable {D : Type} (H : Peripheral D)

private def stepFront : Bool × D → Bool × D
  | (false,x) => (true,H.nextF x)
  | (true,x) => (false,H.nextB x)

private def prevFront : Bool × D → Bool × D
  | (true,x) => (false,H.m (H.r (H.r x)))
  | (false,x) => (true,H.s (H.m (H.s x)))

private theorem recover (z : Bool × D) : H.prevFront (H.stepFront z) = z := by
  rcases z with ⟨_|_,x⟩ <;> simp [stepFront,prevFront,nextF,nextB]

private def failed : Bool × D → Prop
  | (false,x) => H.Forward x ∧ ¬ H.SolvedF x
  | (true,x) => H.Backward x ∧ ¬ H.SolvedB x

private def inside (z : Bool × D) : Prop := H.dark (H.r (H.r z.2)) = true

private theorem failure_closed (z : Bool × D) (bad : H.failed z) :
    H.failed (H.stepFront z) ∧ H.inside (H.stepFront z) := by
  rcases z with ⟨_|_,x⟩
  · obtain ⟨h,b⟩ := bad
    cases d : H.dark (H.nextF x) with
    | false => exact (b (h.done d)).elim
    | true => exact ⟨⟨h.step d,fun s => b (h.more d s)⟩,h.interior⟩
  · obtain ⟨h,b⟩ := bad
    cases d : H.dark (H.nextB x) with
    | false => exact (b (h.done d)).elim
    | true => exact ⟨⟨h.step d,fun s => b (h.more d s)⟩,h.interior⟩

private theorem failure_inside {z : Bool × D} (bad : H.failed z) : H.inside z := by
  let states := H.M.ports.map (false,·) ++ H.M.ports.map (true,·)
  have nd : states.Nodup := by
    refine nodup_append.mpr ⟨nd_map (j := Prod.snd) H.M.once (by intros;rfl),
      nd_map (j := Prod.snd) H.M.once (by intros;rfl),?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := mem_map.mp hb
    simp
  have all : ∀ z, z ∈ states := by
    rintro ⟨_|_,x⟩
    · exact mem_append_left _ (mem_map_of_mem (H.M.covers x))
    · exact mem_append_right _ (mem_map_of_mem (H.M.covers x))
  exact finite_guard nd all H.recover H.failure_closed bad

variable {H} {x : D}

theorem Forward.solve (h : H.Forward x) (w : H.dark (H.r (H.r x)) = false) :
    H.SolvedF x := by
  apply Classical.byContradiction
  intro b
  have d : H.dark (H.r (H.r x)) = true := H.failure_inside (z := (false,x)) ⟨h,b⟩
  rw [w] at d
  contradiction

theorem Backward.solve (h : H.Backward x) (w : H.dark (H.r (H.r x)) = false) :
    H.SolvedB x := by
  apply Classical.byContradiction
  intro b
  have d : H.dark (H.r (H.r x)) = true := H.failure_inside (z := (true,x)) ⟨h,b⟩
  rw [w] at d
  contradiction

end Negami.Peripheral
