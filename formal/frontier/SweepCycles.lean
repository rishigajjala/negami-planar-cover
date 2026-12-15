import DartReturn

/-!
Local modifications of prescribed cyclic orders. The involution `f`
pairs darts. A rotation `p` gives face permutation `f ∘ p`.
Exchanging two rotation targets exchanges their mates as face targets.
-/

namespace Negami.Darts

open List Weights Classical

variable {D : Type} {p f : D → D} {d a b u v : List D}
    {A F : List (List D)} {x y : D}

theorem cycle_start (h : Cycle p (x :: a)) : Chain p x (x :: a) x := by
  obtain ⟨_, path⟩ := h.closed
  cases path with
  | cons tail => exact .cons tail

theorem Cycles.rotate_first (h : Cycles p d ((a ++ b) :: A)) :
    Cycles p d ((b ++ a) :: A) := by
  refine ⟨h.nodup, (perm_append_comm.append_right A.flatten).trans h.cover, ?_⟩
  intro r hr
  rcases mem_cons.mp hr with rfl | hr
  · exact cycle_rotate (h.cycle _ mem_cons_self)
  · exact h.tail.cycle _ hr

theorem Cycles.join_at (h : Cycles p d ((x :: a) :: (y :: b) :: A)) :
    Cycles (swap x y ∘ p) d (((x :: a) ++ y :: b) :: A) := by
  have nd : ((x :: a) ++ y :: b).Nodup := by
    have nd := h.flat
    rw [flatten_cons, flatten_cons, ← append_assoc] at nd
    exact (nodup_append.mp nd).1
  obtain ⟨ha, hb⟩ := pair_avoid nd
  have left := chain_post (cycle_start (h.cycle _ mem_cons_self)) ha
  have right := chain_post (cycle_start (h.tail.cycle _ mem_cons_self)) hb
  rw [swap_l] at left
  rw [swap_r] at right
  refine h.replace_two ?_ .rfl ⟨by simp, x, left.append right⟩
  intro z hz
  have hz' := h.tail.tail.on.closed hz
  have hx : p z ≠ x := fun e => h.disjoint (x := x) mem_cons_self
    (mem_append_right _ (e ▸ hz'))
  have hy : p z ≠ y := fun e => h.tail.disjoint (x := y) mem_cons_self (e ▸ hz')
  exact (swap_fix hx hy).symm

theorem Cycles.cut_at (h : Cycles p d (((x :: a) ++ y :: b) :: A)) :
    Cycles (swap x y ∘ p) d ((x :: a) :: (y :: b) :: A) :=
  (h.cut .rfl (cycle_start (h.cycle _ mem_cons_self))).1

theorem face_targets (hf : ∀ z, f (f z) = z) (p : D → D) (x y : D) :
    f ∘ (swap x y ∘ p) = swap (f x) (f y) ∘ (f ∘ p) := by
  funext z
  by_cases hx : p z = x
  · simp [hx]
  by_cases hy : p z = y
  · simp [hy]
  have inj {x y} (h : f x = f y) : x = y := by simpa [hf] using congrArg f h
  simp only [Function.comp_apply, swap_fix hx hy,
    swap_fix (fun e => hx (inj e)) (fun e => hy (inj e))]

theorem Cycles.face_lower (h : Cycles (f ∘ p) d F) (hf : ∀ z, f (f z) = z)
    (hx : x ∈ d) (hy : y ∈ d) (r : On p d) :
    ∃ F', Cycles (f ∘ (swap x y ∘ p)) d F' ∧ F.length ≤ F'.length + 1 := by
  rw [face_targets hf]
  have mem {z} (hz : z ∈ d) : f z ∈ d := by
    obtain ⟨t, ht, rfl⟩ := r.surj hz
    exact h.on.closed ht
  by_cases eq : x = y
  · subst y
    have e : swap (f x) (f x) ∘ (f ∘ p) = f ∘ p := by
      funext z
      simp only [Function.comp_apply, swap]
      split <;> simp_all only
    exact ⟨_, e.symm ▸ h, by omega⟩
  by_cases reach : Reach (f ∘ p) (f x) (f y)
  · have ne : f x ≠ f y := fun e => eq (by simpa [hf] using congrArg f e)
    obtain ⟨_, w, l⟩ := (h.cut_count (mem hx) reach ne).1
    exact ⟨_, w, by omega⟩
  · obtain ⟨_, w, l⟩ := (h.join_count (mem hx) (mem hy) reach).1
    exact ⟨_, w, by omega⟩


/-- Add an isolated two-dart cycle, with the new darts as fixed face points. -/
theorem Cycles.paired (h : Cycles p d A) (k : Cycles (f ∘ p) d F)
    (nd : (x :: y :: d).Nodup) (hx : f x = y) (hy : f y = x) :
    ∃ p', Cycles p' (x :: y :: d) ([x,y] :: A) ∧
      Cycles (f ∘ p') (x :: y :: d) ([x] :: [y] :: F) := by
  let p' (z : D) := if z ∈ d then p z else f z
  have nx : x ∉ d := fun e => (nodup_cons.mp nd).1 (mem_cons_of_mem y e)
  have xp : p' x = y := by simp [p',nx,hx]
  have yp : p' y = x := by simp [p',(nodup_cons.mp (nodup_cons.mp nd).2).1,hy]
  have old : ∀ z ∈ d, p z = p' z := fun z hz => by simp [p',hz]
  have old' : ∀ z ∈ d, (f ∘ p) z = (f ∘ p') z :=
    fun z hz => congrArg f (old z hz)
  refine ⟨p', ⟨nd, (h.cover.cons _).cons _, ?_⟩, ⟨nd, (k.cover.cons _).cons _, ?_⟩⟩
  · intro b hb
    rcases mem_cons.mp hb with rfl | hb
    · exact ⟨by simp, x, chain_cons_iff.mpr (by simp [xp,yp])⟩
    · exact (h.congr old).cycle _ hb
  · intro b hb
    rcases mem_cons.mp hb with rfl | hb
    · exact ⟨by simp, x, chain_cons_iff.mpr (by simp [xp,hy])⟩
    rcases mem_cons.mp hb with rfl | hb
    · exact ⟨by simp, y, chain_cons_iff.mpr (by simp [yp,hx])⟩
    · exact (k.congr old').cycle _ hb

end Negami.Darts
