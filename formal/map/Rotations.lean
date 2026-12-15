import Slots

/-!
The raw rotation is a permutation. Crossing any visible occurrence
reverses the same link on the second crossing and meets the
physical compatibility conditions.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

/-- A bare ray has no shaded sector on either side. -/
def spare (x : D) : Prop := H.dark x = false ∧ H.dark (H.s x) = false

theorem spare_mate {x : D} (h : H.spare x) : H.spare (H.m x) :=
  ⟨by simpa using (H.dark_f (H.s x)).trans h.2,
    by simpa using (H.dark_f (H.s (H.m x))).symm.trans (by simpa using h.1)⟩

theorem ptr_rot (a : Slot D) (m : a ∈ H.slots) :
    H.rotate a ∈ H.slots ∧ H.reverse (H.rotate a) = a := by
  cases a with
  | p x =>
    have ⟨h,e⟩ := H.exposed_data ((H.patch_mem x).mp m)
    exact ⟨(H.patch_mem _).mpr h,by simp [rotate,reverse,e]⟩
  | v d =>
    obtain ⟨a,alt,op⟩ := H.keep_data ((H.kept_mem _).mp m)
    cases b : H.dark (H.r (H.r d)) <;> cases c : H.dark (H.r d) <;> cases e : H.dark (H.s d) <;>
      simp [rotate,reverse,keep,H.rrr,a,b,c,e] at alt op ⊢

theorem ptr_back (a : Slot D) (m : a ∈ H.slots) :
    H.reverse a ∈ H.slots ∧ H.rotate (H.reverse a) = a := by
  cases a with
  | p x =>
    have ⟨g,h,k⟩ := H.end_data ((H.patch_mem x).mp m)
    have b : H.begins (H.m (H.finish x)) = true := by
      have p : H.dark (H.m (H.finish x)) = true := by
        simpa using (H.dark_f (H.s (H.finish x))).trans h
      have q : H.dark (H.s (H.m (H.finish x))) = false := by
        simpa using (H.dark_f (H.s (H.m (H.finish x)))).symm.trans (by simpa using g)
      simp [begins,p,q]
    exact ⟨(H.patch_mem _).mpr b,by simp [rotate,reverse,exposed,k]⟩
  | v d =>
    obtain ⟨a,alt,op⟩ := H.keep_data ((H.kept_mem _).mp m)
    cases b : H.dark (H.r (H.r d)) <;> cases c : H.dark (H.r d) <;> cases e : H.dark (H.s d) <;>
      simp [rotate,reverse,keep,H.rrr,a,b,c,e] at alt op ⊢

theorem slots_perm : H.slots.map H.rotate ~ H.slots := by
  apply perm_nodup (nd_map (j := H.reverse) H.slots_nd (fun a m => (H.ptr_rot a m).2))
    H.slots_nd
  intro a
  rw [mem_map]
  exact ⟨fun ⟨x,h,e⟩ => e ▸ (H.ptr_rot x h).1,
    fun m => ⟨H.reverse a,H.ptr_back a m⟩⟩

theorem exposed_of {x y : D} (h : H.begins y = true) (e : H.finish y = H.m x) :
    H.exposed x = y := by rw [exposed,← e,(H.end_data h).2.2]

theorem bare_enter {x : D} (g : H.spare x) :
    H.enter x ∈ H.slots ∧ H.cross (H.enter x) = H.enter (H.m x) ∧
    H.start (H.enter x) = x ∧ bare (H.base (H.enter x)) ∧
    (H.base (H.enter x)).site = H.label x ∧ wants (H.base (H.enter x)) (H.nbr x) := by
  obtain ⟨a,b⟩ := g
  cases c : H.dark (H.r x) <;> cases d : H.dark (H.r (H.r x)) <;>
    simp [enter,cross,start,keep,begins,bare,base,H.rrr,a,b,c,d,
      single,shoulder,wants,H.nbr_ne x]
  have ⟨p,q,r,_⟩ := H.nbr_dist x
  exact ⟨p,q,r⟩

theorem bare_compat {x : D} (g : H.spare x) :
    Compatible (H.base (H.enter x)) (H.base (H.enter (H.m x))) := by
  obtain ⟨_,_,_,_,a,b⟩ := H.bare_enter g
  obtain ⟨_,_,_,_,c,d⟩ := H.bare_enter (H.spare_mate g)
  refine .inl ⟨by rw [c]; exact b,?_⟩
  rw [a]
  simpa using d

/-- Each bare crossing is accounted for at both incidences, even
when the contracted link is a loop. -/
theorem crossing_bare {p : Slot D} {x : D} (g : H.spare x) (e : p = H.enter x) :
    H.cross p ∈ H.slots ∧ H.cross (H.cross p) = p ∧ H.cross p ≠ p ∧
    Compatible (H.base p) (H.base (H.cross p)) := by
  subst p
  obtain ⟨_,a,_,_,b,_⟩ := H.bare_enter g
  obtain ⟨m,c,_,_,d,_⟩ := H.bare_enter (H.spare_mate g)
  rw [a,c,H.mm]
  refine ⟨m,rfl,?_,H.bare_compat g⟩
  intro eq
  rw [eq,b] at d
  exact H.nbr_ne x (congrArg axis d)

theorem crossing (p : Slot D) (hp : p ∈ H.slots) :
    H.cross p ∈ H.slots ∧ H.cross (H.cross p) = p ∧
    (H.showSlot p = false ↔ H.cross p = p) ∧
    (H.showSlot p = true → Compatible (H.base p) (H.base (H.cross p))) := by
  have aux {q : Slot D} {x : D} (g : H.spare x) (e : q = H.enter x)
      (v : H.showSlot q = true) :
      H.cross q ∈ H.slots ∧ H.cross (H.cross q) = q ∧
      (H.showSlot q = false ↔ H.cross q = q) ∧
      (H.showSlot q = true → Compatible (H.base q) (H.base (H.cross q))) := by
    obtain ⟨a,b,c,d⟩ := H.crossing_bare g e
    exact ⟨a,b,by simp [v,c],fun _ => d⟩
  cases p with
  | v d =>
    obtain ⟨a,alt,op⟩ := H.keep_data ((H.kept_mem _).mp hp)
    cases e : H.dark (H.s d) with
    | false =>
      exact aux (x := d) ⟨a,e⟩ (by
        rcases op with h|h
        · simp [enter,h]
        · simp [enter,h.1]) rfl
    | true =>
      have f : H.dark (H.r d) = false := alt.resolve_right (by simp [e])
      have b : H.dark (H.r (H.r d)) = false := op.resolve_right (by simp [e])
      simp [cross,showSlot,base,begins,e,a,b,f,style,Compatible,pair,tip]
  | p x =>
    obtain ⟨a,b⟩ := H.began ((H.patch_mem _).mp hp)
    cases c : H.dark (H.r x) with
    | true =>
      cases d : H.dark (H.r (H.r x)) with
      | true => simp [cross,showSlot,c,d,hp]
      | false =>
        exact aux (x := H.s x) ⟨b,by rwa [H.ss]⟩ (by simp [enter,a,c])
          (by simp [showSlot,d])
    | false =>
      cases d : H.dark (H.r (H.r x)) with
      | false =>
        simp [cross,showSlot,base,style,tip,keep,pair,c,d,a,b,H.rrr,Compatible]
      | true =>
        have g : H.r (H.r x) ≠ x := by
          intro e
          exact (H.nbr_dist x).2.1 (congrArg H.nbr e.symm)
        have mm : H.mark (H.r x) ≠ H.mark (H.s x) := by
          have t := H.single_mark x
          cases u : H.mark (H.r x) <;> cases v : H.mark (H.s x) <;>
            simp [H.no_spoke a,H.no_spoke d,u,v] at t ⊢
        have rays := H.four x
        simp only [Four,mem_cons,not_mem_nil,or_false] at rays
        cases u : H.mark (H.r x) <;> cases v : H.mark (H.s x) <;>
          simp [cross,showSlot,base,style,begins,tip,Compatible,c,d,a,b,H.rrr,u,v,g,
            or_assoc] at mm ⊢ <;> exact .inr rays

end Negami.Peripheral
