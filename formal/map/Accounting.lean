import Segments

/-!
Euler accounting before and after compression. Each of the original
sites supplies twelve units. A shaded face costs twelve units,
charged evenly to its three or four sectors.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

noncomputable def debit (x : D) : Int :=
  if H.dark x then (if H.quad x then 3 else 4) else 0

noncomputable def ordinary (x : D) : Bool := !(H.dark x)

theorem root_white (v : List D) (m : v ∈ H.M.nodes) :
    ∃ x, H.dark x = false ∧ turn v [x,H.r x,H.r (H.r x),H.s x] := by
  obtain ⟨x,mx⟩ := exists_mem_of_ne_nil (v.filter H.mark)
    (by intro e; have h := H.one _ m; simp [e] at h)
  obtain ⟨hx,h⟩ := mem_filter.mp mx
  exact ⟨x,H.not_dark h,(H.node_four m hx).1⟩

theorem own_mass (v : List D) (m : v ∈ H.M.nodes) :
    total H.unit (v.flatMap H.own) + total H.debit v = 12 := by
  obtain ⟨x,w,t⟩ := H.root_white v m
  rw [total_perm (t.perm.flatMap_right _),total_perm t.perm]
  have a : H.quad (H.r x) = false := by
    cases e : H.quad (H.r x) with
    | false => rfl
    | true =>
      have g := H.tri_dark (H.quad_adj e).1
      simp [w] at g
  have b : H.quad (H.s x) = false := by
    cases e : H.quad (H.s x) with
    | false => rfl
    | true =>
      have g := H.tri_dark (H.quad_adj e).2
      simp [w] at g
  have c : H.quad (H.r (H.r x)) = true →
      H.dark (H.r x) = true ∧ H.dark (H.r (H.r x)) = true ∧ H.dark (H.s x) = true := by
    intro h
    have ⟨l,r⟩ := H.quad_adj h
    exact ⟨by simpa using H.tri_dark l,H.quad_dark h,H.tri_dark r⟩
  cases q : H.quad (H.r (H.r x)) <;>
    cases h : H.dark (H.r x) <;> cases i : H.dark (H.r (H.r x)) <;>
    cases j : H.dark (H.s x) <;>
    simp [own,unit,debit,keep,begins,H.rrr,h,i,j,w,a,b,q,total] at c ⊢

theorem own_partition (v : List D) (m : v ∈ H.M.nodes) (c : D → Int) :
    total (fun p => total c (H.pre p) + total c (H.post p)) (v.flatMap H.own) =
    total c (v.filter H.ordinary) := by
  obtain ⟨x,w,t⟩ := H.root_white v m
  rw [total_perm (t.perm.flatMap_right _),total_perm (t.perm.filter _)]
  cases h : H.dark (H.r x) <;> cases i : H.dark (H.r (H.r x)) <;>
    cases j : H.dark (H.s x) <;>
    simp [own,pre,post,ordinary,keep,begins,H.rrr,h,i,j,w,total] <;> omega

theorem segment_partition :
    H.slots.flatMap H.segment ~ H.M.ports.filter H.ordinary := by
  apply perm_total
  intro c
  have step : total c (H.slots.flatMap H.segment) =
      total (fun p => total c (H.pre p) + total c (H.post p)) H.slots := by
    rw [flatMap_def,← total_flatten,total_map]
    have aux : (fun p => total c (H.segment p)) =
        (fun p => total c (H.pre p) + total c (H.post (H.rotate p))) :=
      funext fun _ => total_append ..
    rw [aux,total_add,total_add,← total_map (fun p => total c (H.post p)) H.rotate,
      total_perm H.slots_perm]
  rw [step]
  unfold slots Incidence.ports
  rw [total_perm (H.M.atNodes.symm.flatMap_right _),total_perm (H.M.atNodes.symm.filter _)]
  suffices aux : ∀ vs : List (List D), vs ⊆ H.M.nodes →
      total (fun p => total c (H.pre p) + total c (H.post p)) (vs.flatten.flatMap H.own) =
      total c (vs.flatten.filter H.ordinary) from aux _ (fun _ h => h)
  intro vs hs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [flatten_cons,flatMap_append,filter_append,total_append,total_append,
      H.own_partition v (hs mem_cons_self),ih (fun _ h => hs (mem_cons_of_mem _ h))]

theorem all_mass :
    total H.unit H.slots + total H.debit H.M.ports = 12 * (H.M.nodes.length : Int) := by
  have p := H.M.atNodes.symm
  unfold slots Incidence.ports
  rw [total_perm (p.flatMap_right _),total_perm p]
  suffices aux : ∀ vs : List (List D), vs ⊆ H.M.nodes →
      total H.unit (vs.flatten.flatMap H.own) + total H.debit vs.flatten =
        12 * (vs.length : Int) from aux _ (fun _ h => h)
  intro vs hs
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have a := ih (fun _ h => hs (mem_cons_of_mem _ h))
    have b := H.own_mass _ (hs mem_cons_self)
    rw [flatten_cons,flatMap_append,total_append,total_append,length_cons]
    omega

theorem face_debit {u : List D} (hu : u ∈ H.M.faces) :
    total H.debit u = if H.white u then 0 else 12 := by
  have d : total H.debit u = total (fun _ : D =>
      if H.white u then (0 : Int) else (if H.wheel u then 3 else 4)) u := by
    have aux {f g : D → Int} {xs : List D} (h : ∀ x ∈ xs, f x = g x) :
        total f xs = total g xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [total,total,h _ mem_cons_self,ih (fun _ m => h _ (mem_cons_of_mem _ m))]
    apply aux
    intro x hx
    cases w : H.white u <;> simp [debit,H.dark_of hu hx,w,quad,H.face_of hu hx]
  rw [d,total_const]
  cases w : H.white u with
  | true => simp
  | false =>
    cases k : H.wheel u with
    | true =>
      have sz : u.length = 4 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp k).1
      rw [sz]; decide
    | false =>
      have sz : u.length = 3 := by simpa [white,k] using w
      rw [sz]; decide

theorem all_debit :
    total H.debit H.M.ports =
      12 * ((H.M.bounded.length : Int) - (H.interior.length : Int)) := by
  unfold Incidence.ports
  rw [total_perm H.M.atFaces.symm,flatten_cons,total_append,
    H.face_debit mem_cons_self,H.outer_white]
  simp only [↓reduceIte,Int.zero_add,interior]
  suffices aux : ∀ us : List (List D), us ⊆ H.M.bounded →
      total H.debit us.flatten =
        12 * ((us.length : Int) - ((us.filter H.white).length : Int)) from aux _ (fun _ h => h)
  intro us hs
  induction us with
  | nil => simp [total]
  | cons u us ih =>
    have a := ih (fun _ h => hs (mem_cons_of_mem _ h))
    rw [flatten_cons,total_append,H.face_debit (mem_cons_of_mem _ (hs mem_cons_self))]
    cases w : H.white u <;> simp [w,a] <;> omega

theorem original_length : H.M.links.length = 2 * H.M.nodes.length := by
  have count : H.M.nodes.flatten.length = 4 * H.M.nodes.length := by
    suffices aux : ∀ vs : List (List D), vs ⊆ H.M.nodes →
        vs.flatten.length = 4 * vs.length from aux _ (fun _ h => h)
    intro vs sub
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [flatten_cons,length_append,H.degree _ (sub mem_cons_self),length_cons,
        ih (fun _ h => sub (mem_cons_of_mem _ h))]
      omega
  have old : H.M.nodes.flatten.length = H.M.ports.length := H.M.atNodes.length_eq
  rw [H.M.count_ports] at old
  omega

theorem slot_total : total H.unit H.slots = 12 * ((H.interior.length : Int) - 1) := by
  have a := H.all_mass
  rw [H.all_debit] at a
  have e := H.euler
  rw [Incidence.Euler,Incidence.faces,length_cons,H.original_length] at e
  omega

end Negami.Peripheral
