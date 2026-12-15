import Rays
import PhysicalFrames

/-!
Shade every triangle. Also shade the quadrangular faces for which
every incoming edge has a triangle on the other side. Edges along
a shaded boundary lead to the exposed rays of a patch.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} (H : Peripheral D)

noncomputable def face (x : D) := (H.faces x).choose

theorem face_mem (x : D) : H.face x ∈ H.M.faces := (H.faces x).choose_spec.1
theorem mem_face (x : D) : x ∈ H.face x := (H.faces x).choose_spec.2

theorem face_of {u : List D} {x : D} (hu : u ∈ H.M.faces) (hx : x ∈ u) :
    H.face x = u := unique_block H.fnd (H.face_mem _) hu (H.mem_face _) hx

@[simp] theorem face_f (x : D) : H.face (H.f x) = H.face x :=
  H.face_of (H.face_mem _) (closed_in (H.faceCycle (H.face_mem _)) (H.mem_face _))

noncomputable def tri (x : D) := (H.face x).length == 3
noncomputable def wheel (u : List D) : Bool :=
  u.length == 4 && u.all (fun x => H.tri (H.s x))

noncomputable def quad (x : D) := H.wheel (H.face x)
noncomputable def dark (x : D) := H.tri x || H.quad x
noncomputable def white (u : List D) := !(u.length == 3 || H.wheel u)
noncomputable def interior := H.M.bounded.filter H.white

@[simp] theorem tri_f (x : D) : H.tri (H.f x) = H.tri x := by simp [tri]
@[simp] theorem quad_f (x : D) : H.quad (H.f x) = H.quad x := by simp [quad]
@[simp] theorem dark_f (x : D) : H.dark (H.f x) = H.dark x := by simp [dark]

theorem dark_of {u : List D} {x : D} (hu : u ∈ H.M.faces) (hx : x ∈ u) :
    H.dark x = !H.white u := by simp [dark,white,tri,quad,H.face_of hu hx]

theorem not_dark {x : D} (m : H.mark x = true) : H.dark x = false := by
  have size := H.mark_size (H.face_mem _) (H.mem_face _) m
  have three : (H.face x).length ≠ 3 := by omega
  have four : (H.face x).length ≠ 4 := by omega
  simp [dark,quad,tri,wheel,three,four]

theorem no_spoke {x : D} (d : H.dark x = true) : H.mark x = false := by
  cases hm : H.mark x with
  | false => rfl
  | true => rw [H.not_dark hm] at d; contradiction

theorem outer_white : H.white H.M.outer = true := by
  have size := H.outer_size
  have three : H.M.outer.length ≠ 3 := by omega
  have four : H.M.outer.length ≠ 4 := by omega
  simp [white,wheel,three,four]

theorem interior_long {u : List D} (m : u ∈ H.interior) : 4 ≤ u.length := by
  obtain ⟨hu,w⟩ := mem_filter.mp m
  have size := H.size _ (mem_cons_of_mem _ hu)
  have g : u.length ≠ 3 := by intro e; simp [white,e] at w
  omega

theorem interior_plain {u : List D} (m : u ∈ H.interior) (size : u.length = 4) :
    ∃ x ∈ u, H.tri (H.s x) = false := by
  have w := (mem_filter.mp m).2
  simp [white,wheel,size] at w
  exact w

theorem tri_dark {x : D} (g : H.tri x = true) : H.dark x = true := by simp [dark,g]
theorem quad_dark {x : D} (g : H.quad x = true) : H.dark x = true := by simp [dark,g]

theorem quad_adj {x : D} (g : H.quad x = true) :
    H.tri (H.s x) = true ∧ H.tri (H.r x) = true := by
  have h : ∀ y ∈ H.face x, H.tri (H.s y) = true := all_eq_true.mp (Bool.and_eq_true _ _ |>.mp g).2
  have k := h _ (closed_in (H.faceCycle (H.face_mem _)) (H.mem_face _))
  rw [← H.tri_f (H.s (H.f x)),H.fs,H.mf] at k
  exact ⟨h _ (H.mem_face _),k⟩

theorem quad_mark {x : D} (g : H.quad x = true) : H.mark (H.r (H.r x)) = true := by
  have ⟨a,b⟩ := H.quad_adj g
  have h := H.marked_near x
  simp [H.no_spoke (H.tri_dark a),H.no_spoke (H.tri_dark b),H.no_spoke (H.quad_dark g)] at h
  exact h

theorem tri_of_left {x : D} (x1 : H.dark x = true) (x0 : H.dark (H.s x) = false) :
    H.tri x = true := by
  rcases Bool.or_eq_true _ _ |>.mp x1 with t|q
  · exact t
  have e := H.tri_dark (H.quad_adj q).1
  rw [x0] at e; contradiction

theorem tri_of_right {x : D} (x1 : H.dark x = true) (x0 : H.dark (H.r x) = false) :
    H.tri x = true := by
  rcases Bool.or_eq_true _ _ |>.mp x1 with t|q
  · exact t
  have e := H.tri_dark (H.quad_adj q).2
  rw [x0] at e; contradiction

theorem some_white (x : D) : H.dark x = false ∨ H.dark (H.r x) = false ∨
    H.dark (H.r (H.r x)) = false ∨ H.dark (H.s x) = false := by
  rcases H.marked_near x with hx|hx|hx|hx
  · exact .inl (H.not_dark hx)
  · exact .inr (.inl (H.not_dark hx))
  · exact .inr (.inr (.inl (H.not_dark hx)))
  · exact .inr (.inr (.inr (H.not_dark hx)))

theorem first_clear {x : D} (a : H.dark x = true) (b : H.dark (H.r x) = true)
    (c : H.dark (H.r (H.r x)) = true) : H.dark (H.s x) = false := by
  simpa [a,b,c] using H.some_white x

theorem tri_close {x : D} (t : H.tri x = true) :
    H.f (H.f (H.f x)) = x := by
  obtain ⟨w,p,ch⟩ := rotate_to (H.faceCycle (H.face_mem _)) (H.mem_face x)
  have ht : (H.face x).length = 3 := beq_iff_eq.mp t
  have len := p.perm.length_eq.symm.trans ht
  rcases w with _|⟨y,_|⟨z,_|⟨r,s⟩⟩⟩ <;> simp at len
  have h := ch.shift
  simp only [map_cons,map_nil,cons_append,nil_append,cons.injEq] at h
  obtain ⟨_,rfl,rfl,e,_⟩ := h
  exact e

theorem tri_turn {x : D} (t : H.tri x = true) :
    H.f (H.f x) = H.s (H.m x) := by
  apply H.f_eq
  rw [H.tri_close t,H.fsm]

theorem tri_mate {x : D} (t : H.tri x = true) :
    H.m (H.r (H.f x)) = H.s (H.m x) := H.tri_turn t

theorem tri_edge {x : D} (t : H.tri x = true) :
    H.r (H.f x) = H.m (H.s (H.m x)) := by rw [← H.tri_mate t,H.mm]

theorem tri_between {x : D} (t : H.tri x = true) :
    H.nbr (H.s (H.m x)) = H.nbr (H.r x) := by
  rw [← H.tri_turn t,H.nbr_f,H.lab_f]

theorem tri_labels {x : D} (t : H.tri x = true) :
    triple (H.label x) (H.nbr x) (H.nbr (H.r x)) := by
  have e := H.nbr_ne (H.s (H.m x))
  rw [H.lab_s,H.tri_between t] at e
  exact ⟨H.nbr_ne x,e,Ne.symm (H.nbr_r x)⟩

theorem tri_neighbors {x : D} (a : H.tri x = true) (b : H.tri (H.r x) = true) :
    opposite (H.nbr x) (H.nbr (H.r (H.r x))) := by
  have ⟨u,v,w⟩ := H.tri_labels a
  have ⟨i,j,k⟩ := H.tri_labels b
  rw [H.lab_r] at i k
  refine ⟨?_,(H.nbr_dist x).2.1⟩
  unfold axis at u v w i j k ⊢
  omega

theorem quad_close {x : D} (t : H.quad x = true) :
    H.f (H.f (H.f (H.f x))) = x := by
  obtain ⟨w,p,ch⟩ := rotate_to (H.faceCycle (H.face_mem _)) (H.mem_face x)
  have ht : (H.face x).length = 4 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp t).1
  have len := p.perm.length_eq.symm.trans ht
  rcases w with _|⟨y,_|⟨z,_|⟨w,_|⟨a,t'⟩⟩⟩⟩ <;> simp at len
  have h := ch.shift
  simp only [map_cons,map_nil,cons_append,nil_append,cons.injEq] at h
  obtain ⟨_,rfl,rfl,rfl,e,_⟩ := h
  exact e

end Negami.Peripheral
