import DartReverse

/-!
A central circuit is again a repeated triangle, now with a marked
sector at a reverse side. This contradicts extremality, and supplies
the four-label window for every long unmarked peripheral face.
-/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {R : Layout D} {G H : Drawing R}
    {a b : List D} {x z : D}

namespace Switch

variable (S : Switch G a)

def central (z : D) : Prop :=
  ∃ x ∈ S.cuts, z = G.mate x ∨ z = G.tip x ∨ z = G.last x

theorem central_dark (best : G.Best) (h : S.central z) : R.mark z = false := by
  obtain ⟨x,hx,e⟩ := h
  have t := S.ring.back_tri best (S.sub hx)
  rcases e with rfl | rfl | rfl
  · exact t.base
  · exact t.mid
  · exact t.last

theorem central_step (best : G.Best) (h : S.central z) : S.central (S.step z) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨p,q,r⟩ := S.reverse_path best hx
  rcases e with rfl | rfl | rfl
  · exact ⟨_,hx,.inr (.inl p)⟩
  · exact ⟨_,hx,.inr (.inr q)⟩
  · exact ⟨_,S.forward hx,.inl r⟩

theorem central_period (best : G.Best) (h : S.central z) :
    R.label (S.step (S.step (S.step z))) = R.label z := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨p,q,r⟩ := S.reverse_path best hx
  obtain ⟨p',q',_⟩ := S.reverse_path best (S.forward hx)
  rcases e with rfl | rfl | rfl
  · rw [p,q,r]
    exact S.leap_mate hx
  · rw [q,r,p']
    exact S.tip_leap best hx
  · rw [r,p',q',(S.ring.back_tri best (S.sub (S.forward hx))).last_label,
      (S.ring.back_tri best (S.sub hx)).last_label,S.leap_label hx]

theorem central_long (best : G.Best) (hx : x ∈ S.cuts) :
    S.step (S.step (S.step (G.mate x))) ≠ G.mate x := by
  obtain ⟨p,q,r⟩ := S.reverse_path best hx
  rw [p,q,r]
  intro e
  exact S.ring.no_return (S.sub hx)
    (G.toMatching.perm.inj R.vertices.nodup (S.dart (S.forward hx)) (S.dart hx) e)

theorem central_ring (best : G.Best) (eq : H.mate = S.wire) :
    ∃ b, Ring H b ∧ G.last S.root ∈ b := by
  have step : H.f = S.step := by
    funext x
    change H.mate (R.rot (R.apex x)) = S.wire (R.rot (R.apex x))
    rw [eq]
  have t := S.ring.back_tri best S.here
  obtain ⟨b,hb,k⟩ := H.f_cycles.locate t.base_mem
  have path := H.f_cycles.cycle _ hb
  have cl := cycle_closed path
  have all : ∀ z ∈ b, S.central z :=
    cycle_all path k ⟨_,S.root_mem,.inl rfl⟩
      (fun z _ hz => by rw [step]; exact S.central_step best hz)
  have dark : ∀ z ∈ b, R.mark z = false := fun _ hz => S.central_dark best (all _ hz)
  have sub := H.f_cycles.sub hb
  have n := H.toMatching.plain_size
    (cycle_congr path (fun _ hz => H.f_dark (sub hz) (dark _ hz))) sub
  have long : 4 ≤ b.length := by
    have ne : b.length ≠ 3 := by
      intro len
      have ret := cycle_three path k len
      rw [step] at ret
      exact S.central_long best S.root_mem ret
    omega
  refine ⟨b,⟨hb,dark,long,?_⟩,?_⟩
  · intro z hz
    rw [step]
    exact S.central_period best (all _ hz)
  · obtain ⟨p,q,_⟩ := S.reverse_path best S.root_mem
    have twice := cl (cl k)
    rwa [step,p,q] at twice

end Switch

theorem Drawing.no_ring (best : G.Best) (h : Ring G a) : False := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h.cycle.nonempty
  let S : Switch G a := ⟨h,x,hx⟩
  obtain ⟨H,eq,top,_⟩ := S.improve best
  obtain ⟨b,r,m⟩ := S.central_ring best eq
  obtain ⟨c,hc,mx,_,dark⟩ := r.opposite top m
  obtain ⟨z,hz,k⟩ := On.surj (H.f_cycles.cycle _ hc).perm mx
  have mz := H.f_cycles.sub hc hz
  have mlast := H.f_cycles.sub r.face m
  have e : R.rot z = G.last S.root := by
    rw [← H.f_back mz (dark z hz),k,H.reverse _ mlast]
  exact (h.back_tri best hx).preceding (h.dark _ hx) (h.after_dark best hx) mz (dark _ hz) e

theorem Drawing.window (best : G.Best) (nd : a.Nodup) (sub : a ⊆ R.darts)
    (h : Cycle G.toMatching.plain a) (empty : a.filter R.mark = [])
    (long : 4 ≤ a.length) : Ordinary.Window (a.map R.label) := by
  have dark : ∀ x ∈ a, R.mark x = false := by
    intro x hx
    have t := (filter_eq_nil_iff.mp empty) x hx
    simpa using t
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,ring⟩ := Ring.of_no_window G nd sub h dark long bad
  exact Drawing.no_ring best ring

end Negami.Darts
