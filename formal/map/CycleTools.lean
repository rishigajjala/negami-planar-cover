import Physical
import Peripheral

/-!
Basic facts for finite rotations. A cycle always lists its sources,
so the first port must not be repeated at the end.
-/

namespace Negami.Physical.turn

open List

variable {A B : Type} {u v w : List A}

theorem symm (h : turn u v) : turn v u := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨b,a,rfl,rfl⟩

theorem perm (h : turn u v) : u ~ v := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact perm_append_comm

theorem trans (h : turn u v) (k : turn v w) : turn u w := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,e,rfl⟩ := k
  rcases append_eq_append_iff.mp e with ⟨s,rfl,rfl⟩ | ⟨s,rfl,rfl⟩
  · exact ⟨s,d ++ b,by simp,by simp⟩
  · exact ⟨a ++ c,s,by simp,by simp⟩

theorem flatMap (h : turn u v) (f : A → List B) : turn (u.flatMap f) (v.flatMap f) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a.flatMap f, b.flatMap f, flatMap_append, flatMap_append⟩

theorem map (h : turn u v) (f : A → B) : turn (u.map f) (v.map f) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a.map f, b.map f, map_append, map_append⟩

theorem filter (h : turn u v) (p : A → Bool) : turn (u.filter p) (v.filter p) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a.filter p, b.filter p, filter_append _ _, filter_append _ _⟩

theorem window {u v : Words.Word} (h : turn u v) (g : Words.Ordinary.Window v) :
    Words.Ordinary.Window u := by
  obtain ⟨a,b,rfl,sz,nd⟩ := g
  obtain ⟨x,y,e,t⟩ := h.trans (show turn (a ++ b) (b ++ a) from ⟨a,b,rfl,rfl⟩)
  exact ⟨x,y,e,t ▸ sz,t ▸ nd⟩

end Negami.Physical.turn

namespace Negami.Compression

open List Weights Physical

variable {A B : Type} {x y a b : A} {u v w : List A} {us vs : List (List A)}
    {f : A → A}

theorem perm_nodup (hu : u.Nodup) (hv : v.Nodup) (he : ∀ z, z ∈ u ↔ z ∈ v) :
    u ~ v := by
  classical
  apply perm_iff_count.mpr
  intro z
  rw [nodup_iff_count_eq_ite.mp hu, nodup_iff_count_eq_ite.mp hv]
  simp [he]

theorem perm_total (e : ∀ c : A → Int, total c u = total c v) : u ~ v := by
  classical
  have ind (x : A) (xs : List A) :
      total (fun a => if a = x then 1 else 0) xs = (xs.count x : Int) := by
    induction xs with
    | nil => simp [total]
    | cons y ys ih =>
      rw [total, ih, count_cons]
      by_cases he : y = x <;> simp [he, Int.add_comm]
  apply perm_iff_count.mpr
  intro x
  have he := e (fun a => if a = x then 1 else 0)
  rw [ind, ind] at he
  omega

theorem nodup_block (hu : us.flatten.Nodup) (h : u ∈ us) : u.Nodup := by
  obtain ⟨xs,ys,rfl⟩ := append_of_mem h
  rw [flatten_append,flatten_cons,nodup_append] at hu
  exact (nodup_append.mp hu.2.1).1

theorem unique_block (hu : us.flatten.Nodup)
    (h : u ∈ us) (g : v ∈ us) (a : x ∈ u) (b : x ∈ v) : u = v := by
  induction us with
  | nil => contradiction
  | cons w ws ih =>
    rw [flatten_cons,nodup_append] at hu
    rcases mem_cons.mp h with rfl | h₁ <;> rcases mem_cons.mp g with rfl | g₁
    · rfl
    · exact (hu.2.2 _ a _ (mem_flatten.mpr ⟨_,g₁,b⟩) rfl).elim
    · exact (hu.2.2 _ b _ (mem_flatten.mpr ⟨_,h₁,a⟩) rfl).elim
    · exact ih hu.2.1 h₁ g₁

theorem chain_head (ch : Chain f x (y :: u) a) : x = y := by cases ch; rfl

theorem chain_inside (ch : Chain f x u y) (hx : u ≠ []) : x ∈ u := by
  cases ch with
  | nil => contradiction
  | cons => exact mem_cons_self

theorem rotate_to (c : Cycle f u) (hx : x ∈ u) :
    ∃ v, turn u (x :: v) ∧ Chain f x (x :: v) x := by
  obtain ⟨r,s,rfl⟩ := append_of_mem hx
  obtain ⟨_,ch⟩ := c.closed
  obtain ⟨_,left,right⟩ := ch.split
  cases right with
  | cons tail =>
    exact ⟨s ++ r, ⟨r,_,rfl,rfl⟩, (Chain.cons tail).append left⟩

theorem cycle_turn (c : Cycle f u) (h : turn u v) : Cycle f v := by
  obtain ⟨r,s,rfl,rfl⟩ := h
  obtain ⟨_,ch⟩ := c.closed
  obtain ⟨_,left,right⟩ := ch.split
  refine ⟨?_,_,right.append left⟩
  intro e
  exact c.nonempty (by simpa [append_eq_nil_iff, and_comm] using e)

theorem closed_in (c : Cycle f u) (h : x ∈ u) : f x ∈ u :=
  c.perm.subset (mem_map_of_mem h)

theorem pair_in (c : Cycle f u) (h : y ∈ u) : ∃ x ∈ u, f x = y :=
  mem_map.mp (c.perm.symm.subset h)

theorem chain_prefix (h : Chain f x u a) (g : Chain f x v b) :
    (∃ z, v = u ++ z ∧ Chain f a z b) ∨ (∃ z, u = v ++ z ∧ Chain f b z a) := by
  induction h generalizing v with
  | nil => exact .inl ⟨_,rfl,g⟩
  | cons ch ih =>
    cases g with
    | nil => exact .inr ⟨_,rfl,.cons ch⟩
    | cons tail =>
      rcases ih tail with ⟨z,rfl,g⟩ | ⟨z,rfl,g⟩
      · exact .inl ⟨z,rfl,g⟩
      · exact .inr ⟨z,rfl,g⟩

theorem first_return (h : Chain f x u x) (g : Chain f x v x)
    (ne : u ≠ []) (ne' : v ≠ []) (nd : u.Nodup) (nd' : v.Nodup) : u = v := by
  rcases chain_prefix h g with ⟨z,rfl,ch⟩ | ⟨z,rfl,ch⟩
  · by_cases e : z = []
    · simp [e]
    exact (nodup_append.mp nd').2.2 _ (chain_inside h ne) _ (chain_inside ch e) rfl |>.elim
  · by_cases e : z = []
    · simp [e]
    exact (nodup_append.mp nd).2.2 _ (chain_inside g ne') _ (chain_inside ch e) rfl |>.elim

theorem same_cycle (c : Cycle f u) (d : Cycle f v) (nd : u.Nodup) (nd' : v.Nodup)
    (a : x ∈ u) (b : x ∈ v) : turn u v := by
  obtain ⟨l,hl,p⟩ := rotate_to c a
  obtain ⟨r,hr,q⟩ := rotate_to d b
  have e := first_return p q (cons_ne_nil _ _) (cons_ne_nil _ _)
    (hl.perm.nodup nd) (hr.perm.nodup nd')
  exact hl.trans (e.symm ▸ hr.symm)

theorem propagate {P : A → Prop} (c : Cycle f u) (h : x ∈ u) (start : P x)
    (step : ∀ a ∈ u, P a → P (f a)) : ∀ y ∈ u, P y := by
  obtain ⟨v,t,ch⟩ := rotate_to c h
  have aux {a b : A} {vs : List A} (p : Chain f a vs b) (hs : vs ⊆ u)
      (ha : P a) : ∀ z ∈ vs, P z := by
    induction p with
    | nil => simp
    | cons tail ih =>
      intro z hz
      rcases mem_cons.mp hz with rfl | hz
      · exact ha
      · exact ih (fun _ h => hs (mem_cons_of_mem _ h)) (step _ (hs mem_cons_self) ha) _ hz
  exact fun z hz => aux ch t.perm.symm.subset start _ (t.perm.subset hz)

theorem step_union {us : List (List A)} (cycles : ∀ u ∈ us, Cycle f u) :
    us.flatten.map f ~ us.flatten := by
  induction us with
  | nil => exact .nil
  | cons u us ih =>
    rw [flatten_cons,map_append]
    exact (cycles _ mem_cons_self).perm.append (ih (fun _ h => cycles _ (mem_cons_of_mem _ h)))

end Negami.Compression
