import CycleTools

/-!
Partition a finite permutation into simple cycles. Equality up to
rotation is enough when comparing two partitions of the same set.
-/

namespace Negami.Compression

open List Weights Physical

variable {A B : Type} {x y a b : A} {u v w : List A}
    {us vs : List (List A)} {f : A → A}

@[elab_as_elim] theorem length_ind {motive : List A → Prop} (u : List A)
    (ind : ∀ u, (∀ v : List A, v.length < u.length → motive v) → motive u) :
    motive u := by
  suffices aux : ∀ n, ∀ xs : List A, xs.length = n → motive xs from aux _ u rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs h
    exact ind xs (fun v hv => ih _ (h ▸ hv) _ rfl)

inductive Matches (R : A → B → Prop) : List A → List B → Prop
  | nil : Matches R [] []
  | cons {x y xs ys} (h : R x y) (t : Matches R xs ys) : Matches R (x :: xs) (y :: ys)

theorem Matches.length {R : A → B → Prop} {xs ys} (h : Matches R xs ys) :
    xs.length = ys.length := by
  induction h <;> simp_all

theorem cancel_left (p : u ++ v ~ u ++ w) : v ~ w := by
  induction u with
  | nil => exact p
  | cons x u ih => exact ih p.cons_inv

theorem split_sub (nd : u.Nodup) (nv : v.Nodup) (s : v ⊆ u) :
    ∃ w, u ~ v ++ w := by
  classical
  let p := fun x => decide (x ∈ v)
  have t : u.filter p ~ v := by
    apply perm_nodup (nd.sublist (filter_sublist ..)) nv
    intro x
    simp only [mem_filter, p, decide_eq_true_iff]
    exact ⟨And.right, fun h => ⟨s h,h⟩⟩
  exact ⟨_,(filter_append_perm p u).symm.trans (t.append_right _)⟩

theorem path_cycle {U : List A} (closed : ∀ a ∈ U, f a ∈ U) (x : A) (hx : x ∈ U) :
    ∃ v, v ⊆ U ∧ v.Nodup ∧ Cycle f v := by
  suffices aux : ∀ n : Nat, ∀ v y, Chain f x v y → v ⊆ U → v.Nodup → y ∈ U →
      U.length ≤ v.length + n → ∃ w, w ⊆ U ∧ w.Nodup ∧ Cycle f w from
    aux U.length [] x (.nil _) (by simp) (by simp) hx (by simp)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v y h sub nd mem size
    by_cases back : y ∈ v
    · obtain ⟨r,s,rfl⟩ := append_of_mem back
      obtain ⟨_,_,g⟩ := h.split
      have t := chain_head g
      subst_vars
      exact ⟨_,fun _ hz => sub (mem_append_right _ hz),
        (nodup_append.mp nd).2.1,cons_ne_nil _ _,_,g⟩
    have h' : Chain f x (v ++ [y]) (f y) := h.append (.cons (.nil _))
    have sub' : v ++ [y] ⊆ U := by
      intro z hz
      simp only [mem_append,mem_singleton] at hz
      rcases hz with h | rfl
      · exact sub h
      · exact mem
    have nd' : (v ++ [y]).Nodup := by
      rw [nodup_append]
      refine ⟨nd,by simp,?_⟩
      intro a ha b hb
      rw [mem_singleton] at hb
      exact fun e => back ((e.trans hb) ▸ ha)
    have bound := nd'.length_le_of_subset sub'
    simp only [length_append,length_cons,length_nil] at bound
    exact ih (n-1) (by omega) _ _ h' sub' nd' (closed _ mem) (by simp; omega)

theorem partition_cycles (nd : u.Nodup) (per : u.map f ~ u) :
    ∃ rows : List (List A), rows.flatten ~ u ∧ ∀ v ∈ rows, Cycle f v := by
  induction u using length_ind with
  | ind u ih =>
    by_cases z : u = []
    · exact ⟨[],by simp [z],by simp⟩
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil u z
    obtain ⟨v,sub,nv,cy⟩ := path_cycle
      (fun a ha => per.subset (mem_map_of_mem ha)) x hx
    obtain ⟨w,p⟩ := split_sub nd nv sub
    have lt : w.length < u.length := by
      have l := p.length_eq
      rw [length_append] at l
      have := length_pos_iff.mpr cy.nonempty
      omega
    have pw : w.map f ~ w := by
      have h := (p.map f).symm.trans (per.trans p)
      rw [map_append] at h
      exact cancel_left ((cy.perm.symm.append_right _).trans h)
    obtain ⟨rs,q,H⟩ := ih w lt (nodup_append.mp (p.nodup nd)).2.1 pw
    refine ⟨v :: rs,(q.append_left v).trans p.symm,?_⟩
    intro v' hv'
    rcases mem_cons.mp hv' with rfl | h
    · exact cy
    · exact H _ h

theorem perm_involution (nd : u.Nodup) (on : ∀ x ∈ u, f x ∈ u)
    (inv : ∀ x ∈ u, f (f x) = x) : u.map f ~ u := by
  have mapped : (u.map f).Nodup := by
    have aux (s : List A) (sub : s ⊆ u) (ns : s.Nodup) : (s.map f).Nodup := by
      induction s with
      | nil => simp
      | cons x s ih =>
        rw [map_cons,nodup_cons]
        rw [nodup_cons] at ns
        refine ⟨?_,ih (fun _ h => sub (mem_cons_of_mem _ h)) ns.2⟩
        intro h
        obtain ⟨y,hy,he⟩ := mem_map.mp h
        apply ns.1
        rwa [← inv x (sub mem_cons_self), ← he, inv y (sub (mem_cons_of_mem _ hy))]
    exact aux u (fun _ h => h) nd
  apply perm_nodup mapped nd
  intro x
  rw [mem_map]
  exact ⟨fun ⟨y,hy,he⟩ => he ▸ on _ hy, fun h => ⟨_,on _ h,inv _ h⟩⟩

theorem partition_pairs (nd : u.Nodup) (on : ∀ x ∈ u, f x ∈ u)
    (inv : ∀ x ∈ u, f (f x) = x) (ne : ∀ x ∈ u, f x ≠ x) :
    ∃ pairs : List (A × A), pairs.flatMap ends ~ u ∧
      ∀ e ∈ pairs, f e.1 = e.2 ∧ f e.2 = e.1 := by
  induction u using length_ind with
  | ind u ih =>
    by_cases z : u = []
    · exact ⟨[],by simp [z],by simp⟩
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil u z
    have sub : [x,f x] ⊆ u := by
      intro y hy
      simp only [mem_cons, not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact on _ hx
    have nd' : [x,f x].Nodup := by simp [Ne.symm (ne _ hx)]
    obtain ⟨w,p⟩ := split_sub nd nd' sub
    have lt : w.length < u.length := by
      have l := p.length_eq
      simp at l
      omega
    have sub' : w ⊆ u := fun _ h => p.symm.subset (mem_append_right _ h)
    have pw : w.map f ~ w := by
      have h := (p.map f).symm.trans ((perm_involution nd on inv).trans p)
      rw [map_append,map_cons,map_cons,map_nil,inv _ hx] at h
      exact cancel_left ((Perm.swap (f x) x []).append_right _ |>.trans h)
    obtain ⟨ps,q,H⟩ := ih w lt (nodup_append.mp (p.nodup nd)).2.1
      (fun _ h => pw.subset (mem_map_of_mem h)) (fun _ h => inv _ (sub' h))
      (fun _ h => ne _ (sub' h))
    refine ⟨(x,f x) :: ps,(q.append_left _).trans p.symm,?_⟩
    intro e he
    rcases mem_cons.mp he with rfl | h
    · exact ⟨rfl,inv x hx⟩
    · exact H _ h

/-- A chain subdivides into any prescribed nonuniform list of steps. -/
theorem expand_chain {g : B → B} {start : A → B} {pieces : A → List B}
    (h : Chain f a u b) (step : ∀ x ∈ u, Chain g (start x) (pieces x) (start (f x))) :
    Chain g (start a) (u.flatMap pieces) (start b) := by
  induction h with
  | nil => exact .nil _
  | cons _ ih =>
    exact (step _ mem_cons_self).append (ih (fun _ hx => step _ (mem_cons_of_mem _ hx)))

theorem expand_cycle {g : B → B} {start : A → B} {pieces : A → List B}
    (h : Cycle f u) (ne : u.flatMap pieces ≠ [])
    (step : ∀ x ∈ u, Chain g (start x) (pieces x) (start (f x))) :
    Cycle g (u.flatMap pieces) := by
  obtain ⟨a,ch⟩ := h.closed
  exact ⟨ne,start a,expand_chain ch step⟩

/-- Compare two partitions of a common list by matching the first cycle
with the unique one on the other side sharing its first dart. -/
theorem align {U : Type} {cs : List U} {encode : U → List A}
    (cover : (cs.map encode).flatten ~ vs.flatten)
    (nd : vs.flatten.Nodup)
    (left : ∀ q ∈ cs, Cycle f (encode q))
    (right : ∀ v ∈ vs, Cycle f v) :
    ∃ ds : List U, ds ~ cs ∧ Matches (fun q v => turn (encode q) v) ds vs := by
  induction vs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨[],.nil,.nil⟩
    | cons q qs =>
      have h := cover.length_eq
      simp only [map_cons,flatten_cons,length_append,flatten_nil,length_nil] at h
      exact ((left q mem_cons_self).nonempty (length_eq_zero_iff.mp (by omega))).elim
  | cons v vs ih =>
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil v (right v mem_cons_self).nonempty
    have hmem := cover.symm.subset (mem_flatten.mpr ⟨v,mem_cons_self,hx⟩)
    obtain ⟨q,hm,hq⟩ := mem_flatten.mp hmem
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hm
    have nt := nodup_block (cover.symm.nodup nd) (mem_map_of_mem (f := encode) hz)
    have t := same_cycle (left _ hz) (right _ mem_cons_self) nt
      (nodup_block nd mem_cons_self) hq hx
    obtain ⟨as,bs,rfl⟩ := append_of_mem hz
    have p : as ++ z :: bs ~ z :: (bs ++ as) := perm_append_comm
    have hrest : ((bs ++ as).map encode).flatten ~ vs.flatten := by
      have h := (p.map encode).flatten.symm.trans cover
      rw [map_cons,flatten_cons,flatten_cons] at h
      exact cancel_left ((t.perm.symm.append_right _).trans h)
    obtain ⟨ds,hd,good⟩ := ih hrest (nodup_append.mp nd).2.1
      (fun q hq => left _ (p.symm.subset (mem_cons_of_mem _ hq)))
      (fun _ h => right _ (mem_cons_of_mem _ h))
    exact ⟨z :: ds,(hd.cons _).trans p.symm,.cons t good⟩

end Negami.Compression
