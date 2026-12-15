import AllDisks
import LocalChecks

/-!
A choice of matching rows on each rotation determines the indices,
frames and strip parameters simultaneously on the set of all ports.
No compatibility between choices on distinct rotations is required.
-/
namespace Negami.Physical

open Words Weights Concrete List

abbrev Tag := Key × Nat

variable {P : Type} {M : Incidence P} {item : P → Item} {rot : P → P}
  {p q : P} {ps : List P} {d k : Nat} {x y : Key} {a b : Item}

def Good (rot : P → P) (item : P → Item) (g : P → Tag) (d : Nat) (p : P) :=
  Matches d (g p).2 (item p) (g p).1 (item (rot p)) (g (rot p)).1

theorem Path.source (path : Path d k a x (ps.map item) (item q) y)
    (ch : Chain rot p ps q) : a = item p := by
  cases ch with
  | nil => cases path; rfl
  | cons => cases path; rfl

theorem Path.start (path : Path d k a x (ps.map item) b y)
    (ch : Chain rot p ps q) (h : ps ≠ []) : a = item p := by
  cases ch with
  | nil => exact False.elim (h rfl)
  | cons => cases path; rfl

theorem Path.assign (ch : Chain rot p ps q)
    (path : Path d k (item p) x (ps.map item) (item q) y) :
    ∃ ts : List Tag, ts.length = ps.length ∧
      (ps ≠ [] → ts.head? = some (x,k)) ∧
      ∀ g : P → Tag, ps.map g = ts → g q = (y,k) →
        g p = (x,k) ∧ ∀ r ∈ ps, Good rot item g d r := by
  induction ch generalizing x with
  | nil =>
    cases path
    exact ⟨[], rfl, fun h => False.elim (h rfl), fun _ _ e => ⟨e, by simp⟩⟩
  | @cons p q ps ch ih =>
    cases path with
    | @cons _ a _ _ z _ _ step tail =>
      have eq := tail.source ch
      subst a
      obtain ⟨ts,len,_,out⟩ := ih tail
      refine ⟨(x,k) :: ts, by rw [length_cons,len,length_cons], fun _ => rfl, ?_⟩
      intro g e endpt
      obtain ⟨u,v⟩ := cons.inj e
      obtain ⟨w,rest⟩ := out g v endpt
      refine ⟨u, ?_⟩
      intro r hr
      rcases mem_cons.mp hr with rfl | h
      · unfold Good
        rw [u,w]
        exact step
      · exact rest _ h

theorem on_cycle (ch : Cycle rot ps) (h : Fit (ps.map item)) :
    ∃ ts : List Tag, ts.length = ps.length ∧
      ∀ g : P → Tag, ps.map g = ts → ∀ r ∈ ps, Good rot item g ps.length r := by
  obtain ⟨p,run⟩ := ch.closed
  obtain ⟨k,a,x,path⟩ := h
  rw [length_map] at path
  have eq := path.start run ch.nonempty
  subst a
  obtain ⟨ts,len,start,out⟩ := path.assign run
  refine ⟨ts,len,?_⟩
  intro g e
  apply (out g e ?_).2
  have head := start ch.nonempty
  rw [← e] at head
  cases run with
  | nil => exact False.elim (ch.nonempty rfl)
  | cons => exact Option.some.inj head

def Labelled (rot : P → P) (item : P → Item) (g : P → Tag) (qs : List (List P)) :=
  ∀ ps ∈ qs, ∀ p ∈ ps, Good rot item g ps.length p

theorem join_cycles (qs : List (List P))
    (good : ∀ ps ∈ qs, Cycle rot ps ∧ Fit (ps.map item)) :
    ∃ ts : List Tag, ts.length = qs.flatten.length ∧
      ∀ g : P → Tag, qs.flatten.map g = ts → Labelled rot item g qs := by
  induction qs with
  | nil => exact ⟨[],rfl,fun _ _ ps h => False.elim (not_mem_nil h)⟩
  | cons ps qs ih =>
    obtain ⟨cy,fit⟩ := good ps mem_cons_self
    obtain ⟨us,len,front⟩ := on_cycle cy fit
    obtain ⟨vs,lv,back⟩ := ih (fun _ h => good _ (mem_cons_of_mem _ h))
    refine ⟨us ++ vs, by rw [flatten_cons,length_append,length_append,len,lv], ?_⟩
    intro g e xs hx
    rw [flatten_cons,map_append] at e
    obtain ⟨left,right⟩ := append_inj e (by rw [length_map,len])
    rcases mem_cons.mp hx with rfl | h
    · exact front _ left
    · exact back _ right xs h

theorem index_list {A B : Type} {xs : List A} (nd : xs.Nodup) (ys : List B)
    (len : ys.length = xs.length) (base : B) : ∃ g : A → B, xs.map g = ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => base, rfl⟩
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨ne,nd⟩ := nodup_cons.mp nd
      obtain ⟨g,hg⟩ := ih nd ys (Nat.succ.inj len)
      let f := fun z => if z = x then y else g z
      have eq : xs.map f = xs.map g := map_congr_left fun z hz =>
        ite_eq_right (fun (e : z = x) => ne (e ▸ hz))
      exact ⟨f, by rw [map_cons,eq,hg]; simp [f]⟩

theorem label_nodes (model : Model M item)
    (small : localComplete = true) (long : stripComplete = true) :
    ∃ g, Labelled M.rot item g M.nodes := by
  obtain ⟨ts,len,out⟩ := join_cycles M.nodes
    (fun q h => ⟨M.rotations q h, all_disks small long (model.nodes q h)⟩)
  obtain ⟨g,e⟩ := index_list (M.atNodes.symm.nodup M.once) ts len (⟨0,Frame.one,0⟩,0)
  exact ⟨g,out g e⟩

end Negami.Physical
