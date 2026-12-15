import Boundaries

/-! Restrict the dart type to the visible incidences. -/

namespace Negami.Compression

open List Weights Physical Words

variable {A B D : Type}

theorem chain_map {f : A → A} {g : B → B} {a b : A} {v : List A}
    (i : A → B) (c : Chain f a v b) (step : ∀ x ∈ v, i (f x) = g (i x)) :
    Chain g (i a) (v.map i) (i b) := by
  induction c with
  | nil => exact .nil _
  | cons _ ih =>
    rw [map_cons]
    apply Chain.cons
    rw [← step _ mem_cons_self]
    exact ih (fun _ h => step _ (mem_cons_of_mem _ h))

theorem cycle_map {f : A → A} {g : B → B} {v : List A}
    (i : A → B) (c : Cycle f v) (step : ∀ x ∈ v, i (f x) = g (i x)) :
    Cycle g (v.map i) := by
  obtain ⟨a,path⟩ := c.closed
  exact ⟨fun e => c.nonempty (map_eq_nil_iff.mp e), i a, chain_map _ path step⟩

theorem nd_map {u : List A} {i : A → B} {j : B → A} (h : u.Nodup)
    (back : ∀ x ∈ u, j (i x) = x) : (u.map i).Nodup := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [nodup_cons] at h
    rw [map_cons,nodup_cons]
    refine ⟨?_,ih h.2 (fun _ m => back _ (mem_cons_of_mem _ m))⟩
    intro g
    obtain ⟨y,hy,e⟩ := mem_map.mp g
    exact h.1 (by rwa [← back _ mem_cons_self,← e,back _ (mem_cons_of_mem _ hy)])

theorem map_flatten_lists (i : A → B) (ns : List (List A)) :
    (ns.map (·.map i)).flatten = ns.flatten.map i := by
  induction ns with
  | nil => rfl
  | cons v vs ih => rw [map_cons,flatten_cons,ih,flatten_cons,map_append]

theorem ends_map (i : A → B) (es : List (A × A)) :
    (es.map (fun p => (i p.1,i p.2))).flatMap ends = (es.flatMap ends).map i := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [map_cons,flatMap_cons,ih,flatMap_cons,map_append]
    rfl

theorem ends_length (es : List (A × A)) : (es.flatMap ends).length = 2 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [flatMap_cons,length_append,ih,length_cons]
    simp only [ends,length_cons,length_nil]; omega

variable {R : Raw A D} {H : Peripheral D} {us : List (List D)}
    {ns fs : List (List A)} {o : List A}

theorem lift_face {M : Incidence B} {g : B → Item} {q : List A}
    (i : A → B) (h : FaceTest R.T.next R.T.item q)
    (ag : ∀ a ∈ q, g (i a) = R.T.item a)
    (bg : ∀ a ∈ q, g (M.rot (i a)) = R.T.item (R.T.next a)) :
    Boundary M g (q.map i) := by
  have e : trace M g (q.map i) = q.flatMap
      (fun a => emitted (R.T.item a) (R.T.item (R.T.next a))) := by
    rw [trace,flatMap_map,flatMap_def,flatMap_def]
    apply congrArg List.flatten
    apply map_congr_left
    intro a ha
    simp [ag _ ha,bg _ ha]
  constructor
  · rw [e]
    exact h.1
  · rw [e]
    intro un
    obtain ⟨window,plain⟩ := h.2 un
    refine ⟨window,?_⟩
    rcases plain with ⟨a,ha,spare⟩ | ⟨rim,length⟩
    · exact .inl ⟨i a,mem_map_of_mem ha,by rwa [ag _ ha]⟩
    refine .inr ⟨?_,length⟩
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
    rw [ag _ ha,bg _ ha]
    exact rim _ ha

theorem transport (ok : R.Valid H) (n : R.Nodes ns) (s : Faces R o fs)
    (i : A → B) (j : B → A) (back : ∀ x ∈ R.live, j (i x) = x)
    (forth : ∀ y, i (j y) = y) (valid : ∀ y, j y ∈ R.live) :
    ∃ (M : Incidence B) (item : B → Item), Model M item := by
  obtain ⟨es,ep,paired⟩ := ok.pairs
  let links := es.map (fun e => (i e.1,i e.2))
  let rot := i ∘ R.T.next ∘ j
  let mate := i ∘ R.mate ∘ j
  have pr : links.flatMap ends ~ R.live.map i := by
    rw [show links = _ from rfl,ends_map]
    exact ep.map i
  have e1 (e) (m : e ∈ es) : e.1 ∈ R.live ∧ e.2 ∈ R.live :=
    ⟨ep.subset (mem_flatMap.mpr ⟨e,m,by simp [ends]⟩),
     ep.subset (mem_flatMap.mpr ⟨e,m,by simp [ends]⟩)⟩
  have eqr (a) (m : a ∈ R.live) : rot (i a) = i (R.T.next a) := by simp [rot,back a m]
  have eqm (a) (m : a ∈ R.live) : mate (i a) = i (R.mate a) := by simp [mate,back a m]
  have vsub (v) (m : v ∈ ns) : v ⊆ R.live :=
    fun _ h => n.once.subset (mem_flatten.mpr ⟨_,m,h⟩)
  have fsub (u) (m : u ∈ o :: fs) : u ⊆ R.live :=
    fun _ h => s.once.subset (mem_flatten.mpr ⟨_,m,h⟩)
  let M : Incidence B := {
    rot := rot
    mate := mate
    nodes := ns.map (·.map i)
    links := links
    outer := o.map i
    bounded := fs.map (·.map i)
    once := pr.symm.nodup (nd_map ok.nd back)
    covers := fun y => pr.symm.subset (mem_map.mpr ⟨j y,valid _,forth _⟩)
    paired := by
      intro e me
      obtain ⟨e,he,rfl⟩ := mem_map.mp me
      have ⟨ha,hb⟩ := paired _ he
      exact ⟨(eqm _ (e1 _ he).1).trans (congrArg i ha),
        (eqm _ (e1 _ he).2).trans (congrArg i hb)⟩
    atNodes := by
      rw [map_flatten_lists]
      exact (n.once.map i).trans pr.symm
    atFaces := by
      rw [← map_cons,map_flatten_lists]
      exact (s.once.map i).trans pr.symm
    rotations := by
      intro q hq
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hq
      exact cycle_map i (n.rot _ hv) (fun _ h => (eqr _ (vsub _ hv h)).symm)
    boundaries := by
      intro q hq
      rw [← map_cons] at hq
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hq
      apply cycle_map i (s.closed _ hu)
      intro a ma
      have m := fsub _ hu ma
      rw [Function.comp_apply,eqr _ m,eqm _ (n.preserves _ m)]
      rfl
  }
  refine ⟨M,R.T.item ∘ j,?_,?_,?_,?_⟩
  · have m := n.sum
    have b := s.mass
    have l := ep.length_eq
    rw [ends_length] at l
    simp only [Incidence.Euler,Incidence.faces,M,links,length_map,length_cons]
    omega
  · intro q hq
    change q ∈ ns.map (·.map i) at hq
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hq
    have e : (v.map i).map (R.T.item ∘ j) = v.map R.T.item := by
      rw [map_map]
      exact map_congr_left (fun a ha => congrArg _ (back a (vsub _ hv ha)))
    rw [e]
    exact n.disk _ hv
  · intro y
    change Compatible (R.T.item (j y)) (R.T.item (j (i (R.mate (j y)))))
    rw [back _ (ok.mate_on _ (valid _))]
    exact ok.compatible _ (valid _)
  · intro q hq
    change q ∈ fs.map (·.map i) at hq
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hq
    have sub := fsub _ (mem_cons_of_mem o hu)
    apply lift_face (R := R) i (s.test _ hu)
    · exact fun _ m => congrArg _ (back _ (sub m))
    · intro a m
      change R.T.item (j (rot (i a))) = _
      rw [eqr _ (sub m),back _ (n.preserves _ (sub m))]

/-- Sufficient reconstruction facts expressed in the original dart type. -/
theorem contract (ok : R.Valid H) (s : Survives R H us) :
    ∃ (P : Type) (M : Incidence P) (item : P → Item), Model M item := by
  classical
  obtain ⟨ns,n⟩ := ok.nodes
  obtain ⟨o,fs,faces⟩ := s.faces ok n
  obtain ⟨x,hx⟩ := exists_mem_of_ne_nil o (faces.closed _ mem_cons_self).nonempty
  have start := faces.once.subset (mem_flatten.mpr ⟨o,mem_cons_self,hx⟩)
  let P := {y : A // y ∈ R.live}
  let i : A → P := fun y => if h : y ∈ R.live then ⟨y,h⟩ else ⟨x,start⟩
  exact ⟨P, transport ok n faces i Subtype.val (fun _ h => by simp [i,h])
    (fun y => by apply Subtype.ext; simp [i,y.property]) (fun y => y.property)⟩

end Negami.Compression
