import FirstReturn

/-!
The raw combinatorial map has one auxiliary dart at each occurrence
between ports. Its mate is itself. We delete those auxiliary darts,
retaining the gap between successive visible darts as a word.
-/

namespace Negami.Compression

open List Weights Physical Words

variable {A D : Type}

theorem ValidDisk_nonempty {q : Disk} (h : ValidDisk q) : q ≠ [] := by
  intro e
  subst q
  cases h with
  | retained4 _ order =>
    have h := order.perm.length_eq
    simp [kept4] at h
  | @retained3 x a b c d j _ _ order =>
    have h := order.perm.length_eq
    obtain ⟨j,hj⟩ := j
    have h' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h' with rfl|rfl|rfl <;> simp [kept3] at h
  | one _ order =>
    have h := order.perm.length_eq
    simp [triangle] at h
  | three _ _ _ _ order =>
    have h := order.perm.length_eq
    simp [claw] at h
  | four _ _ _ _ _ _ order =>
    have h := order.perm.length_eq
    simp [square] at h
  | path _ order =>
    have h := order.perm.length_eq
    simp only [length_nil,strip,length_map,unlabelledStrip] at h
    split at h <;> split at h <;> simp at h

theorem flatMap_flatten {X Y : Type} (g : X → List Y) (rows : List (List X)) :
    rows.flatten.flatMap g = (rows.map (·.flatMap g)).flatten := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rw [flatten_cons,flatMap_append,ih,map_cons,flatten_cons]

theorem filter_rows {X : Type} (test : X → Bool) (rows : List (List X)) :
    rows.flatten.filter test = (rows.map (·.filter test)).flatten := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rw [flatten_cons,filter_append,ih,map_cons,flatten_cons]

/-- The numerical contribution of an uncompressed node and the
classification of its physical disk after suppression. -/
structure Local (T : Tour A) (unit : A → Int) (xs : List A) : Prop where
  disk : ValidDisk ((xs.filter T.live).map T.item)
  mass : total unit xs = 6 * ((xs.filter T.live).length - (2 : Int))

theorem Local.nonempty {T : Tour A} {unit : A → Int} {xs : List A}
    (h : Local T unit xs) : xs.filter T.live ≠ [] :=
  fun e => ValidDisk_nonempty h.disk (by simp [e])

structure Raw (A D : Type) where
  T : Tour A
  ports : List A
  mate : A → A
  unit : A → Int
  entry : A → D
  segment : A → List D

namespace Raw

variable (R : Raw A D)

def live := R.ports.filter R.T.live

noncomputable def piece (a : A) := (R.T.chunk a).flatMap R.segment
noncomputable def next := R.mate ∘ R.T.next

structure Valid (H : Peripheral D) : Prop where
  distinct : R.ports.Nodup
  rotation : R.ports.map R.T.rot ~ R.ports
  preserved : ∀ a ∈ R.ports, R.mate a ∈ R.ports
  opposite : ∀ a ∈ R.ports, R.mate (R.mate a) = a
  dummy : ∀ a ∈ R.ports, R.T.live a = false ↔ R.mate a = a
  compatible : ∀ a ∈ R.live, Compatible (R.T.base a) (R.T.base (R.mate a))
  inactive : ∀ a ∈ R.ports, R.T.live a = false → (R.T.base a).port = .l
  path : ∀ a ∈ R.ports, Chain (H.M.mate ∘ H.M.rot) (R.entry a) (R.segment a)
    (R.entry (R.mate (R.T.rot a)))
  raw : ∀ a ∈ R.ports, (R.segment a).map (fun d => (H.label d,H.mark d)) =
    emitted (R.T.base a) (R.T.base (R.T.rot a))
  rows : ∀ v : List A, v ⊆ R.ports → v.Nodup → Cycle R.T.rot v → Local R.T R.unit v

/-- Consequences of the first-return rule around the nodes. -/
structure Nodes (ns : List (List A)) : Prop where
  once : ns.flatten ~ R.live
  rot : ∀ n ∈ ns, Cycle R.T.next n
  disk : ∀ n ∈ ns, ValidDisk (n.map R.T.item)
  sum : total R.unit R.ports =
    6 * ((R.live.length : Int) - 2 * (ns.length : Int))
  split : R.live.flatMap R.T.chunk ~ R.ports
  hop : ∀ a ∈ R.live, R.T.Hop a (R.T.run a).1 (R.T.next a)

variable {R} {H : Peripheral D}

theorem Valid.nd (h : R.Valid H) : R.live.Nodup :=
  h.distinct.sublist (filter_sublist ..)

theorem Valid.mate_on (h : R.Valid H) (a : A) (m : a ∈ R.live) :
    R.mate a ∈ R.live := by
  obtain ⟨hm,t⟩ := mem_filter.mp m
  have hp := h.preserved _ hm
  refine mem_filter.mpr ⟨hp,?_⟩
  cases e : R.T.live (R.mate a) with
  | true => rfl
  | false =>
    have k := (h.dummy _ hp).mp e
    rw [h.opposite _ hm] at k
    have g := (h.dummy _ hm).mpr k.symm
    rw [g] at t
    contradiction

theorem Valid.mate_ne (h : R.Valid H) (a : A) (m : a ∈ R.live) : R.mate a ≠ a := by
  obtain ⟨hm,t⟩ := mem_filter.mp m
  intro g
  have k := (h.dummy _ hm).mpr g
  rw [k] at t
  contradiction

theorem Valid.pairs (h : R.Valid H) :
    ∃ es : List (A × A), es.flatMap ends ~ R.live ∧
      ∀ e ∈ es, R.mate e.1 = e.2 ∧ R.mate e.2 = e.1 :=
  partition_pairs h.nd h.mate_on (fun _ m => h.opposite _ (mem_filter.mp m).1) h.mate_ne

theorem Valid.nodes (h : R.Valid H) : ∃ ns, R.Nodes ns := by
  obtain ⟨rs,p,cycles⟩ := partition_cycles h.distinct h.rotation
  have ok (n : List A) (mem : n ∈ rs) : Local R.T R.unit n :=
    h.rows n (fun x hx => p.subset (mem_flatten.mpr ⟨_,mem,hx⟩))
      (nodup_block (p.symm.nodup h.distinct) mem) (cycles _ mem)
  let ns := rs.map (·.filter R.T.live)
  have once : ns.flatten ~ R.live := by
    unfold ns live
    rw [← filter_rows]
    exact p.filter _
  refine ⟨ns,once,?_,?_,?_,?_,?_⟩
  · intro n mem
    obtain ⟨n,hn,rfl⟩ := mem_map.mp mem
    exact (Tour.compact_cycle (cycles _ hn) (ok _ hn).nonempty).1
  · intro n mem
    obtain ⟨n,hn,rfl⟩ := mem_map.mp mem
    exact (ok _ hn).disk
  · rw [← total_perm p,← once.length_eq]
    unfold ns
    rw [← filter_rows,length_map]
    clear once ns p cycles
    induction rs with
    | nil => simp [total]
    | cons n rs ih =>
      have g := ih (fun _ hx => ok _ (mem_cons_of_mem _ hx))
      have m := (ok _ mem_cons_self).mass
      rw [flatten_cons,total_append,filter_append,length_append,length_cons]
      omega
  · have aux (zs : List (List A))
        (hs : ∀ n ∈ zs, Cycle R.T.rot n)
        (gs : ∀ n ∈ zs, Local R.T R.unit n) :
        (zs.flatten.filter R.T.live).flatMap R.T.chunk ~ zs.flatten := by
      induction zs with
      | nil => exact .nil
      | cons z zs ih =>
        rw [flatten_cons,filter_append,flatMap_append]
        exact (Tour.compact_cycle (hs _ mem_cons_self) (gs _ mem_cons_self).nonempty).2.1.append
          (ih (fun _ hx => hs _ (mem_cons_of_mem _ hx))
            (fun _ hx => gs _ (mem_cons_of_mem _ hx)))
    exact ((p.symm.filter _).flatMap_right _).trans ((aux rs cycles ok).trans p)
  · intro a m
    obtain ⟨n,hn,hx⟩ := mem_flatten.mp (once.symm.subset m)
    obtain ⟨n,hr,rfl⟩ := mem_map.mp hn
    exact (Tour.compact_cycle (cycles _ hr) (ok _ hr).nonempty).2.2 _ hx

variable {ns : List (List A)}

theorem Nodes.perm (n : R.Nodes ns) : R.live.map R.T.next ~ R.live :=
  (n.once.symm.map _).trans ((step_union n.rot).trans n.once)

theorem Nodes.preserves (n : R.Nodes ns) (a : A) (m : a ∈ R.live) :
    R.T.next a ∈ R.live := n.perm.subset (mem_map_of_mem m)

theorem Nodes.contains (n : R.Nodes ns) (a : A) (m : a ∈ R.live) :
    ∀ y ∈ R.T.chunk a, y ∈ R.ports :=
  fun _ hy => n.split.subset (mem_flatMap.mpr ⟨a,m,hy⟩)

theorem Valid.piece_path (h : R.Valid H) (n : R.Nodes ns) (a : A) (m : a ∈ R.live) :
    Chain (H.M.mate ∘ H.M.rot) (R.entry a) (R.piece a) (R.entry (R.next a)) := by
  have g := n.hop _ m
  have u := n.contains _ m
  have path := g.across (mate := R.mate)
    (fun x hx => (h.dummy x (u x (mem_cons_of_mem _ hx))).mp (g.hidden _ hx))
  exact expand_chain (start := R.entry) path (fun _ hx => h.path _ (u _ hx))

theorem Valid.piece_word (h : R.Valid H) (n : R.Nodes ns) (a : A) (m : a ∈ R.live) :
    (R.piece a).map (fun d => (H.label d,H.mark d)) =
    emitted (R.T.item a) (R.T.item (R.T.next a)) := by
  have g := n.hop _ m
  have u := n.contains _ m
  exact g.emit (fun x hx => h.inactive x (u x (mem_cons_of_mem _ hx)) (g.hidden _ hx))
    (fun _ hx => h.raw _ (u _ hx))

theorem Valid.perm (h : R.Valid H) (n : R.Nodes ns) : R.live.map R.next ~ R.live := by
  rw [next,← map_map]
  exact (n.perm.map _).trans (perm_involution h.nd h.mate_on
    (fun _ m => h.opposite _ (mem_filter.mp m).1))

theorem Nodes.expand (n : R.Nodes ns) :
    R.live.flatMap R.piece ~ R.ports.flatMap R.segment := by
  unfold piece
  rw [← flatMap_assoc]
  exact n.split.flatMap_right _

end Raw

end Negami.Compression
