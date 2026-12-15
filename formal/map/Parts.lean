import WhiteFaces

/-!
Classifying a rotation by its sequence of local records. The records
retain the allowance of each auxiliary occurrence as well as its label.
A proof of a path in these records still tracks its actual first and
last dart.
-/

namespace Negami.Compression

open List Weights Physical Words

variable {A : Type} {v w : List A}

theorem disk_turn {u z : Disk} (t : turn u z) (c : ValidDisk z) : ValidDisk u := by
  cases c with
  | retained4 n h => exact .retained4 n (t.trans h)
  | retained3 n a h => exact .retained3 n a (t.trans h)
  | one g h => exact .one g (t.trans h)
  | three d a b c h => exact .three d a b c (t.trans h)
  | four d a b c e f h => exact .four d a b c e f (t.trans h)
  | path s h => exact .path s (t.trans h)

theorem Local.turn {T : Tour A} {unit : A → Int} (c : Local T unit w)
    (t : Physical.turn v w) : Local T unit v := by
  have q := t.filter T.live
  exact ⟨disk_turn (q.map _) c.disk, by rw [total_perm t.perm,q.perm.length_eq,c.mass]⟩

/-- Local information at one occurrence of a rotation. -/
structure Bead where
  live : Bool
  item : Item
  pay : Int
  deriving DecidableEq, Repr

def beads (T : Tour A) (unit : A → Int) (a : A) : Bead := ⟨T.live a,T.base a,unit a⟩

def spacer (price : Int) (x : Letter) : Bead :=
  ⟨false,⟨.l,x,false,[],[(x,true)]⟩,price⟩

def visible (a : Item) (k : Int) : Bead := ⟨true,a,k⟩

/-- A visible occurrence with its following gap. -/
structure Part where
  base : Item
  cost : Int
  gap : Word
  each : Int

namespace Part

def unpack (p : Part) : List Bead :=
  visible p.base p.cost :: p.gap.map (spacer p.each)

def render (p : Part) : Item := { p.base with gap := p.base.gap ++ dots p.gap }

def charge (p : Part) : Int := p.cost + (p.gap.length : Int) * p.each

@[simp] theorem mass (p : Part) : total Bead.pay p.unpack = p.charge := by
  rw [unpack,total,total_map]
  change p.cost + total (fun _ : Letter => p.each) p.gap = p.charge
  rw [total_const]; rfl

theorem amounts (ps : List Part) :
    total Bead.pay (ps.flatMap unpack) = total charge ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [flatMap_cons,total_append,mass,ih,total]

theorem hidden (u : Word) (k : Int) :
    ((u.map (spacer k)).flatMap (·.item.gap)) = dots u := by
  induction u with
  | nil => rfl
  | cons x xs ih => rw [map_cons,flatMap_cons,ih]; rfl

theorem count (ps : List Part) :
    ((ps.flatMap unpack).filter (·.live)).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e : (p.gap.map (spacer p.each)).filter (·.live) = [] := by
      apply filter_eq_nil_iff.mpr
      intro b hb
      obtain ⟨x,_,rfl⟩ := mem_map.mp hb
      simp [spacer]
    simp only [flatMap_cons,unpack,filter_append,filter_cons,visible,e,
      ↓reduceIte,cons_append,nil_append,length_cons]
    exact congrArg Nat.succ ih

theorem initial {p : Part} {ps : List Part} {a : A} {xs : List A}
    {g : A → Bead} (e : (a :: xs).map g = (p :: ps).flatMap unpack) :
    g a = visible p.base p.cost := (cons.inj e).1

theorem first_unique {p : Part} {ps : List Part}
    (once : ∀ q ∈ ps, p.base ≠ q.base)
    {a : A} {xs : List A} {g : A → Bead}
    (e : (a :: xs).map g = (p :: ps).flatMap unpack) : a ∉ xs := by
  intro mem
  have here : g a ∈ xs.map g := mem_map_of_mem mem
  rw [initial e,(cons.inj e).2] at here
  rcases mem_append.mp here with h|h
  · obtain ⟨x,_,eq⟩ := mem_map.mp h
    simp [spacer,visible] at eq
  obtain ⟨q,hq,u⟩ := mem_flatMap.mp h
  rcases mem_cons.mp u with eq|eq
  · exact once q hq (congrArg Bead.item eq)
  obtain ⟨x,_,eq⟩ := mem_map.mp eq
  simp [spacer,visible] at eq

end Part

/-- A labelled chain. Its endpoints are actual occurrences, whereas
its middle list only displays properties of the successive occurrences. -/
inductive Travel (f : A → A) (g : A → Bead) : A → List Bead → A → Prop
  | nil (a) : Travel f g a [] a
  | cons {a b c tags t} (atA : g a = t) (step : f a = b)
      (rest : Travel f g b tags c) : Travel f g a (t :: tags) c

variable {f : A → A} {g : A → Bead} {a b c : A} {xs ys : List Bead}

theorem Travel.one {t : Bead} (h : g a = t) (step : f a = b) : Travel f g a [t] b :=
  .cons h step (.nil _)

theorem Travel.append (h : Travel f g a xs b) (k : Travel f g b ys c) :
    Travel f g a (xs ++ ys) c := by
  induction h with
  | nil => exact k
  | cons x y _ ih => exact .cons x y (ih k)

theorem Travel.path (t : Travel f g a xs b) :
    ∃ ds, Chain f a ds b ∧ ds.map g = xs := by
  induction t with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons x y z _ _ t s _ ih =>
    obtain ⟨ds,p,e⟩ := ih
    exact ⟨x :: ds,.cons (s ▸ p),by rw [map_cons,t,e]⟩

theorem chain_turn {a : A} {u : List A} (c : Cycle f v) (nd : v.Nodup)
    (m : a ∈ v) (h : Chain f a (a :: u) a) (ne : a ∉ u) : turn v (a :: u) := by
  obtain ⟨w,t,p⟩ := rotate_to c m
  have aux {s r : List A} {z : List A} (eq : a :: s = (a :: r) ++ z)
      (ch : Chain f a z a) (hn : a ∉ s) : a :: s = a :: r := by
    by_cases e : z = []
    · simpa [e] using eq
    simp only [cons_append,cons.injEq,true_and] at eq
    exact (hn (eq ▸ mem_append_right _ (chain_inside ch e))).elim
  rcases chain_prefix p h with ⟨z,e,ch⟩|⟨z,e,ch⟩
  · rw [aux e ch ne]
    exact t
  · rw [← aux e ch (nodup_cons.mp (t.perm.nodup nd)).1]
    exact t

variable {T : Tour A} {unit : A → Int}

theorem rendered {x : A} {ds : List A} {parts : List Part} (ch : Chain T.rot a ds x)
    (last : T.live x = true) (e : ds.map (beads T unit) = parts.flatMap Part.unpack) :
    (ds.filter T.live).map T.item = parts.map Part.render := by
  induction parts generalizing a ds with
  | nil =>
    have h : ds = [] := map_eq_nil_iff.mp e
    simp [h]
  | cons p ps ih =>
    have eq := e
    rw [flatMap_cons,Part.unpack,cons_append] at eq
    cases ds with
    | nil => contradiction
    | cons u us =>
      have front := Part.initial e
      have on : T.live u = true := congrArg Bead.live front
      have base : T.base u = p.base := congrArg Bead.item front
      have side := (cons.inj eq).2
      let l := us.take p.gap.length
      let r := us.drop p.gap.length
      have ltags : l.map (beads T unit) = p.gap.map (spacer p.each) := by
        unfold l
        rw [map_take,side,← length_map (f := spacer p.each) (as := p.gap),take_left]
      have rtags : r.map (beads T unit) = ps.flatMap Part.unpack := by
        unfold r
        rw [map_drop,side,← length_map (f := spacer p.each) (as := p.gap),drop_left]
      have split : u :: us = (u :: l) ++ r := by simp [l,r]
      rw [split] at ch ⊢
      obtain ⟨b,head,tail⟩ := ch.split
      have dest : T.live b = true := by
        cases h : r with
        | nil =>
          rw [h] at tail
          have eb : b = x := by simpa using tail.shift
          rwa [eb]
        | cons y ys =>
          rw [h] at tail rtags
          have eb := chain_head tail
          cases ps with
          | nil => contradiction
          | cons p ps => rw [eb]; exact congrArg Bead.live (Part.initial rtags)
      have hidden : ∀ z ∈ l, T.live z = false := by
        intro z hz
        have m := mem_map_of_mem (f := beads T unit) hz
        rw [ltags] at m
        obtain ⟨_,_,h⟩ := mem_map.mp m
        exact congrArg Bead.live h.symm
      have hop : T.Hop u l b := ⟨on,dest,hidden,(chain_head head) ▸ head⟩
      have lab : l.flatMap (fun z => (T.base z).gap) = dots p.gap := by
        have hh := congrArg (List.flatMap (fun z : Bead => z.item.gap)) ltags
        rw [Part.hidden,flatMap_map] at hh
        exact hh
      have lab' : T.item u = p.render := by
        rw [hop.item_eq,Tour.withGap,flatMap_cons,lab,base]
        rfl
      have bare : l.filter T.live = [] := filter_eq_nil_iff.mpr (fun y hy => by simp [hidden y hy])
      rw [filter_append,filter_cons,ite_eq_left on,bare,singleton_append,map_cons,lab',
        ih tail rtags,map_cons]

theorem represented {parts : List Part} {v : List A} {a : A}
    (ch : Chain T.rot a v a) (on : T.live a = true)
    (e : v.map (beads T unit) = parts.flatMap Part.unpack)
    (disk : ValidDisk (parts.map Part.render))
    (charge : total Part.charge parts = 6 * ((parts.length : Int) - 2)) :
    Local T unit v := by
  have word := rendered ch on e
  have length := congrArg List.length word
  rw [length_map,length_map] at length
  refine ⟨word ▸ disk,?_⟩
  have m := congrArg (total Bead.pay) e
  rw [Part.amounts,total_map] at m
  exact (show total unit v = _ from m).trans (by rw [charge,length])

theorem via_parts {p : Part} {ps : List Part} {a : A}
    (cycle : Cycle T.rot v) (nd : v.Nodup) (m : a ∈ v)
    (path : Travel T.rot (beads T unit) a ((p :: ps).flatMap Part.unpack) a)
    (uniq : ∀ q ∈ ps, p.base ≠ q.base)
    (disk : ValidDisk ((p :: ps).map Part.render))
    (charge : total Part.charge (p :: ps) = 6 * (((p :: ps).length : Int) - 2)) :
    Local T unit v := by
  obtain ⟨ds,ch,e⟩ := path.path
  cases ds with
  | nil => contradiction
  | cons y ys =>
    have h := chain_head ch
    subst y
    have on : T.live a = true := congrArg Bead.live (Part.initial e)
    exact (represented ch on e disk charge).turn (chain_turn cycle nd m ch (Part.first_unique uniq e))

end Negami.Compression
