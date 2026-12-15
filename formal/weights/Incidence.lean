import Std

/-!
Finite incidence accounting. A port is an occurrence. Node cycles
follow the rotation, whereas face cycles rotate and then cross a link.
The two ends of a link can be at the same node. Its two sides can be
on the same face. Neither addition below identifies these occurrences.
-/

namespace Negami.Weights

open List

variable {P A : Type} {f g : A → Int} {xs ys : List A}

def total (f : A → Int) : List A → Int
  | [] => 0
  | a :: as => f a + total f as

theorem total_append (f : A → Int) (xs ys : List A) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total, ih, Int.add_assoc]

theorem total_perm (p : xs ~ ys) (f : A → Int) : total f xs = total f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [total, total, ih]
  | swap => simp only [total]; omega
  | trans _ _ a b => exact a.trans b

theorem total_le (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h x mem_cons_self) (ih (fun a ha => h a (mem_cons_of_mem _ ha)))

theorem total_add (f g : A → Int) (xs : List A) :
    total (fun a => f a + g a) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total, ih]; omega

theorem total_map {B : Type} (f : B → Int) (u : A → B) (xs : List A) :
    total f (xs.map u) = total (fun a => f (u a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [map_cons, total, total, ih]

theorem total_flatten (f : A → Int) (groups : List (List A)) :
    total (total f) groups = total f groups.flatten := by
  induction groups with
  | nil => rfl
  | cons x xs ih => rw [total, ih, flatten_cons, total_append]

theorem total_const (xs : List A) (c : Int) :
    total (fun _ => c) xs = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, ih, length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- An ordered list of source ports, together with its final destination. -/
inductive Chain (step : P → P) : P → List P → P → Prop
  | nil (a : P) : Chain step a [] a
  | cons {a b : P} {ps : List P} (tail : Chain step (step a) ps b) :
      Chain step a (a :: ps) b

structure Cycle (step : P → P) (ps : List P) : Prop where
  nonempty : ps ≠ []
  closed : ∃ a, Chain step a ps a

variable {step : P → P} {a b c : P} {ps qs : List P}

theorem Chain.append (x : Chain step a ps b) (y : Chain step b qs c) :
    Chain step a (ps ++ qs) c := by
  induction x with
  | nil => exact y
  | cons _ ih => exact .cons (ih y)

theorem Chain.split (h : Chain step a (ps ++ qs) c) :
    ∃ b, Chain step a ps b ∧ Chain step b qs c := by
  induction ps generalizing a with
  | nil => exact ⟨a, .nil _, h⟩
  | cons x ps ih =>
    cases h with
    | cons tail =>
      obtain ⟨b, left, right⟩ := ih tail
      exact ⟨b, .cons left, right⟩

theorem Chain.shift (h : Chain step a ps b) : a :: ps.map step = ps ++ [b] := by
  induction h with
  | nil => rfl
  | cons _ ih => rw [map_cons, ih]; rfl

theorem Cycle.perm (h : Cycle step ps) : ps.map step ~ ps := by
  obtain ⟨p, path⟩ := h.closed
  have shift : p :: ps.map step ~ p :: ps := by
    rw [path.shift]
    exact perm_append_comm (l₂ := [p])
  exact (perm_cons _).mp shift

/-- A cycle may be rooted at any port, including a second occurrence
of a rooted type having period less than the node degree. -/
theorem Cycle.root (h : Cycle step ps) (ha : a ∈ ps) :
    ∃ qs, ps ~ qs ∧ Chain step a qs a := by
  obtain ⟨xs, ys, rfl⟩ := append_of_mem ha
  obtain ⟨_, path⟩ := h.closed
  obtain ⟨_, left, right⟩ := path.split
  cases right with
  | cons tail => exact ⟨(a :: ys) ++ xs, perm_append_comm, (Chain.cons tail).append left⟩

def ends (e : P × P) : List P := [e.1, e.2]

/-- Combinatorial data of a finite oriented map, with an exterior face.
The two permutations of the list of ports are incidence identities.
Euler's formula is a separate hypothesis. -/
structure Incidence (P : Type) where
  rot : P → P
  mate : P → P
  nodes : List (List P)
  links : List (P × P)
  outer : List P
  bounded : List (List P)
  once : (links.flatMap ends).Nodup
  covers : ∀ a, a ∈ links.flatMap ends
  paired : ∀ e ∈ links, mate e.1 = e.2 ∧ mate e.2 = e.1
  atNodes : nodes.flatten ~ links.flatMap ends
  atFaces : (outer :: bounded).flatten ~ links.flatMap ends
  rotations : ∀ q ∈ nodes, Cycle rot q
  boundaries : ∀ u ∈ outer :: bounded, Cycle (mate ∘ rot) u

namespace Incidence

variable (M : Incidence P)

def ports := M.links.flatMap ends

def faces := M.outer :: M.bounded

def Euler : Prop := M.nodes.length + M.faces.length = M.links.length + 2

theorem mate_mate (a : P) : M.mate (M.mate a) = a := by
  obtain ⟨⟨p, q⟩, he, h⟩ := mem_flatMap.mp (M.covers a)
  obtain ⟨hp, hq⟩ := M.paired (p, q) he
  change M.mate p = q at hp
  change M.mate q = p at hq
  simp only [ends, mem_cons, not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [hp, hq]

theorem count_ports : M.ports.length = M.links.length * 2 := by
  unfold ports
  induction M.links with
  | nil => rfl
  | cons e links ih =>
    rw [flatMap_cons, length_append, ih, length_cons]
    simp [ends]
    omega

theorem rotate_ports : M.ports.map M.rot ~ M.ports := by
  have aux (qs : List (List P)) (h : ∀ q ∈ qs, Cycle M.rot q) :
      qs.flatten.map M.rot ~ qs.flatten := by
    induction qs with
    | nil => exact .nil
    | cons q qs ih =>
      rw [flatten_cons, map_append]
      exact (h q mem_cons_self).perm.append (ih (fun x hx => h x (mem_cons_of_mem _ hx)))
  exact ((M.atNodes.map M.rot).symm.trans (aux M.nodes M.rotations)).trans M.atNodes

def nodeMass (angle port : P → Int) (q : List P) :=
  total (fun a => angle a + port (M.rot a)) q

def faceMass (angle side : P → Int) (u : List P) :=
  total (fun a => angle a + side (M.rot a)) u

theorem regroup (angle f : P → Int) (groups : List (List P))
    (p : groups.flatten ~ M.ports) :
    total (total (fun a => angle a + f (M.rot a))) groups =
      total angle M.ports + total f M.ports := by
  rw [total_flatten, total_perm p, total_add, ← total_map f M.rot, total_perm M.rotate_ports]

private theorem total_ends (f : P → Int) (links : List (P × P)) :
    total f (links.flatMap ends) = total (fun e => f e.1 + f e.2) links := by
  induction links with
  | nil => rfl
  | cons e links ih => simp only [flatMap_cons, total_append, ih, ends, total]; omega

/-- Sum the two directed payments once per link. The two descriptions
of the angle contribution cancel by the incidence permutations. -/
theorem comparison (angle port side : P → Int)
    (both : ∀ e ∈ M.links, side e.1 + side e.2 ≤ port e.1 + port e.2) :
    total (M.faceMass angle side) M.faces ≤ total (M.nodeMass angle port) M.nodes := by
  unfold faceMass nodeMass
  rw [M.regroup angle side M.faces M.atFaces, M.regroup angle port M.nodes M.atNodes,
    ports, total_ends side, total_ends port]
  exact Int.add_le_add_left (total_le both) _

end Incidence

end Negami.Weights
