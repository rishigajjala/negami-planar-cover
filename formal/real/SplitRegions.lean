import Regions
import Subdivision

/-!
Subdivide one edge at a new point w in its region. The first piece is
a straight segment. Its complement in the old region, with the point w
put back, is the region of the second piece. All other regions survive
unchanged.
-/

noncomputable section

namespace Negami.Plane
open Set

variable {V : Type} {G : Graph V} {p : V → Point} {R : Regions G p} {a b : V}

theorem Same.rev {x y : V} (h : Same x y a b) : Same y x a b := by
  rcases h with h | h
  · exact .inr h.symm
  · exact .inl h.symm

def splitAdj (G : Graph V) (a b : V) : Option V → Option V → Prop
  | none, none => False
  | none, some x => x = a ∨ x = b
  | some x, none => x = a ∨ x = b
  | some x, some y => G.adj x y ∧ ¬Same x y a b

def divided (G : Graph V) (a b : V) : Graph (Option V) where
  adj := splitAdj G a b
  symm := by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨G.symm h.1,fun e => h.2 e.rev⟩
  loopless := by
    rintro (_ | x) h
    · exact h
    · exact G.loopless _ h.1

def insert (e : G.adj a b) : G.SplitEdge (divided G a b) where
  edge := ⟨(a,b),e⟩
  embed := some
  inj _ _ := Option.some.inj
  point := none
  fresh _ := by simp
  onto v := by cases v with
    | none => exact .inl rfl
    | some x => exact .inr ⟨x,rfl⟩
  old_adj x y := by
    change (G.adj x y ∧ ¬Same x y a b) ↔ G.adj x y ∧ (x,y) ≠ (a,b) ∧ (x,y) ≠ (b,a)
    simp only [Same,Ne,Prod.mk.injEq,not_or]
  new_adj _ := Iff.rfl

structure Cut (R : Regions G p) (a b : V) where
  adj : G.adj a b
  bad : ¬seg (p a) (p b) ⊆ R.area a b
  w : Point
  ne₁ : w ≠ p a
  ne₂ : w ≠ p b
  sub : seg (p a) w ⊆ R.area a b

namespace Cut

open Classical

variable (C : Cut R a b)

include C in
theorem diff : a ≠ b := fun e => G.loopless _ (e ▸ C.adj)

theorem inside : C.w ∈ R.area a b := C.sub (right_mem_segment ℝ _ _)

theorem fresh (x : V) : C.w ≠ p x := by
  intro eq
  rcases R.incident a b C.adj x (eq ▸ C.inside) with rfl | rfl
  · exact C.ne₁ eq
  · exact C.ne₂ eq

theorem other : p b ∉ seg (p a) C.w := by
  intro h
  exact C.bad (((convex_segment (p a) C.w).segment_subset (left_mem_segment ℝ _ _) h).trans C.sub)

def loc : Option V → Point
  | none => C.w
  | some x => p x

def rest : Set Point := R.area a b \ (seg (p a) C.w \ {C.w})

def piece (x : V) : Set Point := if x = a then seg (p a) C.w else C.rest

theorem piece_left : C.piece a = seg (p a) C.w := ite_eq_left rfl
theorem piece_right : C.piece b = C.rest := ite_eq_right C.diff.symm

def zone : Option V → Option V → Set Point
  | none, none => ∅
  | none, some x => C.piece x
  | some x, none => C.piece x
  | some x, some y => R.area x y

theorem piece_sub (x : V) : C.piece x ⊆ R.area a b := by
  unfold piece
  split
  · exact C.sub
  · exact fun _ h => h.1

theorem new_in (x : V) : C.w ∈ C.piece x := by
  unfold piece
  split
  · exact right_mem_segment ℝ _ _
  · exact ⟨C.inside,fun h => h.2 rfl⟩

theorem end_in (x : V) (hx : x = a ∨ x = b) : p x ∈ C.piece x := by
  rcases hx with rfl | rfl
  · rw [C.piece_left]
    exact left_mem_segment ℝ _ _
  · rw [C.piece_right]
    exact ⟨R.finish _ _ C.adj,fun h => C.other h.1⟩

theorem end_only {x v : V} (hx : x = a ∨ x = b) (hit : p v ∈ C.piece x) : v = x := by
  have old := R.incident _ _ C.adj _ (C.piece_sub _ hit)
  rcases hx with rfl | rfl
  · rw [C.piece_left] at hit
    exact old.resolve_right (fun e => C.other (e ▸ hit))
  · rw [C.piece_right] at hit
    apply old.resolve_left
    rintro rfl
    exact hit.2 ⟨left_mem_segment ℝ _ _, Ne.symm C.ne₁⟩

theorem same_piece {x y : V} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    {z : Point} (u : z ∈ C.piece x) (v : z ∈ C.piece y) (diff : z ≠ C.w) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · rw [C.piece_left] at u
    rw [C.piece_right] at v
    exact False.elim (v.2 ⟨u,diff⟩)
  · rw [C.piece_left] at v
    rw [C.piece_right] at u
    exact False.elim (u.2 ⟨v,diff⟩)
  · rfl

include C in
theorem old_disjoint {u v : V} (h : G.adj u v ∧ ¬Same u v a b) {z : Point}
    (s : z ∈ R.area u v) (t : z ∈ R.area a b) (ne : ∀ x, z ≠ p x) : False :=
  h.2 (R.meet u v a b h.1 C.adj z s t ne)

def regions : Regions (divided G a b) C.loc where
  inj := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact False.elim (C.fresh y h)
    · exact False.elim (C.fresh x h.symm)
    · exact congrArg some (R.inj h)
  area := C.zone
  symm := by
    rintro (_ | x) (_ | y) h
    · rfl
    · rfl
    · rfl
    · exact R.symm _ _ h.1
  start := by
    rintro (_ | x) (_ | y) h
    · exact False.elim h
    · exact C.new_in _
    · exact C.end_in _ h
    · exact R.start _ _ h.1
  incident := by
    rintro (_ | x) (_ | y) h (_ | v) hv
    · exact False.elim h
    · exact False.elim h
    · exact .inl rfl
    · exact .inr (congrArg some (C.end_only h hv))
    · exact .inr rfl
    · exact .inl (congrArg some (C.end_only h hv))
    · exact False.elim (C.old_disjoint h hv C.inside C.fresh)
    · exact (R.incident _ _ h.1 v hv).imp (congrArg some) (congrArg some)
  meet := by
    rintro (_ | x) (_ | y) (_ | u) (_ | v) h k z hz kz ne <;>
      simp only [divided,splitAdj] at h k
    all_goals simp only [zone] at hz kz
    all_goals have old : ∀ w, z ≠ p w := fun w => ne (some w)
    · exact .inl ⟨rfl,congrArg some (C.same_piece h k hz kz (ne none))⟩
    · exact .inr ⟨rfl,congrArg some (C.same_piece h k hz kz (ne none))⟩
    · exact False.elim (C.old_disjoint k kz (C.piece_sub _ hz) old)
    · exact .inr ⟨congrArg some (C.same_piece h k hz kz (ne none)),rfl⟩
    · exact .inl ⟨congrArg some (C.same_piece h k hz kz (ne none)),rfl⟩
    · exact False.elim (C.old_disjoint k kz (C.piece_sub _ hz) old)
    · exact False.elim (C.old_disjoint h hz (C.piece_sub _ kz) old)
    · exact False.elim (C.old_disjoint h hz (C.piece_sub _ kz) old)
    · rcases R.meet _ _ _ _ h.1 k.1 z hz kz old with e | e
      · exact .inl ⟨congrArg some e.1,congrArg some e.2⟩
      · exact .inr ⟨congrArg some e.1,congrArg some e.2⟩

end Cut
end Negami.Plane
