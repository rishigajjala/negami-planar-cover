import SplitRegions
import TravelCut

/-!
Every edge needing a bend is assigned a bound on the length of a
polygonal chain in its region. A subdivision replaces its bound by a
strictly smaller one on the second piece. The first piece is straight.
The bounds form a list indexed by pairs of vertices. Duplicate bounds
and entries whose edge has already been split can be left in place.
-/

namespace Negami.Plane.Regions

open Set List

variable {V : Type} {G : Graph V} {p : V → Point} {R : Regions G p}

private abbrev Bound (V : Type) := V × V × Nat

private def cost (xs : List (Bound V)) : Nat := (xs.map (fun t => t.2.2)).sum

private def pending (R : Regions G p) (xs : List (Bound V)) : Prop :=
  ∀ a b, G.adj a b → ¬seg (p a) (p b) ⊆ R.area a b →
    ∃ t ∈ xs, Same a b t.1 t.2.1 ∧ Travel (R.area a b) (p a) (p b) t.2.2

private def up (t : Bound V) : Bound (Option V) := (some t.1,some t.2.1,t.2.2)

private theorem same_old {a b u v x y : V} (t : Same x y u v) (s : Same a b u v) :
    Same x y a b := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  · exact t.elim Or.inr Or.inl

private theorem transfer {a b : V} {l r : List (Bound V)} {t : Bound V} {m : Nat}
    (h : pending R (l ++ t :: r)) (e : Same a b t.1 t.2.1) (C : Cut R a b)
    (rem : Travel C.rest C.w (p b) m) :
    pending C.regions ((none,some b,m) :: (l ++ r).map up) := by
  rintro (_|x) (_|y) adj bad
  · exact False.elim adj
  · change y = a ∨ y = b at adj
    rcases adj with f|f <;> subst y
    · change ¬seg C.w (p a) ⊆ C.piece a at bad
      rw [C.piece_left,seg,segment_symm] at bad
      exact (bad Subset.rfl).elim
    · refine ⟨_,mem_cons_self,Or.inl ⟨rfl,rfl⟩,?_⟩
      change Travel (C.piece b) C.w (p b) m
      rw [C.piece_right]
      exact rem
  · change x = a ∨ x = b at adj
    rcases adj with f|f <;> subst x
    · change ¬seg (p a) C.w ⊆ C.piece a at bad
      exact (bad (by rw [C.piece_left])).elim
    · refine ⟨_,mem_cons_self,Or.inr ⟨rfl,rfl⟩,?_⟩
      change Travel (C.piece b) (p b) C.w m
      rw [C.piece_right]
      exact rem.reverse
  · change G.adj x y ∧ ¬Same x y a b at adj
    obtain ⟨u,hu,s,w⟩ := h x y adj.1 bad
    have mu : u ∈ l ++ r := by
      rcases mem_append.mp hu with ml|mr
      · exact mem_append_left _ ml
      rcases mem_cons.mp mr with eq|mr
      · subst u
        exact (adj.2 (same_old s e)).elim
      · exact mem_append_right _ mr
    refine ⟨up u,mem_cons_of_mem _ (mem_map_of_mem mu),?_,w⟩
    rcases s with ⟨j,k⟩|⟨j,k⟩
    · exact .inl ⟨congrArg some j,congrArg some k⟩
    · exact .inr ⟨congrArg some j,congrArg some k⟩

private theorem smaller {l r : List (Bound V)} {t : Bound V} {b : V} {m : Nat}
    (lt : m < t.2.2) :
    cost ((none,some b,m) :: (l ++ r).map up) < cost (l ++ t :: r) := by
  simp only [cost,map_cons,map_append,map_map,Function.comp_def,up,sum_cons,sum_append]
  omega

private theorem by_cost (n : Nat) :
    ∀ {V : Type} [Finite V] {G : Graph V} {p : V → Point} (R : Regions G p)
      (xs : List (Bound V)), pending R xs → cost xs ≤ n →
      ∃ (W : Type) (H : Graph W) (q : W → Point),
        Finite W ∧ G.Subdivision H ∧ Straight H q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V inst G p R xs track size
    by_cases direct : R.direct
    · exact ⟨V,G,p,inst,.refl,R.straight direct⟩
    have bad_edge : ∃ a b, G.adj a b ∧ ¬seg (p a) (p b) ⊆ R.area a b := by
      apply Classical.byContradiction
      intro no
      exact direct (fun a b e => Classical.byContradiction (fun bad => no ⟨a,b,e,bad⟩))
    obtain ⟨a,b,adj,bad⟩ := bad_edge
    obtain ⟨t,mem,s,path⟩ := track a b adj bad
    obtain ⟨l,r,rfl⟩ := append_of_mem mem
    obtain ⟨w,na,nb,seg₁,m,less,rem⟩ := path.split bad
    let C : Cut R a b := ⟨adj,bad,w,na,nb,seg₁⟩
    have next := transfer track s C rem
    have lt := lt_of_lt_of_le (smaller (l := l) (r := r) (b := b) less) size
    obtain ⟨W,H,q,fin,sub,str⟩ := ih _ lt C.regions _ next le_rfl
    have first : G.Subdivision (divided G a b) := .step .refl (Negami.Plane.insert adj)
    exact ⟨W,H,q,fin,first.trans sub,str⟩

/-- Polygonal access inside pairwise separated edge regions gives a
straight drawing of a finite subdivision. -/
theorem straighten [Finite V] (R : Regions G p) (h : R.joined) :
    ∃ (W : Type) (H : Graph W) (q : W → Point),
      Finite W ∧ G.Subdivision H ∧ Straight H q := by
  classical
  let _ : Fintype G.Dart := Fintype.ofFinite _
  let edges := (Finset.univ : Finset G.Dart).toList
  let length (d : G.Dart) := (h _ _ d.property).choose
  let record (d : G.Dart) : Bound V := (d.val.1,d.val.2,length d)
  let xs := edges.map record
  apply by_cost (cost xs) R xs _ le_rfl
  intro a b adj _
  let d : G.Dart := ⟨(a,b),adj⟩
  exact ⟨record d,mem_map_of_mem (show d ∈ edges by simp [edges]),.inl ⟨rfl,rfl⟩,
    (h _ _ adj).choose_spec⟩

end Negami.Plane.Regions
