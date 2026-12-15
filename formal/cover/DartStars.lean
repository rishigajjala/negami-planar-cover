import Octahedral

/-!
Convert the permutation orbits at the apexes to the natural-number
star names used by the boundary-word proof. A tame face contains
entire noncrossing stars, with all six labels once in each star.
-/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {R : Layout D} {G : Drawing R}
    {a b d : List D} {x y : D}

theorem index_unique [BEq D] [LawfulBEq D] (hx : x ∈ d) (hy : y ∈ d) (e : d.idxOf x = d.idxOf y) : x = y := by
  have ax := getElem_idxOf (idxOf_lt_length_of_mem hx)
  have ay := getElem_idxOf (idxOf_lt_length_of_mem hy)
  have t := congrArg (fun n => d[n]?) e
  simp only [getElem?_eq_getElem (idxOf_lt_length_of_mem hx),
    getElem?_eq_getElem (idxOf_lt_length_of_mem hy),ax,ay] at t
  exact Option.some.inj t

theorem reach_fixed {p : D → D} (h : Reach p x y) (e : p x = x) : y = x := by
  induction h with
  | refl => rfl
  | step _ ih => rw [ih,e]

theorem noncrossing_map {A B C : Type} (f : A → B) (g : B → C) {w : List A}
    (h : Noncrossing (g ∘ f) w) : Noncrossing g (w.map f) := by
  intro a b c d hs
  obtain ⟨u,hu,e⟩ := sublist_map_iff.mp hs
  match u with
  | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at e
  | [x,y,z,t] =>
    simp at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    exact h _ _ _ _ hu

namespace Layout

variable (R : Layout D)

def letters (a : List D) := (a.filter R.mark).map R.label

noncomputable def group (x : D) : List D :=
  if h : x ∈ R.darts then Classical.choose (R.stars.locate h) else []

noncomputable def idAt (x : D) := R.groups.idxOf (R.group x)

noncomputable def encode (x : D) : Nat × Letter := (R.idAt x,R.label x)

theorem group_spec (hx : x ∈ R.darts) : R.group x ∈ R.groups ∧ x ∈ R.group x := by
  unfold group
  rw [dite_eq_left hx]
  exact Classical.choose_spec (R.stars.locate hx)

theorem group_eq (hx : x ∈ R.darts) (hy : y ∈ R.darts) :
    R.idAt x = R.idAt y ↔ Reach R.apex x y := by
  obtain ⟨a,mx⟩ := R.group_spec hx
  obtain ⟨b,my⟩ := R.group_spec hy
  rw [R.stars.class_iff a mx]
  constructor
  · intro e
    have t := index_unique a b e
    rw [t]
    exact my
  · intro k
    have t := R.stars.unique a b k my
    unfold idAt
    rw [t]

theorem singleton_tame (nd : a.Nodup) (s : a ⊆ R.darts) (e : a.filter R.mark = []) :
    Tame R.apex a := by
  have fix (x : D) (hx : x ∈ a) : R.apex x = x :=
    R.fixed x (s hx) (by simpa using filter_eq_nil_iff.mp e x hx)
  refine ⟨fun x hx => by rw [fix x hx]; exact hx, ?_⟩
  intro x y z w h r _
  have eq := reach_fixed r (fix x (h.subset (by simp)))
  have bad := nd.sublist h
  exact False.elim ((nodup_cons.mp bad).1 (by simp [eq]))

theorem tame_stars (ta : Tame R.apex a) (s : a ⊆ R.darts) (nd : a.Nodup) :
    Stars R.idAt R.label (a.filter R.mark) := by
  intro x hx
  obtain ⟨mx,lit⟩ := mem_filter.mp hx
  obtain ⟨b,gx⟩ := R.group_spec (s mx)
  rcases R.star _ b with h | ⟨z,e,dark⟩
  · obtain ⟨all,perfect⟩ := h
    have perm : R.group x ~ fiber R.idAt (R.idAt x) (a.filter R.mark) := by
      apply (perm_ext_iff_of_nodup (R.stars.part b)
        ((nd.sublist filter_sublist).sublist filter_sublist)).mpr
      intro y
      simp only [mem_filter,decide_eq_true_eq]
      constructor
      · intro hy
        have r := (R.stars.class_iff b gx).mpr hy
        exact ⟨⟨r.mem ta.1 mx,all y hy⟩,((R.group_eq (s mx) (R.stars.sub b hy)).mpr r).symm⟩
      · rintro ⟨⟨hy,_⟩,id⟩
        exact (R.stars.class_iff b gx).mp ((R.group_eq (s mx) (s hy)).mp id.symm)
    exact perfect.perm (perm.map R.label)
  · rw [e,mem_singleton] at gx
    subst z
    simp [lit] at dark

theorem tame_noncrossing (ta : Tame R.apex a) (s : a ⊆ R.darts) :
    Noncrossing R.idAt (a.filter R.mark) := by
  suffices aux : Noncrossing R.idAt a from aux.sub filter_sublist
  intro x y z w hs hxz hyw
  have mx := s (hs.subset (show x ∈ [x,y,z,w] by simp))
  have my := s (hs.subset (show y ∈ [x,y,z,w] by simp))
  have mz := s (hs.subset (show z ∈ [x,y,z,w] by simp))
  have mw := s (hs.subset (show w ∈ [x,y,z,w] by simp))
  exact (R.group_eq mx my).mpr (ta.2 _ _ _ _ hs
    ((R.group_eq mx mz).mp hxz) ((R.group_eq my mw).mp hyw))

theorem partition (ta : Tame R.apex a) (s : a ⊆ R.darts) (nd : a.Nodup) :
    ∃ marks : List (Nat × Letter), R.letters a = marks.map Prod.snd ∧
      Stars Prod.fst Prod.snd marks ∧ Noncrossing Prod.fst marks := by
  refine ⟨(a.filter R.mark).map R.encode,by simp [letters,encode,Function.comp_def],?_,
    noncrossing_map R.encode Prod.fst (R.tame_noncrossing ta s)⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
  have h := R.tame_stars ta s nd x hx
  unfold fiber at *
  rw [filter_map,map_map]
  exact h

end Layout

end Negami.Darts
