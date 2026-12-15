import Assemble

/-!
Transport from the physical map to the numerical inequalities.
Matching preserves each marked occurrence. On a corner with no marked
occurrences it also preserves every letter of the ordinary word.
-/
namespace Negami.Physical

open Words Weights Concrete List

variable {P : Type} {M : Incidence P} {item : P → Item} {g : P → Tag}

theorem Labelled.at_port (h : Labelled M.rot item g M.nodes) (p : P) :
    ∃ d, Good M.rot item g d p := by
  obtain ⟨ps,hps,hp⟩ := mem_flatten.mp (M.atNodes.symm.subset (M.covers p))
  exact ⟨ps.length,h ps hps p hp⟩

theorem Labelled.shape (h : Labelled M.rot item g M.nodes) (p : P) :
    Shape (T.degree (g p).1.root) (item p) (g p).1 (g (M.rot p)).1 := by
  obtain ⟨_,shape,_⟩ := h.at_port p
  exact ⟨shape.1,rfl,shape.2.2⟩

theorem Labelled.trim (h : Labelled M.rot item g M.nodes) (p : P) :
    (item p).trim = (first (code (g p).1.root)).rename (g p).1.frame :=
  (h.shape p).2.2.1

theorem Labelled.port (h : Labelled M.rot item g M.nodes) (p : P) :
    (item p).port = T.port (g p).1.root :=
  by have e := congrArg Item.port (h.trim p); exact e

theorem Labelled.recorded (h : Labelled M.rot item g M.nodes) (model : Model M item)
    (ok : compatibleCheck = true) (p : P) :
    record M (fun a => (g a).1.root) (fun a => (g a).1.frame) p ∈ T.links := by
  have edge : Compatible (item p).trim (item (M.mate p)).trim := model.links p
  rw [h.trim, h.trim] at edge
  exact link_mem.mpr ⟨mem_range.mpr (h.shape p).1, mem_range.mpr (h.shape (M.mate p)).1,
    linked ok edge⟩

def place (h : Labelled M.rot item g M.nodes) (model : Model M item)
    (ok : compatibleCheck = true) : Placement T M where
  kind a := (g a).1.root
  frame a := (g a).1.frame
  z a := (g a).1.z
  extra a := (g a).1.extra (g a).2
  successor a := (h.shape a).2.2.2.1
  common a := (h.shape a).2.2.2.2.1
  phase a := (h.shape a).2.2.2.2.2.1
  degree q hq a ha := (h q hq a ha).1.2.1
  listed := h.recorded model ok
  exits a := (h.shape a).2.2.2.2.2.2
  allowed a := (g a).1.extra_allowed _

variable (h : Labelled M.rot item g M.nodes) (model : Model M item) (ok : compatibleCheck = true)

theorem marked_word (u : List P) :
    marked (trace M item u) = u.flatMap (place h model ok).markedAt := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨_,_,eq,_⟩ := h.at_port a
    unfold trace at *
    rw [flatMap_cons,marked_append,eq,ih,flatMap_cons]
    rfl

theorem plain_word (u : List P) (empty : marked (trace M item u) = []) :
    (trace M item u).map Prod.fst = u.flatMap (place h model ok).wordAt := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨_,_,_,eq⟩ := h.at_port a
    unfold trace at *
    rw [flatMap_cons,marked_append,append_eq_nil_iff] at empty
    rw [flatMap_cons,map_append,eq empty.1,ih empty.2,flatMap_cons]
    rfl

theorem face_geometry (u : List P) (hu : u ∈ M.bounded) :
    (place h model ok).Geometry u := by
  have boundary := model.bounded u hu
  constructor
  · rw [← marked_word h model ok]
    exact boundary.partition
  · intro eq
    rw [← marked_word h model ok] at eq
    rw [← plain_word h model ok u eq]
    obtain ⟨win,cases⟩ := boundary.empty eq
    refine ⟨win, ?_⟩
    rcases cases with ⟨a,ha,spare⟩ | ⟨edge,len⟩
    · unfold bare at spare
      rw [h.port] at spare
      exact .inl ⟨a,ha,spare⟩
    · refine .inr ⟨?_, by rwa [length_map]⟩
      intro a ha
      have both := edge a ha
      unfold rim at both
      rw [h.port,h.port] at both
      exact both

theorem realize (model : Model M item) (small : localComplete = true)
    (long : stripComplete = true) (ok : compatibleCheck = true) :
    ∃ R : Placement T M, ∀ u ∈ M.bounded, R.Geometry u := by
  obtain ⟨_,h⟩ := label_nodes model small long
  exact ⟨place h model ok,face_geometry h model ok⟩

#print axioms realize

end Negami.Physical
