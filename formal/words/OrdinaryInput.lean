import OrdinaryCheck

/-!
The projection in the first five modes has the same unmasked data as
a projection with many apexes. The extra-period flag and table checks
force phase zero whenever no marked letter repeats. An arbitrary cut
before a nonempty rim letter lifts to a cut before its emitting angle.
-/

namespace Negami.Words.Ordinary

open List Bridge

variable {V L : Type}

def marked (e : Piece V L) : Word := e.common.actual
def original (e : Piece V L) : Word := e.label.word.map e.src.frame.f

/-- The underlying walk and its exact entry at each occurrence. -/
structure Outline (d : Prices V L) (G : Network V L)
    (es : List (Piece V L)) (s : Site V) : Prop where
  route : Route s es s
  recorded : ∀ e ∈ es, d.raw e ∈ G
  allowed : ∀ e ∈ es, e.corner.extra ≠ 0 → 3 ≤ e.corner.z

structure Facts (post : V → Bool) (e : Piece V L) : Prop where
  checked : e.corner.Checked
  phase : e.corner.z ≠ 0 → 3 < e.corner.fixed.length
  markedLink : post e.src.vertex = true → e.corner.fixed = []
  plainLink : post e.src.vertex = true → e.label.word = []
  rim : post e.src.vertex = false → e.corner.fixed = [] →
    e.label.rim = true → e.label.word.length = 1

variable {s : Site V} {e : Piece V L} {es xs ys : List (Piece V L)}
    {post : V → Bool} {G : Network V L} {d : Prices V L}
    {k : Search.Scale} {p : V → Int}

theorem single_sub (he : e ∈ es) : marked e <+ es.flatMap marked := by
  obtain ⟨l, r, rfl⟩ := append_of_mem he
  rw [flatMap_append, flatMap_cons]
  exact (sublist_append_left _ _).trans (sublist_append_right _ _)

theorem fixed_empty (unmarked : es.flatMap marked = []) (he : e ∈ es) :
    e.corner.fixed = [] := by
  have hem := flatMap_eq_nil_iff.mp unmarked e he
  rw [marked, Arc.common, Corner.actual_inFrame, map_eq_nil_iff,
    Corner.actual, append_eq_nil_iff] at hem
  exact hem.1

theorem Facts.zero (f : Facts post e) (nd : (marked e).Nodup) :
    e.corner.z = 0 ∧ e.corner.extra = 0 ∧ e.corner.fixed.length ≤ 3 := by
  have size := (f.checked.inFrame e.src.frame).sparse.short nd
  rw [Corner.actual_inFrame, length_map, Corner.actual, length_append] at size
  have hz : e.corner.z = 0 := by
    by_cases h : e.corner.z = 0
    · exact h
    have := f.phase h
    omega
  have ex : e.corner.extra = 0 := by
    by_cases h : e.corner.extra = 0
    · exact h
    have := f.checked.allowed h
    omega
  exact ⟨hz, ex, by omega⟩

theorem Facts.one_letters (f : Facts post e) (nd : (marked e).Nodup) (h : Nat) :
    common (.one h) e = marked e := by
  have extra := (f.zero nd).2.1
  change e.corner.fixed.map e.src.frame.f = _
  rw [marked, Arc.common, Corner.actual_inFrame, Corner.actual, extra, copies, append_nil]

theorem rotate_route (r : Route s (xs ++ e :: ys) s) :
    Route e.src ((e :: ys) ++ xs) e.src := by
  obtain ⟨_, a, b⟩ := r.split
  cases b with
  | cons tail => exact (Route.cons tail).append a

theorem rotate_cost (d : Prices V L) (xs ys : List (Piece V L)) :
    Search.cost ((ys ++ xs).map d.raw) = Search.cost ((xs ++ ys).map d.raw) := by
  rw [map_append, map_append, Search.cost_append, Search.cost_append, Int.add_comm]

theorem max_on_list {α : Type} (f : α → Nat) {as : List α} (ne : as ≠ []) :
    ∃ a ∈ as, ∀ b ∈ as, f b ≤ f a := by
  induction as with
  | nil => contradiction
  | cons a as ih =>
    by_cases empty : as = []
    · subst as
      exact ⟨a, mem_cons_self, by simp⟩
    obtain ⟨b, hb, best⟩ := ih empty
    by_cases le : f a ≤ f b
    · refine ⟨b, mem_cons_of_mem _ hb, ?_⟩
      intro x hx
      rcases mem_cons.mp hx with rfl | h
      · exact le
      exact best x h
    · refine ⟨a, mem_cons_self, ?_⟩
      intro x hx
      rcases mem_cons.mp hx with rfl | h
      · exact Nat.le_refl _
      exact Nat.le_trans (best x h) (by omega)

/-- A cut at the next emitted letter. Empty link words between two
angles are put on the preceding side of the cut. -/
theorem letter_cut {α : Type} {f : α → Word} {as : List α} {u v : Word}
    (single : ∀ a ∈ as, (f a).length ≤ 1)
    (split : as.flatMap f = u ++ v) (nonempty : v ≠ []) :
    ∃ left a right, as = left ++ (a :: right) ∧ f a ≠ [] ∧
      left.flatMap f = u ∧ (a :: right).flatMap f = v := by
  induction as generalizing u with
  | nil =>
    rw [flatMap_nil, eq_comm, append_eq_nil_iff] at split
    exact False.elim (nonempty split.2)
  | cons a as ih =>
    have tail : ∀ b ∈ as, (f b).length ≤ 1 := fun b hb => single b (mem_cons_of_mem _ hb)
    by_cases empty : f a = []
    · rw [flatMap_cons, empty, nil_append] at split
      obtain ⟨l, x, r, he, hx, hl, hr⟩ := ih tail split
      exact ⟨a :: l, x, r, by rw [he]; rfl, hx, by simp [empty, hl], hr⟩
    cases u with
    | nil => exact ⟨[], a, as, rfl, empty, rfl, split⟩
    | cons y u =>
      have size := single a mem_cons_self
      obtain ⟨z, rest, h⟩ := exists_cons_of_ne_nil empty
      rw [h, length_cons] at size
      have er : rest = [] := length_eq_zero_iff.mp (by omega)
      subst rest
      rw [flatMap_cons, h, singleton_append, cons_append, cons.injEq] at split
      obtain ⟨rfl, split⟩ := split
      obtain ⟨l, x, r, he, hx, hl, hr⟩ := ih tail split
      exact ⟨a :: l, x, r, by rw [he]; rfl, hx, by simp [h, hl], hr⟩

variable [DecidableEq V]

theorem Outline.facts (r : Outline d G es s) (ok : Verified k post G p)
    (he : e ∈ es) : Facts post e := by
  have known := r.recorded e he
  obtain ⟨checked, link⟩ := checked_entry ok.tableOK known (r.allowed e he)
  obtain ⟨phase, pl, rim⟩ := of_decide_eq_true (all_eq_true.mp ok.extraOK _ known)
  exact ⟨checked, phase, link, pl, rim⟩

theorem Outline.one_word (r : Outline d G es s) (ok : Verified k post G p)
    (nd : (es.flatMap marked).Nodup) (h : Nat) :
    es.flatMap (common (.one h)) = es.flatMap marked := by
  rw [flatMap_def, flatMap_def]
  exact congrArg List.flatten (map_congr_left
    (fun e he => (r.facts ok he).one_letters (nd.sublist (single_sub he)) h))

theorem Outline.one_allowed (r : Outline d G es s) (ok : Verified k post G p)
    {h : Nat} (he : e ∈ es) (small : e.corner.fixed.length ≤ h) :
    Allowed (.one h) post G d e :=
  ⟨r.recorded e he, (r.facts ok he).markedLink, fun _ => decide_eq_true small,
    fun _ hm => by contradiction⟩

theorem Outline.bare_allowed (r : Outline d G es s) (ok : Verified k post G p)
    (empty : es.flatMap marked = []) (he : e ∈ es) :
    Allowed .bare post G d e :=
  ⟨r.recorded e he, (r.facts ok he).plainLink,
    fun _ => isEmpty_iff.mpr (fixed_empty empty he), fun _ hm => by contradiction⟩

theorem Outline.rim_allowed (r : Outline d G es s) (ok : Verified k post G p)
    (empty : es.flatMap marked = []) (he : e ∈ es)
    (ports : post e.src.vertex = false → e.label.rim = true) :
    Allowed .rim post G d e := by
  have f := r.facts ok he
  have unmarked := fixed_empty empty he
  exact ⟨r.recorded e he, f.plainLink, fun pre =>
    (Bool.and_eq_true _ _).mpr ⟨isEmpty_iff.mpr unmarked, ports pre⟩,
    fun pre _ => f.rim pre unmarked (ports pre)⟩

end Negami.Words.Ordinary
