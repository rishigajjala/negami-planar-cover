import OrdinaryInput

/-!
Section 6.3. The one-apex mode chooses a corner of maximum mark
count. The two empty modes choose the bare port or the first of four
successive distinct rim labels. All choices reroot the very same
list of occurrences, so they preserve its signed cost.
-/

namespace Negami.Words.Ordinary

open List Bridge

/-- Four cyclically consecutive letters, all distinct. -/
def Window (w : Word) : Prop :=
  ∃ l r, w = l ++ r ∧ ((r ++ l).take 4).length = 4 ∧ ((r ++ l).take 4).Nodup

theorem Window.four {w : Word} (h : Window w) : Four w := by
  obtain ⟨l, r, rfl, size, nd⟩ := h
  exact ⟨_, nd, size, fun _ hx => perm_append_comm.subset ((take_sublist _ _).subset hx)⟩

theorem Window.cut {w : Word} (h : Window w) :
    ∃ l r, w = l ++ r ∧ r ≠ [] ∧ ((r ++ l).take 4).Nodup := by
  obtain ⟨l, r, he, size, nd⟩ := h
  by_cases hr : r = []
  · subst r
    simp at he nd
    subst w
    exact ⟨[], l, rfl, fun hl => by simp [hl] at size, by simpa using nd⟩
  exact ⟨l, r, he, hr, nd⟩

theorem Four.perm {u v : Word} (h : Four u) (p : u ~ v) : Four v := by
  obtain ⟨t, nd, len, sub⟩ := h
  exact ⟨t, nd, len, fun _ hi => p.subset (sub hi)⟩

variable {V L : Type} [DecidableEq V] {s : Site V} {e : Piece V L}
    {es : List (Piece V L)} {post : V → Bool} {G : Network V L} {d : Prices V L}
    {k : Search.Scale} {p : V → Int}

/-- Exactly six marked labels, once each. The range of the maximum
and the starting incidence both follow from the word and table. -/
theorem one_bound (ok : Verified k post G p) (r : Outline d G es s)
    (one : Perfect (es.flatMap marked)) : k.cap ≤ Search.cost (es.map d.raw) := by
  obtain ⟨a, ha, hx⟩ := mem_flatMap.mp (one.covers 0)
  have pos : 0 < a.corner.fixed.length := by
    rw [← (r.facts ok ha).one_letters (one.nodup.sublist (single_sub ha)) 1] at hx
    change _ ∈ a.corner.fixed.map a.src.frame.f at hx
    have len := length_pos_of_mem hx
    rwa [length_map] at len
  have ne : es ≠ [] := by intro he; simp [he] at ha
  obtain ⟨e, he, top⟩ := max_on_list (fun b : Piece V L => b.corner.fixed.length) ne
  let h := e.corner.fixed.length
  have lo : 1 ≤ h := Nat.le_trans pos (top a ha)
  have hi : h ≤ 3 :=
    ((r.facts ok he).zero (one.nodup.sublist (single_sub he))).2.2
  have pre : post e.src.vertex = false := by
    cases hp : post e.src.vertex with
    | false => rfl
    | true =>
      have empty := (r.facts ok he).markedLink hp
      unfold h at lo
      simp [empty] at lo
  have all : ∀ x ∈ es, Allowed (.one h) post G d x :=
    fun x mx => r.one_allowed ok mx (top x mx)
  obtain ⟨xs, ys, split⟩ := append_of_mem he
  have perm : es ~ (e :: ys) ++ xs := by rw [split]; exact perm_append_comm
  have route := r.route
  rw [split] at route
  have fullWord : Perfect (es.flatMap (common (.one h))) := by
    rw [r.one_word ok one.nodup]
    exact one
  have rotated := fullWord.perm (perm.flatMap_right _)
  have rootStart : starting (.one h) (entry e) = true := by
    change (e.corner.fixed.length == e.corner.fixed.length) = true
    simp
  have setup : Setup (.one h) post G d ((e :: ys) ++ xs) e.src :=
    ⟨rotate_route route, fun x mx => all x (perm.symm.subset mx),
      root_mem (all e he) pre rootStart, rotated.nodup, one_finish rotated h⟩
  rw [split, ← rotate_cost]
  exact setup.bound (one_mem lo hi) ok

/-- No marked letters and at least one starting port of type b or s. -/
theorem bare_bound (ok : Verified k post G p) (r : Outline d G es s)
    (empty : es.flatMap marked = []) (four : Four (es.flatMap original))
    (port : ∃ e ∈ es, post e.src.vertex = false ∧ e.label.spare = true) :
    k.cap ≤ Search.cost (es.map d.raw) := by
  obtain ⟨e, he, pre, spare⟩ := port
  obtain ⟨xs, ys, split⟩ := append_of_mem he
  have perm : es ~ (e :: ys) ++ xs := by rw [split]; exact perm_append_comm
  have route := r.route
  rw [split] at route
  have chosen := r.bare_allowed ok empty he
  have setup : Setup .bare post G d ((e :: ys) ++ xs) e.src :=
    ⟨rotate_route route, fun _ hx => r.bare_allowed ok empty (perm.symm.subset hx),
      root_mem chosen pre spare, trivial, (four.perm (perm.flatMap_right original)).finish⟩
  rw [split, ← rotate_cost]
  exact setup.bound (by simp [modes]) ok

/-- No marked letters and all angles run between two split tips.
The fifth letter need not be distinct from the preceding four. -/
theorem rim_bound (ok : Verified k post G p) (r : Outline d G es s)
    (empty : es.flatMap marked = [])
    (ports : ∀ e ∈ es, post e.src.vertex = false → e.label.rim = true)
    (window : Window (es.flatMap original)) (len : 5 ≤ (es.flatMap original).length) :
    k.cap ≤ Search.cost (es.map d.raw) := by
  have all : ∀ e ∈ es, Allowed .rim post G d e :=
    fun e he => r.rim_allowed ok empty he (ports e he)
  have single : ∀ e ∈ es, (original e).length ≤ 1 := by
    intro e he
    rw [original, length_map]
    cases hp : post e.src.vertex with
    | true => simp [(r.facts ok he).plainLink hp]
    | false => exact Nat.le_of_eq ((all e he).size hp rfl)
  obtain ⟨l, u, cut, nonempty, nd⟩ := window.cut
  obtain ⟨xs, e, ys, split, ne, left, right⟩ := letter_cut single cut nonempty
  have perm : es ~ (e :: ys) ++ xs := by rw [split]; exact perm_append_comm
  have route := r.route
  rw [split] at route
  have he : e ∈ es := by rw [split]; simp
  have pre : post e.src.vertex = false := by
    cases hp : post e.src.vertex with
    | false => rfl
    | true => exact False.elim (ne (by simp [original, (r.facts ok he).plainLink hp]))
  have good : ((((e :: ys) ++ xs).flatMap original).take 4).Nodup := by
    rwa [flatMap_append, left, right]
  have long : 5 ≤ (((e :: ys) ++ xs).flatMap original).length := by
    rwa [← (perm.flatMap_right original).length_eq]
  have setup : Setup .rim post G d ((e :: ys) ++ xs) e.src :=
    ⟨rotate_route route, fun x mx => all x (perm.symm.subset mx),
      root_mem (all e he) pre rfl, good, rim_finish long⟩
  rw [split, ← rotate_cost]
  exact setup.bound (by simp [modes]) ok

end Negami.Words.Ordinary
