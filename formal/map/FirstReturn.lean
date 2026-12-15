import Partition

/-!
Suppress the dummy occurrences in a rotation.  This is needed at the
interior of a triangle strip and between successive tips of a claw or
a square. A run comprises its first (visible) port and its following
dummy occurrences, up to but excluding the next visible port.
-/

namespace Negami.Compression

open List Weights Physical Words

structure Tour (A : Type) where
  rot : A → A
  live : A → Bool
  base : A → Item

namespace Tour

variable {A D : Type} (T : Tour A)

/-- One visible step in the condensed rotation. -/
structure Hop (a : A) (ds : List A) (b : A) : Prop where
  start : T.live a = true
  stop : T.live b = true
  hidden : ∀ x ∈ ds, T.live x = false
  path : Chain T.rot a (a :: ds) b

noncomputable def run (a : A) : List A × A := by
  classical
  exact if h : ∃ t : List A × A, T.Hop a t.1 t.2 then Classical.choose h else ([],a)

noncomputable def next (a : A) := (T.run a).2
noncomputable def chunk (a : A) := a :: (T.run a).1

def withGap (a : A) (ds : List A) : Item :=
  { T.base a with gap := (a :: ds).flatMap fun x => (T.base x).gap }

noncomputable def item (a : A) := T.withGap a (T.run a).1

variable {T} {a b c : A} {ds es xs : List A}

theorem Hop.eq (h : T.Hop a ds b) (k : T.Hop a es c) : ds = es ∧ b = c := by
  have aux {v : List A} {x y : A} (p : Chain T.rot x v y)
      (ok : T.live x = true) (bad : ∀ z ∈ v, T.live z = false) : v = [] ∧ x = y := by
    cases p with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp [ok] at bad
  rcases chain_prefix h.path k.path with ⟨v,hv,p⟩ | ⟨v,hv,p⟩
  · simp only [cons_append,cons.injEq,true_and] at hv
    obtain ⟨rfl,rfl⟩ := aux p h.stop (fun z hz => k.hidden _ (hv ▸ mem_append_right ds hz))
    simp [hv]
  · simp only [cons_append,cons.injEq,true_and] at hv
    obtain ⟨rfl,rfl⟩ := aux p k.stop (fun z hz => h.hidden _ (hv ▸ mem_append_right es hz))
    simp [hv]

theorem Hop.run_eq (h : T.Hop a ds b) : T.run a = (ds,b) := by
  have ex : ∃ t : List A × A, T.Hop a t.1 t.2 := ⟨(ds,b),h⟩
  rw [run, dite_eq_left ex]
  obtain ⟨e₁,e₂⟩ := (Classical.choose_spec ex).eq h
  exact Prod.ext e₁ e₂

theorem Hop.chunk_eq (h : T.Hop a ds b) : T.chunk a = a :: ds := by
  rw [chunk, h.run_eq]

theorem Hop.next_eq (h : T.Hop a ds b) : T.next a = b := by
  rw [next, h.run_eq]

theorem Hop.item_eq (h : T.Hop a ds b) : T.item a = T.withGap a ds := by
  rw [item,h.run_eq]

theorem here (sa : T.live a = true) (sb : T.live b = true) (e : T.rot a = b) :
    T.Hop a [] b := by
  exact ⟨sa,sb,by simp,.cons (e ▸ Chain.nil _)⟩

theorem compact_path (ch : Chain T.rot a xs b)
    (ha : T.live a = true) (hb : T.live b = true) :
    Chain T.next a (xs.filter T.live) b ∧
    (xs.filter T.live).flatMap T.chunk = xs ∧
    ∀ p ∈ xs.filter T.live, T.Hop p (T.run p).1 (T.next p) := by
  suffices aux : ∀ ys x, Chain T.rot x ys b → ∃ ds z,
      Chain T.rot x ds z ∧ (∀ y ∈ ds, T.live y = false) ∧
      T.live z = true ∧ Chain T.next z (ys.filter T.live) b ∧
      ds ++ (ys.filter T.live).flatMap T.chunk = ys ∧
      ∀ p ∈ ys.filter T.live, T.Hop p (T.run p).1 (T.next p) by
    obtain ⟨ds,z,path,hidden,_,next,split,e⟩ := aux xs a ch
    cases path with
    | nil => exact ⟨next,split,e⟩
    | cons =>
      have f := hidden _ mem_cons_self
      rw [ha] at f
      contradiction
  intro ys x chain
  clear ch
  induction chain with
  | nil => exact ⟨[],_,.nil _,by simp,hb,.nil _,rfl,by simp⟩
  | @cons x y ys tail ih =>
    obtain ⟨ds,z,path,hidden,stop,next,split,e⟩ := ih hb
    cases live : T.live x with
    | false =>
      simp only [filter_cons,live,Bool.false_eq_true,↓reduceIte]
      refine ⟨x :: ds,z,.cons path,?_,stop,next,congrArg (x :: ·) split,e⟩
      intro p hp
      rcases mem_cons.mp hp with rfl | h
      · exact live
      · exact hidden _ h
    | true =>
      have h : T.Hop x ds z := ⟨live,stop,hidden,.cons path⟩
      simp only [filter_cons,live,↓reduceIte]
      refine ⟨[],x,.nil _,by simp,live,.cons ?_,?_,?_⟩
      · rwa [h.next_eq]
      · rw [nil_append,flatMap_cons,h.chunk_eq,cons_append,split]
      · intro p hp
        rcases mem_cons.mp hp with rfl | hp
        · rw [h.next_eq,h.run_eq]
          exact h
        · exact e _ hp

theorem compact_cycle (h : Cycle T.rot xs) (ne : xs.filter T.live ≠ []) :
    Cycle T.next (xs.filter T.live) ∧ (xs.filter T.live).flatMap T.chunk ~ xs ∧
    ∀ p ∈ xs.filter T.live, T.Hop p (T.run p).1 (T.next p) := by
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ ne
  obtain ⟨m,on⟩ := mem_filter.mp ha
  obtain ⟨v,t,ch⟩ := rotate_to h m
  have ⟨path,split,hops⟩ := compact_path (T := T) ch on on
  have p := t.filter T.live
  exact ⟨cycle_turn ⟨fun e => by simp [on] at e, a, path⟩ p.symm,
    (p.perm.flatMap_right _).trans ((Perm.of_eq split).trans t.perm.symm),
    fun _ hm => hops _ (p.perm.subset hm)⟩

/-- Reversing a link has no effect at a dummy point. -/
theorem Hop.across {mate : A → A} (h : T.Hop a ds b)
    (fix : ∀ x ∈ ds, mate x = x) :
    Chain (mate ∘ T.rot) a (a :: ds) (mate b) := by
  have aux {x : A} {dd : List A} (g : Chain T.rot x dd b) (fix : ∀ y ∈ dd, mate y = y) :
      Chain (mate ∘ T.rot) (mate x) dd (mate b) := by
    clear h
    induction g with
    | nil => exact .nil _
    | cons tail ih =>
      rw [fix _ mem_cons_self]
      exact .cons (ih (fun _ hy => fix _ (mem_cons_of_mem _ hy)))
  cases h.path with
  | cons tail => exact .cons (aux tail fix)

theorem Hop.emit {letters : A → List D} {tag : D → Letter × Bool}
    (h : T.Hop a ds b)
    (bare : ∀ x ∈ ds, (T.base x).port = .l)
    (one : ∀ x ∈ a :: ds, (letters x).map tag = emitted (T.base x) (T.base (T.rot x))) :
    ((a :: ds).flatMap letters).map tag = emitted (T.withGap a ds) (T.item b) := by
  have path := h.path
  clear h
  induction ds generalizing a with
  | nil =>
    cases path with
    | cons tail =>
      cases tail
      rw [flatMap_cons,flatMap_nil,append_nil,one _ mem_cons_self]
      simp only [item,withGap,emitted,flatMap_cons,flatMap_nil,append_nil]
  | cons x ds ih =>
    cases path with
    | cons tail =>
      have e := chain_head tail
      have g := ih (a := x) (fun _ h => bare _ (mem_cons_of_mem _ h))
        (fun _ h => one _ (mem_cons_of_mem _ h)) (e ▸ tail)
      rw [flatMap_cons,map_append,one _ mem_cons_self,e,g]
      simp [emitted,withGap,bare _ mem_cons_self]

end Tour

end Negami.Compression
