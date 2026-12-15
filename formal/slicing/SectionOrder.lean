import Sections

/-!
Sweep events are the vertices in increasing horizontal order.
At an event the active darts are ordered by height with ties allowed.
-/

namespace Negami.Graph.SectionDrawing

open List

private theorem distinct {A : Type} (xs : List A) :
    ∃ ys : List A, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,nd,h⟩ := ih
    by_cases m : a ∈ ys
    · refine ⟨ys,nd,?_⟩
      intro b
      rw [mem_cons,← h]
      exact ⟨Or.inr,fun p => p.elim (fun e => e.symm ▸ m) id⟩
    · exact ⟨a :: ys,nodup_cons.mpr ⟨m,nd⟩,fun b => by rw [mem_cons,h,mem_cons]⟩

private theorem sorted {A B : Type} {lt : B → B → Prop}
    (irr : ∀ a, ¬ lt a a) (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (tri : ∀ a b, a = b ∨ lt a b ∨ lt b a) (key : A → B) (xs : List A) :
    ∃ ys : List A, ys.Nodup ∧ (∀ a, a ∈ ys ↔ a ∈ xs) ∧
      ys.Pairwise (fun a b => ¬ lt (key b) (key a)) := by
  classical
  obtain ⟨zs,nd,same⟩ := distinct xs
  let le := fun a b => decide (¬ lt (key b) (key a))
  have step : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_iff]
    intro a b c ab bc ca
    rcases tri (key a) (key b) with eq|h|h
    · exact bc (eq ▸ ca)
    · exact bc (trans _ _ _ ca h)
    · exact ab h
  have comp : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_iff]
    intro a b
    by_cases p : lt (key b) (key a)
    · exact .inr fun q => irr _ (trans _ _ _ p q)
    exact .inl p
  have p := mergeSort_perm zs le
  exact ⟨_,p.symm.nodup nd,fun a => p.mem_iff.trans (same a),
    (pairwise_mergeSort step comp zs).imp (fun h => of_decide_eq_true h)⟩

variable {V Y : Type} {G : Graph V} (S : G.SectionDrawing Y)

/-- Vertices still to be processed. These form an upper set in
the horizontal order. -/
structure Future (xs : List V) : Prop where
  inc : xs.Pairwise S.xlt
  upper : ∀ x ∈ xs, ∀ y, S.xlt x y → y ∈ xs

theorem order : ∃ vs : List V, vs.Nodup ∧ (∀ x, x ∈ vs) ∧ S.Future vs := by
  obtain ⟨vs,nd,h,r⟩ := sorted S.x_irrefl S.x_trans S.x_total id S.xs
  have all (x : V) := (h x).mpr (S.all x)
  refine ⟨vs,nd,all,?_,fun _ _ y _ => all y⟩
  apply (pairwise_and_iff.mpr (And.intro (show vs.Pairwise (· ≠ ·) from nd) r)).imp
  intro a b g
  exact ((S.x_total a b).resolve_left g.1).resolve_right g.2

/-- Weak height order on one section. -/
def Below (x : V) (d e : G.Dart) : Prop := ¬ S.ylt (S.h e x) (S.h d x)

theorem height_order (z : V) (ds : List G.Dart) :
    ∃ us : List G.Dart, us.Nodup ∧ (∀ d, d ∈ us ↔ d ∈ ds) ∧ us.Pairwise (S.Below z) :=
  sorted S.y_irrefl S.y_trans S.y_total (fun d => S.h d z) ds

theorem not_before {a b : V} (h : S.xlt a b) : ¬ S.xlt b a :=
  fun p => S.x_irrefl _ (S.x_trans _ _ _ h p)

theorem y_ne {a b : Y} (h : S.ylt a b) : a ≠ b :=
  fun e => S.y_irrefl _ (e ▸ h)

theorem lt_of_below {a b : Y} (h : ¬ S.ylt b a) (ne : a ≠ b) : S.ylt a b :=
  ((S.y_total a b).resolve_left ne).resolve_right h

variable {S} {x z : V} {xs : List V}

theorem Future.first (p : S.Future (x :: xs)) {y : V} (m : y ∈ xs) : S.xlt x y :=
  (pairwise_cons.mp p.inc).1 y m

theorem Future.new (p : S.Future (x :: xs)) : x ∉ xs :=
  fun m => S.x_irrefl _ (p.first m)

theorem Future.tail (p : S.Future (x :: xs)) : S.Future xs := by
  refine ⟨(pairwise_cons.mp p.inc).2,?_⟩
  intro y m z h
  rcases mem_cons.mp (p.upper y (mem_cons_of_mem _ m) z h) with rfl|m
  · exact (S.not_before (p.first m) h).elim
  exact m

theorem Future.earlier (p : S.Future (x :: xs)) {y : V} (m : y ∉ x :: xs) : S.xlt y x := by
  rcases S.x_total y x with rfl|a|a
  · exact (m mem_cons_self).elim
  · exact a
  · exact (m (p.upper _ mem_cons_self _ a)).elim

theorem Future.started (p : S.Future (x :: xs)) {y : V} (m : y ∉ xs) : ¬ S.xlt x y := by
  intro h
  rcases mem_cons.mp (p.upper _ mem_cons_self _ h) with rfl|a
  · exact S.x_irrefl _ h
  · exact m a

theorem Future.later (p : S.Future (x :: xs)) {y : V} (m : y ∈ x :: xs) : ¬ S.xlt y x := by
  rcases mem_cons.mp m with rfl|a
  · exact S.x_irrefl _
  exact S.not_before (p.first a)

end Negami.Graph.SectionDrawing
