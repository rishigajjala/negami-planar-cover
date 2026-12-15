import SearchLayers
import SearchMemo

/-!
# Complete searches on reduced, masked graphs

The two functions below assemble the initial pruning, endpoint bisection and
leaf traversals. The theorems relate their Boolean answers to unpruned walks
of arbitrary length. Distances are proposed by any solver and checked locally.
A violation in the last mode includes an arbitrary predicate on the full trail.
-/

namespace Negami.Search

variable {V P L : Type} {k : Scale} {F : Frames P L} {post : V → Bool}
  {R : Roots V} {G C es fs : Edges V L} {s t : V} {pass : Trail P L → Bool}

def OrdinaryWitness (k : Scale) (F : Frames P L) (R : Roots V) (G : Edges V L) : Prop :=
  ∃ s t es, (s, t) ∈ R ∧ Walk G s t es ∧ cost es < k.cap ∧
    F.finish F.identity (labels es) = F.identity

def ManyWitness (k : Scale) (F : Frames P L) (pass : Trail P L → Bool)
    (G C : Edges V L) : Prop :=
  ∃ s t es fs, Segment G C s t es ∧ Segment G C t s fs ∧ cost (es ++ fs) < k.cap ∧
    F.finish F.identity (labels (es ++ fs)) = F.identity ∧
    pass (F.read F.identity (labels (es ++ fs))) = true

variable [DecidableEq V] [DecidableEq P]

/-- Modes with zero or one apex. A true result means that a counterexample
was detected. The two endpoints in each pair differ in their mask. -/
def ordinary (k : Scale) (F : Frames P L) (solve : Solver V L) (R : Roots V)
    (G : Edges V L) : Bool :=
  let d := (solve R G).checked R G
  let live := d.initial k G
  let roots := endpoints live R
  divide k solve (Memo.leaf k F) roots.length roots live

theorem ordinary_complete (solve : Solver V L) (ok : Prices k post G)
    (hr : (s, t) ∈ R) (w : Walk G s t es) (hne : es ≠ [])
    (low : cost es < k.cap) (id : F.finish F.identity (labels es) = F.identity) :
    ordinary k F solve R G = true := by
  let d := (solve R G).checked R G
  have valid : d.Valid R G := Dists.checked_valid _ _ ok
  have seed : d.f s ≤ 0 ∧ d.b t ≤ 0 := valid.seed _ hr
  have kept := w.initial valid.toOnEdges ok (by omega)
  exact divide_complete _ _ ok hne low
    (fun A b sub kept' back => Memo.leaf_complete (ok.mono sub) back kept' low id)
    (Nat.le_refl _) (fun _ ha => (List.mem_filter.mp ha).1) (kept.endpoints hne hr) kept

theorem ordinary_sound {solve : Solver V L} (ok : Prices k post G)
    (hit : ordinary k F solve R G = true) : OrdinaryWitness k F R G := by
  let d := (solve R G).checked R G
  have sub : ∀ a ∈ d.initial k G, a ∈ G := fun _ ha => (List.mem_filter.mp ha).1
  obtain ⟨s, t, hr, A, b, inc, back, out⟩ := divide_sound (ok.mono sub) hit
  obtain ⟨es, w, low, id⟩ := Memo.leaf_sound back out
  exact ⟨s, t, es, (List.mem_filter.mp hr).1, w.mono (fun a ha => sub a (inc a ha)), low, id⟩

/-- Empty and full masks differ, so a witness in these modes is nonempty. -/
theorem ordinary_iff (solve : Solver V L) (ok : Prices k post G)
    (sep : ∀ r ∈ R, r.1 ≠ r.2) :
    ordinary k F solve R G = true ↔ OrdinaryWitness k F R G := by
  refine ⟨ordinary_sound ok, ?_⟩
  rintro ⟨s, t, es, hr, w, low, id⟩
  apply ordinary_complete solve ok hr w _ low id
  intro he
  subst es
  exact sep _ hr w.nil_eq

/-- Mode with at least two apexes. The acyclic layer changes represent the
two prescribed closing steps. There is no memoization in this search. -/
def many (k : Scale) (F : Frames P L) (pass : Trail P L → Bool)
    (solve : Solver (Layered V) L) (dist : Halves V) (G C : Edges V L) : Bool :=
  let h := dist.checked G C
  let kept := h.final.initial k G
  let cl := h.closes k C
  let R := Layer.roots cl
  divide k solve (Trace.leaf k F pass) R.length R (Layer.graph kept cl)

theorem many_complete (solve : Solver (Layered V) L) (dist : Halves V)
    (ok : Prices k post G) (cl : Prices k post C)
    (w : Segment G C s t es) (ret : Segment G C t s fs)
    (low : cost (es ++ fs) < k.cap)
    (id : F.finish F.identity (labels (es ++ fs)) = F.identity)
    (good : pass (F.read F.identity (labels (es ++ fs))) = true) :
    many k F pass solve dist G C = true := by
  let h := dist.checked G C
  have v : h.Valid G C := dist.checked_valid ok cl
  have ws := w.prune ret v ok (by rw [cost_append] at low; exact low)
  have rs := ret.prune w v ok (by rw [cost_append] at low; omega)
  obtain ⟨hr, xs, walk, eqC, eqL, hne⟩ := Layer.lift_pair ws rs
  have p : Prices k (fun x => post x.1)
      (Layer.graph (h.final.initial k G) (h.closes k C)) :=
    Layer.prices (ok.mono (fun _ ha => (List.mem_filter.mp ha).1))
      (cl.mono (fun _ ha => (List.mem_filter.mp ha).1))
  rw [← eqC] at low
  rw [← eqL] at id good
  exact divide_complete _ _ p hne low
    (fun A b sub walk' back =>
      Trace.leaf_complete (p.mono sub) back (fun a ha => Layer.terminal s a (sub a ha))
        walk' low id good)
    (Nat.le_refl _) (fun _ ha => ha) hr walk

theorem many_sound {solve : Solver (Layered V) L} {dist : Halves V}
    (ok : Prices k post G) (cl : Prices k post C)
    (hit : many k F pass solve dist G C = true) : ManyWitness k F pass G C := by
  let h := dist.checked G C
  let kept := h.final.initial k G
  let ends := h.closes k C
  have so : ∀ a ∈ kept, a ∈ G := fun _ ha => (List.mem_filter.mp ha).1
  have sc : ∀ a ∈ ends, a ∈ C := fun _ ha => (List.mem_filter.mp ha).1
  obtain ⟨x, y, hr, A, b, inc, back, hit'⟩ :=
    divide_sound (Layer.prices (ok.mono so) (cl.mono sc)) hit
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp hr)
  cases eq
  obtain ⟨as, walk, low, id, good⟩ := Trace.sound back k.cap_pos hit'
  obtain ⟨t, es, fs, ew, fw, eqC, eqL⟩ := Layer.project (walk.mono inc) rfl
  exact ⟨a.dst, t, es, fs, ew.mono so sc, fw.mono so sc, by simpa [eqC] using low,
    by rw [← eqL]; exact id, by rw [← eqL]; exact good⟩

theorem many_iff (solve : Solver (Layered V) L) (dist : Halves V)
    (ok : Prices k post G) (cl : Prices k post C) :
    many k F pass solve dist G C = true ↔ ManyWitness k F pass G C := by
  refine ⟨many_sound ok cl, ?_⟩
  rintro ⟨_, _, _, _, w, r, low, id, good⟩
  exact many_complete solve dist ok cl w r low id good

end Negami.Search
