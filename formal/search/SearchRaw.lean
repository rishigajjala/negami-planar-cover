import SearchRun

/-!
# Transferring the search result back to signed prices

Reweighting can be inverted on any path. In the first five modes the two
members of each endpoint pair project to the same token vertex. In the last
mode the two segments together are already a closed walk on masked vertices.
The output of the search therefore concerns the original prices.
-/

namespace Negami.Search

variable {V U P L M : Type} {k : Scale} {F : Frames P L} {post : V → Bool}
  {R : Roots V} {G C es fs : Edges V L} {s t : V} {pass : Trail P L → Bool}
  {p : V → Int}

@[simp] theorem Edge.inverse_reduce (a : Edge V L) (p : V → Int) :
    (a.reduce p).reduce (fun x => -p x) = a := by
  cases a
  simp [Edge.reduce]
  omega

theorem undo_mem {a : Edge V L}
    (ha : a ∈ (G.map (Edge.reduce p)).map (Edge.reduce (fun x => -p x))) : a ∈ G := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
  simpa using he

theorem Walk.undo (w : Walk (G.map (Edge.reduce p)) s t es) :
    Walk G s t (es.map (Edge.reduce (fun x => -p x))) :=
  (w.reduce (fun x => -p x)).mono (fun _ ha => undo_mem ha)

theorem Segment.undo (w : Segment (G.map (Edge.reduce p)) (C.map (Edge.reduce p)) s t es) :
    Segment G C s t (es.map (Edge.reduce (fun x => -p x))) :=
  (w.reduce (fun x => -p x)).mono (fun _ ha => undo_mem ha) (fun _ ha => undo_mem ha)

theorem OrdinaryWitness.change (w : OrdinaryWitness k F R G)
    (same : ∀ r ∈ R, p r.1 = p r.2) : OrdinaryWitness k F R (G.map (Edge.reduce p)) := by
  obtain ⟨s,t,es,hr,path,low,id⟩ := w
  have eq : p s = p t := same _ hr
  exact ⟨s, t, _, hr, path.reduce p, by rw [path.telescope]; omega, by simpa using id⟩

theorem OrdinaryWitness.recover (w : OrdinaryWitness k F R (G.map (Edge.reduce p)))
    (same : ∀ r ∈ R, p r.1 = p r.2) : OrdinaryWitness k F R G := by
  obtain ⟨s,t,es,hr,path,low,id⟩ := w
  have eq : p s = p t := same _ hr
  exact ⟨s, t, _, hr, path.undo, by rw [path.telescope]; omega, by simpa using id⟩

theorem ManyWitness.change (w : ManyWitness k F pass G C) (p : V → Int) :
    ManyWitness k F pass (G.map (Edge.reduce p)) (C.map (Edge.reduce p)) := by
  obtain ⟨s,t,es,fs,first,last,low,id,good⟩ := w
  rw [cost_append] at low
  refine ⟨s, t, _, _, first.reduce p, last.reduce p, ?_, ?_, ?_⟩
  · rw [cost_append, first.telescope, last.telescope]
    omega
  · simpa using id
  · simpa using good

theorem ManyWitness.recover
    (w : ManyWitness k F pass (G.map (Edge.reduce p)) (C.map (Edge.reduce p))) :
    ManyWitness k F pass G C := by
  obtain ⟨s,t,es,fs,first,last,low,id,good⟩ := w
  rw [cost_append] at low
  refine ⟨s, t, _, _, first.undo, last.undo, ?_, ?_, ?_⟩
  · rw [cost_append, first.telescope, last.telescope]
    omega
  · simpa using id
  · simpa using good

/-- A finite check of all reduced-price inequalities, independent of the
method used to discover the potential. -/
def priceCheck (k : Scale) (post : V → Bool) (G : Edges V L) : Bool :=
  G.all fun a => decide
    (a.lower ≤ a.price ∧
     ((post a.src = false ∧ post a.dst = true ∧ k.gamma ≤ a.lower) ∨
      (post a.src = true ∧ post a.dst = false ∧ 0 ≤ a.lower)))

theorem priceCheck_iff : priceCheck k post G = true ↔ Prices k post G := by
  simp only [priceCheck, List.all_eq_true, decide_eq_true_eq, Prices, Priced]

/-- Every mask-refined step has an underlying bundle with the same endpoints
after projection and a lower price no larger than its own lower price. -/
def FromBundles (π : V → U) (G : Edges V L) (W : Edges U M) : Prop :=
  ∀ a ∈ G, a.lower ≤ a.price ∧ ∃ e ∈ W,
    π a.src = e.src ∧ π a.dst = e.dst ∧ e.lower ≤ a.lower

theorem FromBundles.prices {π : V → U} {W : Edges U M} {q : U → Int} {side : U → Bool}
    (origin : FromBundles π G W) (ok : Prices k side (W.map (Edge.reduce q))) :
    Prices k (fun x => side (π x)) (G.map (Edge.reduce (fun x => q (π x)))) := by
  intro a ha
  obtain ⟨a, inG, rfl⟩ := List.mem_map.mp ha
  obtain ⟨le, e, he, src, dst, lower⟩ := origin a inG
  have v := ok (e.reduce q) (List.mem_map.mpr ⟨e, he, rfl⟩)
  simp only [Priced, Edge.reduce, src, dst] at v ⊢
  rcases v.2 with ⟨hs, ht, _⟩ | ⟨hs, ht, _⟩
  · exact ⟨by omega, .inl ⟨hs, ht, by omega⟩⟩
  · exact ⟨by omega, .inr ⟨hs, ht, by omega⟩⟩

variable [DecidableEq V] [DecidableEq P]

theorem ordinary_raw_iff (solve : Solver V L) (p : V → Int)
    (ok : Prices k post (G.map (Edge.reduce p)))
    (sep : ∀ r ∈ R, r.1 ≠ r.2) (same : ∀ r ∈ R, p r.1 = p r.2) :
    ordinary k F solve R (G.map (Edge.reduce p)) = true ↔ OrdinaryWitness k F R G :=
  (ordinary_iff solve ok sep).trans ⟨fun h => h.recover same, fun h => h.change same⟩

theorem many_raw_iff (solve : Solver (Layered V) L) (dist : Halves V) (p : V → Int)
    (ok : Prices k post (G.map (Edge.reduce p)))
    (cl : Prices k post (C.map (Edge.reduce p))) :
    many k F pass solve dist (G.map (Edge.reduce p)) (C.map (Edge.reduce p)) = true ↔
      ManyWitness k F pass G C :=
  (many_iff solve dist ok cl).trans ⟨fun h => h.recover, fun h => h.change p⟩

/-- Face lower bound, given a negative result for any one of the first five
modes. This version requires only the potential equality for the given pair. -/
theorem ordinary_bound {solve : Solver V L}
    (ok : Prices k post (G.map (Edge.reduce p)))
    (safe : ordinary k F solve R (G.map (Edge.reduce p)) = false)
    (hr : (s, t) ∈ R) (same : p s = p t)
    (w : Walk G s t es) (hne : es ≠ [])
    (id : F.finish F.identity (labels es) = F.identity) : k.cap ≤ cost es := by
  by_cases low : cost es < k.cap
  · have hit := ordinary_complete solve ok hr (w.reduce p) (by simpa using hne)
      (by rw [w.telescope]; omega) (F := F) (by simpa using id)
    rw [safe] at hit
    contradiction
  · omega

theorem many_bound {solve : Solver (Layered V) L} {dist : Halves V}
    (ok : Prices k post (G.map (Edge.reduce p)))
    (cl : Prices k post (C.map (Edge.reduce p)))
    (safe : many k F pass solve dist (G.map (Edge.reduce p)) (C.map (Edge.reduce p)) = false)
    (w : Segment G C s t es) (ret : Segment G C t s fs)
    (id : F.finish F.identity (labels (es ++ fs)) = F.identity)
    (good : pass (F.read F.identity (labels (es ++ fs))) = true) :
    k.cap ≤ cost (es ++ fs) := by
  by_cases low : cost (es ++ fs) < k.cap
  · have hit := (many_raw_iff (F := F) (pass := pass) solve dist p ok cl).mpr
      ⟨s,t,es,fs,w,ret,low,id,good⟩
    rw [safe] at hit
    contradiction
  · omega

end Negami.Search
