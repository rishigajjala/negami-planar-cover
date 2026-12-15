import FastBuild

/-!
# Soundness for all six Boolean tests

The shared catalog checks can be performed once per corner variant.
Prices are still checked separately at every pair of colors.
-/

namespace Negami.Weights.Fast

open Words

def localCheck (T : Catalog) (B : Table) : Bool :=
  T.roots.all fun i => (T.entries i).all fun z =>
    let e := sample false (cornerData T i z)
    Bridge.table Prod.snd [e] && Ordinary.extraChecks Prod.snd [e] &&
    (B.row T i).all fun xy => decide (Search.paper.gamma ≤ (B.alpha xy.1 xy.2 z : Int))

structure Ready (G : Weights.Graph) : Prop where
  table : Bridge.table Prod.snd G = true
  extra : Ordinary.extraChecks Prod.snd G = true
  priced : Search.priceCheck Search.paper Prod.snd (G.map (Search.Edge.reduce (fun _ => 0))) = true

variable {I : Codes} {G : Weights.Graph} {T : Catalog} {B : Table} {slots : Nat}

private theorem combine_entries (h : ∀ e ∈ G, Ready [e]) : Ready G := by
  constructor
  · apply List.all_eq_true.mpr
    intro e he
    simpa only [Bridge.table, List.all_cons, List.all_nil, Bool.and_true] using (h e he).table
  · apply List.all_eq_true.mpr
    intro e he
    simpa only [Ordinary.extraChecks, List.all_cons, List.all_nil, Bool.and_true]
      using (h e he).extra
  · apply Search.priceCheck_iff.mpr
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact Search.priceCheck_iff.mp (h e he).priced _ List.mem_cons_self

private theorem crossing (T : Catalog) (B : Table) (L : Link) (x y : Nat) :
    Ready [B.sideEdge T L x y] := by
  refine ⟨rfl, rfl, Search.priceCheck_iff.mpr ?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨Int.le_refl _, Or.inr ⟨rfl, rfl, ?_⟩⟩
  change 0 ≤ (B.fee L x y : Int) + 0 - 0
  omega

theorem ready (success : localCheck T B = true) : Ready (B.graph T) := by
  apply combine_entries
  intro e he
  rcases List.mem_append.mp he with a | b
  · obtain ⟨i, hi, xy, pair, z, hz, rfl⟩ := angle_source a
    have h := List.all_eq_true.mp (List.all_eq_true.mp success i hi) z hz
    simp only [Bool.and_eq_true] at h
    have floor := of_decide_eq_true (List.all_eq_true.mp h.2 xy pair)
    refine ⟨h.1.1, h.1.2, Search.priceCheck_iff.mpr ?_⟩
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    refine ⟨Int.le_refl _, Or.inl ⟨rfl, rfl, ?_⟩⟩
    change Search.paper.gamma ≤ (B.alpha xy.1 xy.2 z : Int) + 0 - 0
    simpa using floor
  · obtain ⟨L, _, y, _, w, _, rfl⟩ := side_source b
    exact crossing T B L y w

def audit (I : Codes) (slots : Nat) (T : Catalog) (B : Table) : Bool :=
  localCheck T B &&
  (Ordinary.modes.all fun m => mode I slots T B (.plain m)) &&
  mode I slots T B .many

theorem faceCheck_of_modes (ok : I.Valid) (entries : localCheck T B = true)
    (ordinary : ∀ m ∈ Ordinary.modes, mode I slots T B (.plain m) = true)
    (many : mode I slots T B .many = true) : B.faceCheck T = true := by
  have setup := ready entries
  have direct := Bridge.direct_iff.mpr ⟨setup.priced, many_mode ok many⟩
  apply Ordinary.allChecks_iff.mpr
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨setup.table, direct⟩,
    setup.table, setup.extra, setup.priced, ?_⟩
  apply List.all_eq_true.mpr
  intro m hm
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun h =>
    plain_mode ok (ordinary m hm) ((Ordinary.search_iff setup.priced).mp h))

theorem audit_sound (ok : I.Valid) (success : audit I slots T B = true) :
    B.faceCheck T = true := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true] at success
  exact faceCheck_of_modes ok success.1.1 success.1.2 success.2

end Negami.Weights.Fast
