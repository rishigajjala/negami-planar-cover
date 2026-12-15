import MatchDisk

/-!
Every allowed node disk admits a circuit of rooted types and frames.
The finite strip test only goes through nineteen triangles. Its checks
in lengths 14 to 19 include the mark identity for one further period.
-/
namespace Negami.Physical

open Words Weights Concrete List

instance (x a b c d : Letter) : Decidable (Four x a b c d) := by
  unfold Four
  infer_instance

instance (a b c d : Letter) (j : Fin 3) : Decidable (separated a b c d j) :=
  match j with
  | 0 => inferInstanceAs (Decidable (axis a ≠ axis b))
  | 1 => inferInstanceAs (Decidable (axis b ≠ axis c))
  | 2 => inferInstanceAs (Decidable (axis c ≠ axis d))

abbrev Test := Bool → Nat → Disk → Bool

abbrev LocalCases (f : Test) :=
  (∀ x a b c d : Letter, Four x a b c d →
    f false 0 (kept4 x a b c d) = true ∧
    ∀ j : Fin 3, separated a b c d j → f false 0 (kept3 x a b c d j) = true) ∧
  (∀ a b c : Letter, triple a b c → ∀ i j k : Fin 3,
    f false 0 (triangle a b c i j k) = true ∧
    f false 0 (claw a b c (flip b) (flip c) (flip a) i j k) = true ∧
    ∀ l : Fin 3, f false 0 (square a b (flip a) (flip b) c (flip c) c (flip c) i j k l) = true)

abbrev StripCases (f : Test) :=
  ∀ m : Fin 20, 2 ≤ m.val → ∀ rev : Bool, ∀ l r : Fin 3, ∀ s t : Bool,
    ∀ p ∈ frames, f (decide (14 ≤ m.val)) ((m.val-8)/2)
      (strip m.val rev l r s t p) = true

def localCases (f : Test) := decide (LocalCases f)
def stripCases (f : Test) := decide (StripCases f)

theorem localCases_ok (f : Test) : localCases f = true → LocalCases f := by
  unfold localCases
  exact @of_decide_eq_true (LocalCases f) _

theorem stripCases_ok (f : Test) : stripCases f = true → StripCases f := by
  unfold stripCases
  exact @of_decide_eq_true (StripCases f) _

def localComplete := localCases accepts
def stripComplete := stripCases accepts

end Negami.Physical
