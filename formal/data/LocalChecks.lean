import ConcreteTable

/-!
The finite tables meet the hypotheses for the rotation and link
inequalities. All tests below range over explicit finite lists.
Reverse links are verified on the seven possible port records.
-/
namespace Negami.Concrete

open Words Weights Physical List

abbrev Closed (c : Code → Code → List Frame) :=
  ∀ a b : Code, ∀ g ∈ c a b, g.inv ∈ c b a

abbrev Includes (c : Code → Code → List Frame) (fs : List Frame) :=
  ∀ a b : Code, ∀ f ∈ fs, ∀ g ∈ fs,
    Compatible ((first a).rename f) ((first b).rename g) → f.inv.mul g ∈ c a b

def reverseTest (c : Code → Code → List Frame) := decide (Closed c)

def compatibleTest (c : Code → Code → List Frame) (fs : List Frame) :=
  decide (Includes c fs)

theorem reverseTest_ok (c : Code → Code → List Frame) :
    reverseTest c = true → Closed c := of_decide_eq_true

theorem compatibleTest_ok (c : Code → Code → List Frame) (fs : List Frame) :
    compatibleTest c fs = true → Includes c fs := of_decide_eq_true

def reverseCheck := reverseTest changes
def compatibleCheck := compatibleTest changes frames

theorem linked {a b : Code} {f g : Frame} (ok : compatibleCheck = true)
    (h : Compatible ((first a).rename f) ((first b).rename g)) :
    f.inv.mul g ∈ changes a b :=
  compatibleTest_ok changes frames ok a b f (frames_all f) g (frames_all g) h

theorem reversing (ok : reverseCheck = true) {L : Link} (h : L ∈ T.links) :
    L.rev ∈ T.links := by
  obtain ⟨hi,hj,hg⟩ := link_mem.mp h
  exact link_mem.mpr ⟨hj,hi,reverseTest_ok changes ok _ _ L.change hg⟩

def blockTest (t : Catalog) (b : Table) :=
  (t.roots.flatMap b.blocks == List.range 25069) &&
  (t.roots.flatMap b.starts == List.range 35230)

def rootTest (t : Catalog) (b : Table) := t.roots.all fun i => decide (b.AtRoot t i)

def assignmentTest (t : Catalog) (b : Table) :=
  t.links.all fun L => decide (b.tail L ∈ b.blocks L.src)

def paymentTest (t : Catalog) (b : Table) := t.links.all fun L =>
  (b.endsAt L).all fun x => (b.endsAt L.rev).all fun y =>
    decide (b.fee L x y + b.fee L.rev y x ≤ b.allowance x + b.allowance y)

theorem checked_layout (t : Catalog) (b : Table) (nd : t.roots.Nodup)
    (lr : ∀ L ∈ t.links, L.src ∈ t.roots ∧ L.rev ∈ t.links)
    (bl : blockTest t b = true) (rt : rootTest t b = true)
    (as : assignmentTest t b = true) : b.Layout t := by
  unfold blockTest at bl
  unfold rootTest at rt
  unfold assignmentTest at as
  obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp bl
  have h₁ : t.roots.flatMap b.blocks = range 25069 := eq_of_beq ha
  have h₂ : t.roots.flatMap b.starts = range 35230 := eq_of_beq hb
  refine ⟨nd, ?_, ?_, fun i hi => of_decide_eq_true (all_eq_true.mp rt i hi), ?_⟩
  · rw [h₁]
    exact List.nodup_range
  · rw [h₂]
    exact List.nodup_range
  exact fun L hL => ⟨(lr L hL).1,
    of_decide_eq_true (all_eq_true.mp as L hL), (lr L hL).2⟩

theorem checked_payment (t : Catalog) (b : Table)
    (ok : paymentTest t b = true) : b.Paid t := by
  unfold paymentTest at ok
  intro L hl y hy w hw
  exact of_decide_eq_true
    (all_eq_true.mp (all_eq_true.mp (all_eq_true.mp ok L hl) y hy) w hw)

def blockCheck := blockTest T B
def rootCheck := rootTest T B
def assignmentCheck := assignmentTest T B
def paymentCheck := paymentTest T B

theorem layout_of (rev : reverseCheck = true) (bl : blockCheck = true)
    (rt : rootCheck = true) (as : assignmentCheck = true) : B.Layout T :=
  checked_layout T B (@List.nodup_range rows.size)
    (fun _ h => ⟨(link_mem.mp h).1, reversing rev h⟩) bl rt as

theorem paid_of (ok : paymentCheck = true) : B.Paid T :=
  checked_payment T B ok

end Negami.Concrete
