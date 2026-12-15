import Shading

/-!
Occurrences in the compressed map before suppression.  A retained
occurrence names the ordinary sector just after its port. A patch
occurrence names the first ray of a maximal run of shaded sectors.
Both descriptions distinguish occurrences even at an identified site.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

inductive Slot (D : Type)
  | v (d : D)
  | p (x : D)
  deriving DecidableEq

variable {D : Type} (H : Peripheral D)

noncomputable section

/-- A retained vertex is incident to at most one shaded sector. -/
def keep (d : D) : Bool :=
  !(H.dark d || (H.dark (H.r d) && H.dark (H.s d)) ||
    (H.dark (H.r (H.r d)) && (H.dark (H.r d) || H.dark (H.s d))))

def begins (x : D) : Bool := H.dark x && !H.dark (H.s x)

def own (d : D) : List (Slot D) :=
  (if H.keep d then [.v d] else []) ++ (if H.begins (H.r d) then [.p (H.r d)] else [])

def slots := H.M.ports.flatMap H.own

def owner : Slot D → D
  | .v d => d
  | .p x => H.s x

/-- Last ray in the same block as x. -/
def finish (x : D) :=
  if H.dark (H.r x) then
    if H.dark (H.r (H.r x)) then H.s x else H.r (H.r x)
  else H.r x

/-- First ray in the same block as the terminal ray d. -/
def first (d : D) :=
  if H.dark (H.r (H.r d)) then
    if H.dark (H.r d) then H.r d else H.r (H.r d)
  else H.s d

def exposed (x : D) := H.first (H.m x)

def rotate : Slot D → Slot D
  | .v d => .v (if H.dark (H.r d) then H.r (H.r d) else H.r d)
  | .p x => .p (H.exposed x)

def reverse : Slot D → Slot D
  | .v d => .v (if H.dark (H.s d) then H.r (H.r d) else H.s d)
  | .p x => .p (H.m (H.finish x))

def enter (d : D) : Slot D :=
  if H.dark (H.r d) && H.dark (H.r (H.r d)) then .p (H.r d) else .v d

def cross : Slot D → Slot D
  | .v d => if H.dark (H.s d) then .p (H.s d) else H.enter (H.m d)
  | .p x =>
    if H.dark (H.r x) then
      if H.dark (H.r (H.r x)) then .p x else H.enter (H.m (H.s x))
    else
      if H.dark (H.r (H.r x)) then .p (H.r (H.r x)) else .v (H.r x)

def showSlot : Slot D → Bool
  | .v _ => true
  | .p x => !(H.dark (H.r x) && H.dark (H.r (H.r x)))

def style (x : D) : Fin 3 :=
  if H.dark (H.r (H.r x)) then (if H.mark (H.r x) then 2 else 1) else 0

def base : Slot D → Item
  | .v d =>
    if H.dark (H.s d) then pair (H.label d) (H.nbr (H.s d)) (H.nbr d) (H.mark d)
    else single (H.label d) (H.nbr d) (H.mark d)
  | .p x =>
    if H.dark (H.r x) then
      if H.dark (H.r (H.r x)) then ⟨.l,H.label x,false,[],[(H.label x,true)]⟩
      else shoulder (H.label x) (H.nbr x) (H.nbr (H.r x)) (H.nbr (H.r (H.r x)))
        (H.mark (H.r (H.r x)))
    else tip (H.label x) (H.nbr x) (H.nbr (H.r x)) (H.style x)

def start : Slot D → D
  | .v d => d
  | .p x => if H.dark (H.r x) then H.s x else H.m x

def arrive : Slot D → D
  | .v d => if H.dark (H.s d) then H.m (H.s d) else H.m d
  | .p x => H.finish x

def pre : Slot D → List D
  | .v d => [d]
  | .p x => if H.dark (H.r x) then [H.s x] else []

def post : Slot D → List D
  | .v _ => []
  | .p x =>
    if H.dark (H.r x) then
      if H.dark (H.r (H.r x)) then [] else [H.r (H.r x)]
    else
      if H.dark (H.r (H.r x)) then [H.r x] else []

def segment (a : Slot D) := H.pre a ++ H.post (H.rotate a)

/-- Units scaled by six. A degree-three node contributes six, a
degree-four node twelve.  The central square uses four extra units. -/
def unit : Slot D → Int
  | .v d => if H.dark (H.s d) || H.dark (H.r d) || H.dark (H.r (H.r d)) then 2 else 3
  | .p x =>
    if H.dark (H.r x) then
      if H.dark (H.r (H.r x)) then (if H.quad (H.r x) then 1 else 0) else 4
    else 2

def tour : Tour (Slot D) := ⟨H.rotate,H.showSlot,H.base⟩
def rawMap : Raw (Slot D) D := ⟨H.tour,H.slots,H.cross,H.unit,H.start,H.segment⟩

end

theorem owned (d : D) (a : Slot D) (h : a ∈ H.own d) : H.owner a = d := by
  rw [own,mem_append] at h
  rcases h with h|h <;> split at h
  · rw [mem_singleton] at h
    exact h ▸ rfl
  · contradiction
  · rw [mem_singleton] at h
    rw [h,owner,H.sr]
  · contradiction

theorem own_nd (d : D) : (H.own d).Nodup := by
  unfold own
  split <;> split <;> simp

theorem slots_nd : H.slots.Nodup := by
  have aux (xs : List D) (nd : xs.Nodup) : (xs.flatMap H.own).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [flatMap_cons,nodup_append]
      rw [nodup_cons] at nd
      refine ⟨H.own_nd _, ih nd.2,?_⟩
      intro a ha b hb e
      obtain ⟨y,hy,my⟩ := mem_flatMap.mp hb
      have eq := (H.owned x a ha).symm.trans ((congrArg H.owner e).trans (H.owned y b my))
      exact nd.1 (eq ▸ hy)
  exact aux _ H.M.once

@[simp] theorem kept_mem (d : D) : Slot.v d ∈ H.slots ↔ H.keep d = true := by
  constructor
  · intro h
    obtain ⟨y,_,hy⟩ := mem_flatMap.mp h
    have e := H.owned _ _ hy
    change d = y at e
    subst y
    unfold own at hy
    split at hy
    · assumption
    split at hy <;> simp at hy
  · intro h
    exact mem_flatMap.mpr ⟨d,H.M.covers _,by simp [own,h]⟩

@[simp] theorem patch_mem (x : D) : Slot.p x ∈ H.slots ↔ H.begins x = true := by
  constructor
  · intro h
    obtain ⟨y,_,hy⟩ := mem_flatMap.mp h
    have e := H.owned _ _ hy
    change H.s x = y at e
    subst y
    rw [own,H.rs] at hy
    split at hy <;> split at hy <;> simp_all
  · intro h
    exact mem_flatMap.mpr ⟨H.s x,H.M.covers _,by simp [own,h]⟩

theorem keep_data {d : D} (h : H.keep d = true) :
    H.dark d = false ∧
    (H.dark (H.r d) = false ∨ H.dark (H.s d) = false) ∧
    (H.dark (H.r (H.r d)) = false ∨
      (H.dark (H.r d) = false ∧ H.dark (H.s d) = false)) := by
  simp only [keep,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem began {x : D} (h : H.begins x = true) :
    H.dark x = true ∧ H.dark (H.s x) = false := by simpa [begins] using h

theorem end_data {x : D} (h : H.begins x = true) :
    H.dark (H.finish x) = false ∧ H.dark (H.s (H.finish x)) = true ∧
    H.first (H.finish x) = x := by
  obtain ⟨a,b⟩ := H.began h
  cases c : H.dark (H.r x) <;> cases d : H.dark (H.r (H.r x)) <;>
    simp [finish,first,H.rrr,a,b,c,d]

theorem first_data {d : D} (a : H.dark d = false) (b : H.dark (H.s d) = true) :
    H.begins (H.first d) = true ∧ H.finish (H.first d) = d := by
  cases c : H.dark (H.r d) <;> cases e : H.dark (H.r (H.r d)) <;>
    simp [first,finish,begins,H.rrr,a,b,c,e]

theorem patch_triangle {x : D} (h : H.begins x = true) : H.tri x = true :=
  H.tri_of_left (H.began h).1 (H.began h).2

theorem exposed_data {x : D} (h : H.begins x = true) :
    H.begins (H.exposed x) = true ∧ H.finish (H.exposed x) = H.m x := by
  have ⟨a,b⟩ := H.began h
  exact H.first_data (by simpa using (H.dark_f (H.s x)).trans b)
    (by simpa using (H.dark_f (H.s (H.m x))).symm.trans (by simpa using a))

end Negami.Peripheral
