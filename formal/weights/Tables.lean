import Euler
import AllFaces

/-!
The catalog and the integer tables are separate. Only the catalog is used
in the placement of a rotation system. Each port's list then comes from
its outgoing directed link record. The selector fixes a color at every
port without choosing a starting point on a face or at a node.
-/

namespace Negami.Weights

open List Words

structure Link where
  src : Nat
  dst : Nat
  change : Frame
  deriving DecidableEq

def Link.rev (L : Link) : Link := ⟨L.dst, L.src, L.change.inv⟩

@[simp] theorem Link.rev_rev (L : Link) : L.rev.rev = L := by
  simp [Link.rev]

/-- The marks field, as in Words.Corner, precedes the extra triple
for a bank variant numbered 3, 4 or 5. The word field is needed on
unmarked faces only. All letters are in the first port's frame. -/
structure Catalog where
  roots : List Nat
  next : Nat → Nat
  degree : Nat → Nat
  long : Nat → Bool
  bank : Nat → Bool
  port : Nat → Ordinary.Port
  marks : Nat → Nat → Word
  word : Nat → Nat → Word
  exit : Nat → Nat → Frame
  links : List Link

namespace Catalog

variable (T : Catalog)

/-- The common parameter around a node. -/
def phases (i : Nat) := if T.long i then List.range 6 else [0]

/-- The variants included at a single corner. -/
def entries (i : Nat) := if T.bank i then List.range 6 else [0]

def localZ (i z : Nat) := if T.bank i then z else 0

theorem local_mem {i z : Nat} (h : z ∈ T.phases i) :
    T.localZ i z ∈ T.entries i := by
  unfold phases at h
  unfold localZ entries
  split <;> split at h <;> simp_all

/-- Repeat the successor map exactly n times, listing the sources. -/
def orbit (i : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => i :: orbit (T.next i) n

end Catalog

/-- The identifiers of lists (blocks) and colors are global. Entries
outside the displayed finite domains are irrelevant to validation. -/
structure Table where
  blocks : Nat → List Nat
  colors : Nat → List Nat
  tail : Link → Nat
  pick : Nat → Nat → Nat
  allowance : Nat → Nat
  alpha : Nat → Nat → Nat → Nat
  fee : Link → Nat → Nat → Nat

namespace Table

variable (B : Table) (T : Catalog)

def starts (i : Nat) := (B.blocks i).flatMap B.colors

def endsAt (L : Link) := B.colors (B.tail L)

abbrev AtRoot (i : Nat) : Prop :=
  (T.degree i = 3 ∨ T.degree i = 4) ∧ T.next i ∈ T.roots ∧
  (T.bank i = true → T.long i = true) ∧ B.blocks i ≠ [] ∧
  ∀ u ∈ B.blocks i, B.colors u ≠ [] ∧
    ∀ v ∈ B.blocks (T.next i), B.pick u v ∈ B.colors u

abbrev AtLink (L : Link) : Prop :=
  L.src ∈ T.roots ∧ B.tail L ∈ B.blocks L.src ∧ L.rev ∈ T.links

abbrev Layout : Prop :=
  T.roots.Nodup ∧ (T.roots.flatMap B.blocks).Nodup ∧
  (T.roots.flatMap B.starts).Nodup ∧
  (∀ i ∈ T.roots, B.AtRoot T i) ∧ ∀ L ∈ T.links, B.AtLink T L

def layout : Bool := decide (B.Layout T)

theorem layout_iff : B.layout T = true ↔ B.Layout T := decide_eq_true_iff

theorem atLink {B : Table} {T : Catalog} (valid : B.Layout T) :
    ∀ L ∈ T.links, B.AtLink T L := valid.2.2.2.2

theorem selector {B : Table} {T : Catalog} (valid : B.Layout T) {i u v : Nat}
    (hi : i ∈ T.roots) (hu : u ∈ B.blocks i) (hv : v ∈ B.blocks (T.next i)) :
    B.pick u v ∈ B.colors u := ((valid.2.2.2.1 _ hi).2.2.2.2 _ hu).2 _ hv

/-- All possible pairs for one corner. The second color may be any
member of the next list. -/
def row (i : Nat) : List (Nat × Nat) :=
  (B.blocks i).flatMap fun u =>
    (B.blocks (T.next i)).flatMap fun v =>
      (B.colors v).map fun y => (B.pick u v, y)

theorem in_row {i u v y : Nat} (hu : u ∈ B.blocks i) (hv : v ∈ B.blocks (T.next i))
    (hy : y ∈ B.colors v) : (B.pick u v, y) ∈ B.row T i :=
  mem_flatMap.mpr ⟨u, hu, mem_flatMap.mpr ⟨v, hv, mem_map.mpr ⟨y, hy, rfl⟩⟩⟩

abbrev Paid : Prop :=
  ∀ L ∈ T.links, ∀ y ∈ B.endsAt L, ∀ w ∈ B.endsAt L.rev,
    B.fee L y w + B.fee L.rev w y ≤ B.allowance y + B.allowance w

def linkCheck : Bool := decide (B.Paid T)

theorem linkCheck_iff : B.linkCheck T = true ↔ B.Paid T := decide_eq_true_iff

end Table

variable {P : Type}

/-- Recover the relative frame at a link directly from the endpoint frames. -/
def record (M : Incidence P) (kind : P → Nat) (frame : P → Frame) (a : P) : Link :=
  ⟨kind a, kind (M.mate a), (frame a).inv.mul (frame (M.mate a))⟩

/-- Only rooted types, frames and strip parameters are placed. In
particular the placement has no field for colors or weights. -/
structure Placement (T : Catalog) (M : Incidence P) where
  kind : P → Nat
  frame : P → Frame
  z : P → Nat
  extra : P → Nat
  successor : ∀ a, kind (M.rot a) = T.next (kind a)
  common : ∀ a, z (M.rot a) = z a
  phase : ∀ a, z a ∈ T.phases (kind a)
  degree : ∀ q ∈ M.nodes, ∀ a ∈ q, T.degree (kind a) = q.length
  listed : ∀ a, record M kind frame a ∈ T.links
  exits : ∀ a, T.exit (kind a) (T.localZ (kind a) (z a)) =
    (frame a).inv.mul (frame (M.rot a))
  allowed : ∀ a, extra a ≠ 0 → 3 ≤ T.localZ (kind a) (z a)

namespace Placement

variable {T : Catalog} {M : Incidence P} (R : Placement T M) (B : Table)

def link (a : P) := record M R.kind R.frame a

theorem opposite (a : P) : R.link (M.mate a) = (R.link a).rev := by
  simp [link, record, Link.rev, M.mate_mate, Frame.mul_inverse]

def variant (a : P) := T.localZ (R.kind a) (R.z a)

def block (a : P) := B.tail (R.link a)

def color (a : P) := B.pick (R.block B a) (R.block B (M.rot a))

def angle (a : P) : Int :=
  B.alpha (R.color B a) (R.color B (M.rot a)) (R.variant a)

def port (a : P) : Int := B.allowance (R.color B a)

def side (a : P) : Int := B.fee (R.link a) (R.color B a) (R.color B (M.mate a))

variable {B}

theorem rooted (good : B.Layout T) (a : P) : R.kind a ∈ T.roots :=
  (Table.atLink good _ (R.listed a)).1

theorem assigned (good : B.Layout T) (a : P) : R.block B a ∈ B.blocks (R.kind a) :=
  (Table.atLink good _ (R.listed a)).2.1

theorem following (good : B.Layout T) (a : P) :
    R.block B (M.rot a) ∈ B.blocks (T.next (R.kind a)) := by
  rw [← R.successor]
  exact R.assigned good _

theorem chosen (good : B.Layout T) (a : P) : R.color B a ∈ B.colors (R.block B a) :=
  Table.selector good (R.rooted good a) (R.assigned good a) (R.following good a)

theorem start_mem (good : B.Layout T) (a : P) : R.color B a ∈ B.starts (R.kind a) :=
  mem_flatMap.mpr ⟨_, R.assigned good a, R.chosen good a⟩

theorem colors_mem (good : B.Layout T) (a : P) :
    (R.color B a, R.color B (M.rot a)) ∈ B.row T (R.kind a) :=
  B.in_row T (R.assigned good a) (R.following good a) (R.chosen good _)

theorem opposite_mem (good : B.Layout T) (a : P) :
    R.color B (M.mate a) ∈ B.endsAt (R.link a).rev := by
  rw [← R.opposite]
  exact R.chosen good _

theorem paid (good : B.Layout T) (prices : B.Paid T) (a : P) :
    R.side B a + R.side B (M.mate a) ≤ R.port B a + R.port B (M.mate a) := by
  have h := prices _ (R.listed a) _ (R.chosen good a) _ (R.opposite_mem good a)
  change B.fee (R.link a) _ _ + B.fee (R.link a).rev _ _ ≤ _ at h
  unfold side port
  rw [R.opposite, M.mate_mate]
  omega

theorem both (good : B.Layout T) (prices : B.Paid T) :
    ∀ e ∈ M.links, R.side B e.1 + R.side B e.2 ≤ R.port B e.1 + R.port B e.2 := by
  intro e he
  rw [← (M.paired _ he).1]
  exact R.paid good prices _

theorem comparison (good : B.Layout T) (prices : B.Paid T) :
    total (M.faceMass (R.angle B) (R.side B)) M.faces ≤
      total (M.nodeMass (R.angle B) (R.port B)) M.nodes :=
  M.comparison _ _ _ (R.both good prices)

end Placement

end Negami.Weights
