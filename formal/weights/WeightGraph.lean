import Geometry

/-!
Unmasked graph W. A vertex consists of a color and one bit distinguishing
the start and the end of an angle. Each variant gets its own arc, using
the exact price as a lower bound as well. Parallel arcs remain separate.
-/

namespace Negami.Weights

open List Words

abbrev Vertex := Nat × Bool

inductive Tag
  | angle (i : Nat)
  | side (L : Link)

abbrev Step := Ordinary.Piece Vertex Tag
abbrev Edge := Ordinary.Edge Vertex Tag
abbrev Graph := Ordinary.Network Vertex Tag

def Catalog.sector (T : Catalog) (i z : Nat) : Ordinary.Sector Tag :=
  ⟨.angle i, T.word i z, T.port i, T.port (T.next i)⟩

def Catalog.crossing (T : Catalog) (L : Link) : Ordinary.Sector Tag :=
  ⟨.side L, [], T.port L.src, T.port L.dst⟩

namespace Table

variable (B : Table) (T : Catalog)

def price (e : Step) : Int :=
  match e.label.tag with
  | .angle _ => B.alpha e.src.vertex.1 e.dst.vertex.1 e.corner.z
  | .side L => B.fee L e.src.vertex.1 e.dst.vertex.1

def prices : Ordinary.Prices Vertex Tag := ⟨B.price, B.price⟩

def angleEdge (i x y z : Nat) : Edge :=
  ⟨(x, false), (y, true), ⟨T.sector i z, T.exit i z, T.marks i z, z⟩,
    B.alpha x y z, B.alpha x y z⟩

def sideEdge (L : Link) (y w : Nat) : Edge :=
  ⟨(y, true), (w, false), ⟨T.crossing L, L.change, [], 0⟩, B.fee L y w, B.fee L y w⟩

def angles : Graph :=
  T.roots.flatMap fun i =>
    (B.row T i).flatMap fun xy =>
      (T.entries i).map (B.angleEdge T i xy.1 xy.2)

def links : Graph :=
  T.links.flatMap fun L =>
    (B.endsAt L).flatMap fun y =>
      (B.endsAt L.rev).map (B.sideEdge T L y)

def graph : Graph := B.angles T ++ B.links T

def faceCheck : Bool := Ordinary.allChecks Search.paper Prod.snd (B.graph T) (fun _ => 0)

theorem angle_in {i x y z : Nat} (hi : i ∈ T.roots)
    (pair : (x, y) ∈ B.row T i) (phase : z ∈ T.entries i) :
    B.angleEdge T i x y z ∈ B.graph T :=
  mem_append_left _ (mem_flatMap.mpr ⟨i, hi, mem_flatMap.mpr ⟨(x, y), pair,
    mem_map.mpr ⟨z, phase, rfl⟩⟩⟩)

theorem side_in {L : Link} {y w : Nat} (hl : L ∈ T.links)
    (hy : y ∈ B.endsAt L) (hw : w ∈ B.endsAt L.rev) :
    B.sideEdge T L y w ∈ B.graph T :=
  mem_append_right _ (mem_flatMap.mpr ⟨L, hl, mem_flatMap.mpr ⟨y, hy,
    mem_map.mpr ⟨w, hw, rfl⟩⟩⟩)

/-- The common price test implies the angular floor at every table entry. -/
theorem angle_floor (success : B.faceCheck T = true) {i x y z : Nat}
    (hi : i ∈ T.roots) (pair : (x, y) ∈ B.row T i) (phase : z ∈ T.entries i) :
    2 * D ≤ 36 * (B.alpha x y z : Int) := by
  have priced := (Ordinary.allChecks_iff.mp success).2.priced
  have h := Search.priceCheck_iff.mp priced _
    (mem_map.mpr ⟨_, B.angle_in T hi pair phase, rfl⟩)
  have cap := Search.paper.cap_le
  change 2 * D ≤ 36 * Search.paper.gamma at cap
  rcases h with ⟨_, ⟨_, _, le⟩ | ⟨bad, _, _⟩⟩
  · change Search.paper.gamma ≤ (B.alpha x y z : Int) + 0 - 0 at le
    omega
  · cases bad

end Table

namespace Placement

variable {P : Type} {T : Catalog} {M : Incidence P} (R : Placement T M)
  (B : Table) {a b : P} {ps : List P}

def pre (a : P) : Site Vertex := ⟨(R.color B a, false), R.frame a⟩

def post (a : P) : Site Vertex := ⟨(R.color B a, true), R.frame a⟩

def angleArc (a : P) : Step :=
  ⟨R.pre B a, R.post B (M.rot a), T.sector (R.kind a) (R.variant a), R.corner a⟩

def sideArc (a : P) : Step :=
  Arc.link (R.post B a) (R.pre B (M.mate a)) (T.crossing (R.link a))

def turn (a : P) := [R.angleArc B a, R.sideArc B (M.rot a)]

def walk (ps : List P) : List Step := ps.flatMap (R.turn B)

theorem raw_angle (a : P) :
    B.prices.raw (R.angleArc B a) =
      B.angleEdge T (R.kind a) (R.color B a) (R.color B (M.rot a)) (R.variant a) := by
  unfold Table.angleEdge variant
  rw [R.exits]
  rfl

theorem raw_side (a : P) :
    B.prices.raw (R.sideArc B a) =
      B.sideEdge T (R.link a) (R.color B a) (R.color B (M.mate a)) := rfl

theorem route (path : Chain (M.mate ∘ M.rot) a ps b) :
    Route (R.pre B a) (R.walk B ps) (R.pre B b) := by
  induction path with
  | nil => exact .nil _
  | @cons a b ps _ ih =>
    exact .cons (e := R.angleArc B a) (.cons (e := R.sideArc B (M.rot a)) ih)

theorem product (path : Chain (M.mate ∘ M.rot) a ps a) :
    Arc.finish Frame.one (R.walk B ps) = Frame.one := (R.route B path).identity

theorem cost (ps : List P) :
    Search.cost ((R.walk B ps).map B.prices.raw) =
      M.faceMass (R.angle B) (R.side B) ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    change R.angle B a + (R.side B (M.rot a) + Search.cost ((R.walk B ps).map B.prices.raw))
      = (R.angle B a + R.side B (M.rot a)) + M.faceMass (R.angle B) (R.side B) ps
    rw [ih, Int.add_assoc]

theorem steps {e : Step} (he : e ∈ R.walk B ps) :
    ∃ a ∈ ps, e = R.angleArc B a ∨ e = R.sideArc B (M.rot a) := by
  simpa [walk, turn] using he

variable {B}

theorem recorded (good : B.Layout T) (ps : List P) :
    ∀ e ∈ R.walk B ps, B.prices.raw e ∈ B.graph T := by
  intro e he
  obtain ⟨a, _, rfl | rfl⟩ := R.steps B he
  · rw [R.raw_angle]
    exact B.angle_in T (R.rooted good a) (R.colors_mem good a) (T.local_mem (R.phase a))
  · rw [R.raw_side]
    exact B.side_in T (R.listed _) (R.chosen good _) (R.opposite_mem good _)

theorem outline (good : B.Layout T) (path : Chain (M.mate ∘ M.rot) a ps a) :
    Ordinary.Outline B.prices (B.graph T) (R.walk B ps) (R.pre B a) := by
  refine ⟨R.route B path, R.recorded good _, ?_⟩
  intro e he
  obtain ⟨p, _, rfl | rfl⟩ := R.steps B he
  · exact R.allowed p
  · exact fun h => False.elim (h rfl)

end Placement

end Negami.Weights
