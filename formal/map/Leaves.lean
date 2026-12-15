import TipExists

/-!
Track a labelled path in an exposed rotation. Three consecutive
tips close the path of an isolated triangle.
-/

namespace Negami.Peripheral

open List Weights Words Physical Compression

variable {D : Type} {H : Peripheral D} {q : List (Slot D)} {x y z : D}

abbrev Path (H : Peripheral D) (x : D) (ds : List Bead) (y : D) :=
  Travel H.rotate H.token (.p x) ds (.p y)

theorem path_cons {a : Bead} {ds : List Bead}
    (tag : H.token (.p x) = a) (next : H.exposed x = y)
    (rest : H.Path y ds z) : H.Path x (a :: ds) z :=
  .cons tag (congrArg Slot.p next) rest

theorem path_one {a : Bead} (tag : H.token (.p x) = a) (next : H.exposed x = y) :
    H.Path x [a] y := path_cons tag next (.nil _)

def endPart (x a b : Letter) (i : Fin 3) (w : Word := []) (j : Int := 0) : Part :=
  ⟨tip x a b i,2,w,j⟩

def armPart (x a b c : Letter) (i : Bool) (w : Word := []) : Part :=
  ⟨shoulder x a b c i,4,w,0⟩

theorem render_end (x a b : Letter) (i : Fin 3) (w : Word) (j : Int) :
    (endPart x a b i w j).render = tip x a b i w := rfl

theorem render_arm (x a b c : Letter) (i : Bool) (w : Word) :
    (armPart x a b c i w).render = shoulder x a b c i w := rfl

theorem Tip.edge_code (t : H.Tip x) (h : H.exposed x = y)
    (hz : H.begins z = true) (k : H.exposed z = x) :
    H.token (.p x) =
      Compression.visible (tip (H.label x) (H.label y) (H.label z) (H.style x)) 2 := by
  have a := H.exposed_label t.first
  rw [h] at a
  have b := H.exposed_nbr hz
  rw [k,t.last] at b
  rw [a,← b,t.code]

theorem isolated {x : D} (v : Row H q) (m : Slot.p x ∈ q) (hx : H.Tip x)
    (clear : H.dark (H.r (H.f x)) = false) : Local H.tour H.unit q := by
  let y := H.exposed x
  let z := H.f x
  have hy : H.Tip y := ⟨(H.exposed_data hx.first).1,hx.around ▸ clear⟩
  have hz : H.Tip z := ⟨hx.near,clear⟩
  have xy : H.exposed x = y := rfl
  have zx : H.exposed z = x := hx.turn
  have yz : H.exposed y = z := by
    have e := (H.exposed_data hx.first).2
    rw [hy.last] at e
    have k : y = H.f (H.f x) := by rw [H.tri_turn hx.tri,← e,H.sr]
    rw [k]
    exact hz.turn
  have axes : triple (H.label x) (H.label y) (H.label z) := by
    rw [← xy,H.exposed_label hx.first]
    exact H.tri_labels hx.tri
  let a := endPart (H.label x) (H.label y) (H.label z) (H.style x)
  let b := endPart (H.label y) (H.label z) (H.label x) (H.style y)
  let c := endPart (H.label z) (H.label x) (H.label y) (H.style z)
  have path : H.Path x ([a,b,c].flatMap Part.unpack) x :=
    path_cons (hx.edge_code xy hz.first zx) xy
      (path_cons (hy.edge_code yz hx.first xy) yz (path_one (hz.edge_code zx hy.first yz) zx))
  apply via_parts v.closed v.distinct m path
  · intro p mp
    simp only [mem_cons,not_mem_nil,or_false] at mp
    rcases mp with rfl|rfl
    · exact fun h => axes.1 (congrArg axis (congrArg Item.site h))
    · exact fun h => axes.2.2 (congrArg axis (congrArg Item.site h.symm))
  · exact ValidDisk.one (i := H.style x) (j := H.style y) (k := H.style z) axes (turn.refl _)
  · simp [a,b,c,endPart,total,Part.charge]

end Negami.Peripheral
