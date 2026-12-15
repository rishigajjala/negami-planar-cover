import KMap

/-! Incidence facts at four-valent sites and on unmarked face arcs. -/

namespace Negami.Darts

open List Weights Words Classical

variable {D : Type} {p : D → D} {a d : List D} {x y : D} {R : Layout D}

theorem cycle_three (h : Cycle p a) (hx : x ∈ a) (size : a.length = 3) :
    p (p (p x)) = x := by
  obtain ⟨u,e,path⟩ := cycle_root h hx
  rw [e.length_eq] at size
  have go {v : List D} {s e : D} (path : Chain p s v e) (size : v.length = 3) :
      p (p (p s)) = e := by
    cases path with
    | nil => simp at size
    | cons t =>
      cases t with
      | nil => simp at size
      | cons t =>
        cases t with
        | nil => simp at size
        | cons t =>
          cases t with
          | nil => rfl
          | cons => simp at size
  exact go path size

theorem cycle_four (h : Cycle p a) (hx : x ∈ a) (size : 4 ≤ a.length) :
    ∃ l r, a = l ++ r ∧ (r ++ l).take 4 = [x,p x,p (p x),p (p (p x))] := by
  obtain ⟨l,r,rfl⟩ := append_of_mem hx
  refine ⟨l, x :: r, rfl, ?_⟩
  have path := cycle_rebase h
  have len : 4 ≤ ((x :: r) ++ l).length := by
    simp only [length_append,length_cons] at *
    omega
  generalize (x :: r) ++ l = u at path len ⊢
  have go {v : List D} {s e : D} (path : Chain p s v e) (len : 4 ≤ v.length) :
      v.take 4 = [s,p s,p (p s),p (p (p s))] := by
    cases path with
    | nil => simp at len
    | cons t =>
      cases t with
      | nil => simp at len
      | cons t =>
        cases t with
        | nil => simp at len
        | cons t =>
          cases t with
          | nil => simp at len
          | cons => rfl
  exact go path len

theorem cycle_four_perm (h : Cycle p a) (hx : x ∈ a) (size : a.length = 4) :
    a ~ [x,p x,p (p x),p (p (p x))] := by
  obtain ⟨l,r,rfl,eq⟩ := cycle_four h hx (Nat.le_of_eq size.symm)
  have n : (r ++ l).length = 4 := by
    rw [perm_append_comm.length_eq]
    exact size
  rw [← n,take_length] at eq
  exact perm_append_comm.trans (Perm.of_eq eq)

/-- Every list closed under a permutation is a union of its orbits. -/
theorem cycle_all (h : Cycle p a) (hx : x ∈ a) {P : D → Prop} (px : P x)
    (step : ∀ z ∈ a, P z → P (p z)) : ∀ y ∈ a, P y := by
  intro y hy
  have go (z : D) (r : Reach p x z) : P z := by
    induction r with
    | refl => exact px
    | step t ih => exact step _ (t.mem (cycle_closed h) hx) ih
  exact go _ (cycle_reach h hx hy)

namespace Layout

theorem rot_mem (R : Layout D) : Closed R.rot R.darts := R.vertices.on.closed

theorem rot_ne (R : Layout D) (hx : x ∈ R.darts) : R.rot x ≠ x := by
  obtain ⟨a,ha,mx⟩ := R.vertices.locate hx
  exact R.vertices.not_fixed ha mx (by rw [R.degree _ ha]; decide)

theorem orbit (R : Layout D) (ha : a ∈ R.nodes) (hx : x ∈ a) :
    a ~ [x,R.rot x,R.rot (R.rot x),R.rot (R.rot (R.rot x))] :=
  cycle_four_perm (R.vertices.cycle _ ha) hx (R.degree _ ha)

theorem two_ne (R : Layout D) (hx : x ∈ R.darts) : R.rot (R.rot x) ≠ x := by
  obtain ⟨a,ha,mx⟩ := R.vertices.locate hx
  have nd := (R.orbit ha mx).nodup (R.vertices.part ha)
  intro e
  exact (nodup_cons.mp nd).1 (by simp [e])

theorem no_four (R : Layout D) (hx : x ∈ R.darts) (e₀ : R.mark x = false)
    (e₁ : R.mark (R.rot x) = false) (e₂ : R.mark (R.rot (R.rot x)) = false)
    (e₃ : R.mark (R.rot (R.rot (R.rot x))) = false) : False := by
  obtain ⟨a,ha,mx⟩ := R.vertices.locate hx
  have h := R.one a ha
  rw [((R.orbit ha mx).filter _).length_eq] at h
  simp [e₀,e₁,e₂,e₃] at h

theorem same_vertex (R : Layout D) (ha : a ∈ R.nodes) (hx : x ∈ a) (hy : y ∈ a) :
    R.label y = R.label x := by
  have st : Stable R.rot R.darts (fun z => R.label z = R.label x) :=
    fun z hz => by simp [R.same z hz]
  exact (st.reach R.rot_mem (R.vertices.sub ha hx)
    (cycle_reach (R.vertices.cycle _ ha) hx hy)).mp rfl

def Tri (R : Layout D) (a : List D) := a.length = 3 ∧ ∀ x ∈ a, R.mark x = false

noncomputable def score (R : Layout D) (A : List (List D)) : Nat :=
  (select R.Tri A).length

theorem score_le (R : Layout D) (A : List (List D)) : R.score A ≤ A.length :=
  length_filter_le _ _

theorem score_eq (R : Layout D) (A : List (List D)) :
    R.score A = A.length ↔ ∀ a ∈ A, R.Tri a := by
  unfold score select
  rw [length_filter_eq_length_iff]
  simp

theorem score_append (R : Layout D) (A B : List (List D)) :
    R.score (A ++ B) = R.score A + R.score B := by simp [score,select_append]

theorem score_perm (R : Layout D) {A B : List (List D)} (e : A ~ B) :
    R.score A = R.score B := (e.filter _).length_eq

end Layout

namespace Matching

variable (M : Matching R)

def plain := M.mate ∘ R.rot
def full := M.plain ∘ R.apex

theorem perm : On M.mate R.darts :=
  map_perm (g := M.mate) R.vertices.nodup R.vertices.nodup
    (fun x hx => ⟨M.inside hx,M.reverse x hx⟩)
    (fun x hx => ⟨M.inside hx,M.reverse x hx⟩)

theorem plain_on : On M.plain R.darts := M.perm.comp R.vertices.on

theorem full_on : On M.full R.darts := M.plain_on.comp R.stars.on

theorem dark (hx : x ∈ R.darts) (e : R.mark x = false) : M.full x = M.plain x := by
  unfold full
  rw [Function.comp_apply,R.fixed x hx e]

theorem mate_ne (hx : x ∈ R.darts) : M.mate x ≠ x :=
  fun e => M.across _ hx (congrArg (axis ∘ R.label) e.symm)

theorem plain_axis (hx : x ∈ R.darts) : axis (R.label x) ≠ axis (R.label (M.plain x)) := by
  have h := M.across _ (R.rot_mem hx)
  rw [R.same x hx] at h
  exact h

theorem plain_ne (hx : x ∈ R.darts) : R.label x ≠ R.label (M.plain x) :=
  fun he => M.plain_axis hx (congrArg axis he)

theorem plain_back (hx : x ∈ R.darts) : M.mate (M.plain x) = R.rot x :=
  M.reverse _ (R.rot_mem hx)

theorem plain_entry (hx : x ∈ R.darts) : R.label (M.mate (M.plain x)) = R.label x := by
  rw [M.plain_back hx,R.same x hx]

theorem ray_change (hx : x ∈ R.darts) : R.label (M.plain x) ≠ R.label (M.mate x) := by
  obtain ⟨a,ha,mx⟩ := R.vertices.locate hx
  exact fun e => R.rot_ne hx (map_inj (M.distinct _ ha)
    (cycle_closed (R.vertices.cycle _ ha) mx) mx e)

theorem plain_skip (hx : x ∈ R.darts) : R.label x ≠ R.label (M.plain (M.plain x)) := by
  intro e
  exact M.ray_change (M.plain_on.closed hx) (e.symm.trans (M.plain_entry hx).symm)

theorem plain_size (h : Cycle M.plain a) (s : a ⊆ R.darts) : 3 ≤ a.length := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h.nonempty
  have hz := s hx
  have cl := cycle_closed h
  have nd : [R.label x, R.label (M.plain x), R.label (M.plain (M.plain x))].Nodup := by
    simp [M.plain_ne hz,M.plain_skip hz,M.plain_ne (M.plain_on.closed hz)]
  have t := (map_nd (d := [x,M.plain x,M.plain (M.plain x)]) (f := R.label) nd).length_le_of_subset
    (l₂ := a) (by
      intro y hy
      simp only [mem_cons,not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact hx
      · exact cl hx
      · exact cl (cl hx))
  exact t

end Matching

namespace Drawing

variable (G : Drawing R)

def f := G.toMatching.full

def Best (G : Drawing R) : Prop := ∀ H : Drawing R, R.score H.faces ≤ R.score G.faces

theorem maximize (G : Drawing R) : ∃ H : Drawing R, H.Best := by
  suffices go : ∀ n : Nat, ∀ H : Drawing R,
      R.darts.length ≤ R.score H.faces + n → ∃ H : Drawing R, H.Best by
    exact go R.darts.length G (by omega)
  intro n
  induction n with
  | zero =>
    intro H h
    refine ⟨H, fun K => ?_⟩
    have := R.score_le K.faces
    have := K.traced.length_le
    omega
  | succ n ih =>
    intro H h
    by_cases best : H.Best
    · exact ⟨H,best⟩
    unfold Best at best
    simp only [not_forall] at best
    obtain ⟨K,hK⟩ := best
    exact ih K (by omega)

theorem f_cycles : Cycles G.f R.darts G.faces := G.traced

theorem f_mem : Closed G.f R.darts := G.f_cycles.on.closed

theorem f_dark (hx : x ∈ R.darts) (e : R.mark x = false) :
    G.f x = G.toMatching.plain x := G.toMatching.dark hx e

theorem f_back (hx : x ∈ R.darts) (e : R.mark x = false) :
    G.mate (G.f x) = R.rot x := by
  rw [G.f_dark hx e]
  exact G.toMatching.plain_back hx

theorem f_back_all (hx : x ∈ R.darts) : G.mate (G.f x) = R.rot (R.apex x) :=
  G.reverse _ (R.rot_mem (R.stars.on.closed hx))

theorem f_ne (hx : x ∈ R.darts) (e : R.mark x = false) : R.label x ≠ R.label (G.f x) := by
  rw [G.f_dark hx e]
  exact G.toMatching.plain_ne hx

theorem f_axis (hx : x ∈ R.darts) (e : R.mark x = false) :
    axis (R.label x) ≠ axis (R.label (G.f x)) := by
  rw [G.f_dark hx e]
  exact G.toMatching.plain_axis hx

theorem f_skip (hx : x ∈ R.darts) (e : R.mark x = false) (e' : R.mark (G.f x) = false) :
    R.label x ≠ R.label (G.f (G.f x)) := by
  rw [G.f_dark (G.f_mem hx) e',G.f_dark hx e]
  exact G.toMatching.plain_skip hx

end Drawing

end Negami.Darts
