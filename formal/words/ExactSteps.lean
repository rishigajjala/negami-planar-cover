import Choices

/-!
The search only needs the forward implication from a letter run to
a finite step. Here we also prove the converse for one corner, with
any initial spelling of a valid unfinished interval. No global star
partition is inferred from a finite path.
-/

namespace Negami.Words

open List

variable {u v w : Word} {U V : Mask} {n j : Nat} {c : Corner}

theorem Good.of_short (nd : w.Nodup) (short : w.length ≤ 3) : Good w := by
  refine ⟨nd, ?_⟩
  unfold Missing
  refine Decidable.by_contra fun no => ?_
  have h : Perfect w := ⟨nd, fun i => Decidable.by_contra fun hi => no ⟨i, hi⟩⟩
  have := h.length
  omega

theorem Good.of_mask (nd : w.Nodup) (proper : bits w ≠ full) : Good w := by
  refine ⟨nd, ?_⟩
  unfold Missing
  refine Decidable.by_contra fun no => proper ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_allOnes, decide_eq_true hi, bits_mem _ i hi]
  exact Decidable.by_contra fun hx => no ⟨_, hx⟩

theorem nodup_of_disjoint (h : bits u &&& bits v = 0) (du : u.Nodup) (dv : v.Nodup) :
    (u ++ v).Nodup := by
  refine nodup_append.mpr ⟨du, dv, ?_⟩
  rintro i hi _ hj rfl
  have he := congrArg (fun m : Mask => m.getLsbD i.val) h
  have both : (bits u &&& bits v).getLsbD i.val = true := by
    rw [BitVec.getLsbD_and, Bool.and_eq_true, bits_mem _ _ i.isLt, bits_mem _ _ i.isLt]
    exact ⟨hi, hj⟩
  have impossible : (0#6).getLsbD i.val = true := he.symm.trans both
  rw [BitVec.getLsbD_zero] at impossible
  contradiction

theorem Perfect.of_complement (h : bits u = full ^^^ bits v) (du : u.Nodup) (dv : v.Nodup) :
    Perfect (u ++ v) := by
  have mem (i : Letter) : i ∈ u ↔ i ∉ v := by
    rw [← bits_mem _ _ i.isLt, h, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes,
      decide_eq_true i.isLt, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true,
      bits_mem _ _ i.isLt]
  constructor
  · refine nodup_append.mpr ⟨du, dv, ?_⟩
    rintro i hi _ hj rfl
    exact (mem i).mp hi hj
  · intro i
    by_cases hi : i ∈ v
    · exact mem_append_right _ hi
    · exact mem_append_left _ ((mem i).mpr hi)

theorem Read.put_all (good : Good (u ++ w)) : Read u w (u ++ w) 0 := by
  induction w generalizing u with
  | nil => rw [append_nil]; exact .nil u
  | cons x w ih =>
    have h : Good ((u ++ [x]) ++ w) := by simpa using good
    obtain ⟨y, hy⟩ := h.missing
    have g : Good (u ++ [x]) :=
      ⟨(nodup_append.mp h.nodup).1, y, fun hm => hy (mem_append_left _ hm)⟩
    simpa using Read.cons (.put g) (ih h)

theorem Read.keep_suffix (good : Good (lastPart w j)) :
    Read [] w (lastPart w j) 0 := by
  have put : Read [] (lastPart w j) (lastPart w j) 0 :=
    Read.put_all (u := []) good
  have r := (Read.skip (w.take (w.length - j))).append put
  simpa only [lastPart, take_append_drop] using r

theorem Spaced.short (s : Spaced w) (h : w.length ≤ 3) : w.Nodup := by
  rw [nodup_iff_pairwise_ne, pairwise_iff_getElem]
  intro i j hi hj lt eq
  exact s i hi j hj lt (by omega) (congrArg axis eq)

def DistinctEnds (w : Word) : Prop :=
  ∀ j, j ≤ 3 → (w.take j).Nodup ∧ (lastPart w j).Nodup

theorem Spaced.distinct (s : Spaced w) : DistinctEnds w := by
  intro j hj
  constructor
  · have short : (w.take j).length ≤ 3 := by rw [length_take]; omega
    apply Spaced.short _ short
    intro a ha b hb lt near
    rw [getElem_take, getElem_take]
    exact s a _ b _ lt near
  · have h : Spaced (w.take (w.length - j) ++ w.drop (w.length - j)) := by
      rw [take_append_drop]
      exact s
    exact h.right.short (by rw [length_drop]; omega)

theorem Corner.Checked.distinct (h : c.Checked) : DistinctEnds c.actual := by
  intro j hj
  rw [h.ends.pre j hj, h.ends.suf j hj]
  exact h.spacing.distinct j hj

theorem DistinctEnds.suffix (ends : DistinctEnds w) (hj : j ≤ 3) :
    Good (lastPart w j) :=
  Good.of_short (ends j hj).2 (by rw [lastPart, length_drop]; omega)

theorem Step.realize (s : Step (bits u) w V n) (hu : Good u) (ends : DistinctEnds w) :
    ∃ v, Read u w v n ∧ bits v = V := by
  generalize he : bits u = A at s
  cases s with
  | start j bound =>
    have hu' : u = [] := Decidable.by_contra (fun h => bits_nonzero h he)
    subst u
    exact ⟨_, Read.keep_suffix (ends.suffix (j := j) (by omega)), rfl⟩
  | through _ _ short disj proper =>
    rw [← he] at disj proper ⊢
    have nd : w.Nodup := by simpa using (ends w.length short).1
    have good := Good.of_mask (nodup_of_disjoint disj hu.nodup nd)
      (by rw [bits_append]; exact proper)
    exact ⟨_, Read.put_all good, bits_append u w⟩
  | close j k pos pre suf fit =>
    have hp := Perfect.of_complement he hu.nodup (ends j (by omega)).1
    have ne : w.take j ≠ [] := by
      intro hempty
      have hn := congrArg List.length hempty
      rw [length_take, length_nil] at hn
      omega
    have same : lastPart w k = lastPart (w.drop j) k := by
      have h := lastPart_append_le (w.take j) (w.drop j) (j := k)
        (by rw [length_drop]; omega)
      rwa [take_append_drop] at h
    have hs : Good (lastPart (w.drop j) k) := by
      rw [← same]
      exact ends.suffix (by omega)
    have run := (Read.finish hp ne).append (Read.keep_suffix hs)
    rw [take_append_drop] at run
    exact ⟨_, run, congrArg bits same.symm⟩

/-- Exact local equivalence. The finite rule uses the lists prescribed
by z, while the run reads all actual copies of all further periods. -/
theorem choices_iff_read (h : c.Checked) (hu : Good u) :
    (bits u, V) ∈ choices c.fixed n ↔
      ∃ v, Read u c.actual v n ∧ bits v = V := by
  rw [mem_choices_iff, ← h.step_iff]
  refine ⟨fun st => st.realize hu h.distinct, ?_⟩
  rintro ⟨v, run, rfl⟩
  exact run.corner hu h.sparse

end Negami.Words
