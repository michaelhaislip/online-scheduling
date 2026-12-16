import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace OnlineScheduling
variable {n : ℕ}
abbrev Jobs (n : ℕ) := Fin n
abbrev State (n : ℕ) := Jobs n → ℕ

def Picks (r : State n) (c : ℕ) (s : Finset (Jobs n)) : Prop :=
  s.card ≤ c ∧ (∀ i ∈ s, 0 < r i) ∧
  ∀ j ∉ s, 0 < r j → s.card = c ∧ ∀ i ∈ s, r j ≤ r i

theorem canPick (r : State n) (c : ℕ) : ∃ s, Picks r c s := by
  induction c with
  | zero => exact ⟨∅, by simp [Picks]⟩
  | succ c ih =>
    obtain ⟨s, hc, hp, ho⟩ := ih
    let a := univ.filter fun j => j ∉ s ∧ 0 < r j
    by_cases ha : a.Nonempty
    · obtain ⟨i, hi, hm⟩ := exists_max_image a r ha
      obtain ⟨hne, hpos⟩ := (mem_filter.mp hi).2
      obtain ⟨he, htop⟩ := ho i hne hpos
      refine ⟨insert i s, by simp [card_insert_of_notMem hne, he], ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hs
        · exact hpos
        · exact hp _ hs
      · intro j hj h
        have hjs : j ∉ s := fun h' => hj (mem_insert_of_mem h')
        have hji := hm j (mem_filter.mpr ⟨mem_univ _, hjs, h⟩)
        refine ⟨by simp [card_insert_of_notMem hne, he], ?_⟩
        intro l hl
        rcases mem_insert.mp hl with rfl | hs
        · exact hji
        · exact (ho j hjs h).2 l hs
    · exact ⟨s, by omega, hp, fun j hj h =>
        (ha ⟨j, mem_filter.mpr ⟨mem_univ _, hj, h⟩⟩).elim⟩

def pick (r : State n) (c : ℕ) := Classical.choose (canPick r c)
theorem picked (r : State n) (c : ℕ) : Picks r c (pick r c) :=
  Classical.choose_spec (canPick r c)

def step (r : State n) (s : Finset (Jobs n)) : State n :=
  fun i => if i ∈ s then r i - 1 else r i

def run (p : State n) (c : ℕ → ℕ) : ℕ → State n
  | 0 => p
  | t+1 => step (run p c t) (pick (run p c t) (c t))

def realState (r : State n) (i : Jobs n) : ℝ := r i
def excess (r : Jobs n → ℝ) (h : ℕ) : ℝ := ∑ i, max (r i - h) 0

structure Slot (r z : Jobs n → ℝ) (c : ℕ) : Prop where
  one : ∀ i, r i - z i ≤ 1
  budget : ∑ i, (r i - z i) ≤ (c : ℝ)
  mono : ∀ i, z i ≤ r i

theorem fractional {r z : Jobs n → ℝ} {c : ℕ} (s : Slot r z c) (h : ℕ) :
    max (excess r h - c) (excess r (h+1)) ≤ excess z h := by
  apply max_le
  · rw [sub_le_iff_le_add]
    apply le_trans _ (add_le_add_right s.budget (excess z h))
    unfold excess
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply max_le
    · linarith [le_max_left (z i - (h : ℝ)) 0]
    · linarith [s.mono i, le_max_right (z i - (h : ℝ)) 0]
  · apply sum_le_sum
    intro i _
    apply max_le_max _ le_rfl
    push_cast
    linarith [s.one i]

def level (r : State n) (h : ℕ) := ∑ i, (r i - h)

theorem castLevel (r : State n) (h : ℕ) :
    excess (realState r) h = (level r h : ℝ) := by
  unfold level excess realState
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases e : h ≤ r i
  · rw [Nat.cast_sub e, max_eq_left (sub_nonneg.mpr (by exact_mod_cast e))]
  · rw [Nat.sub_eq_zero_of_le (by omega : r i ≤ h), Nat.cast_zero,
        max_eq_right (sub_nonpos.mpr (by exact_mod_cast (show r i ≤ h by omega)))]

theorem dropLevel (r : State n) (s : Finset (Jobs n)) (h : ℕ)
    (hp : ∀ i ∈ s, h < r i) :
    level r h = level (step r s) h + s.card := by
  have he : s.card = ∑ i, if i ∈ s then (1 : ℕ) else 0 := by
    rw [sum_boole]
    simp
  unfold level
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold step
  split <;> grind

theorem lrpt {r : State n} {s : Finset (Jobs n)} {c : ℕ} (hs : Picks r c s) (h : ℕ) :
    excess (realState (step r s)) h =
    max (excess (realState r) h - c) (excess (realState r) (h+1)) := by
  have slot : Slot (realState r) (realState (step r s)) c := by
    constructor
    · intro i
      unfold realState step
      split
      · rw [sub_le_iff_le_add]
        exact_mod_cast (show r i ≤ 1 + (r i - 1) by omega)
      · simp
    · rw [sum_sub_distrib]
      have e := dropLevel r s 0 hs.2.1
      simp only [level, Nat.sub_zero] at e
      unfold realState
      rw [sub_le_iff_le_add]
      exact_mod_cast (show ∑ i, r i ≤ c + ∑ i, step r s i from by have := hs.1; omega)
    · intro i
      unfold realState step
      split <;> simp
  apply le_antisymm _ (fractional slot h)
  rw [castLevel, castLevel, castLevel]
  by_cases he : ∃ j, j ∉ s ∧ h < r j
  · obtain ⟨j,hj,hgt⟩ := he
    obtain ⟨hc,ho⟩ := hs.2.2 j hj (by omega)
    have ed := dropLevel r s h (fun i hi => lt_of_lt_of_le hgt (ho i hi))
    rw [ed, hc, Nat.cast_add, add_sub_cancel_right]
    exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    apply Nat.cast_le.mpr
    apply sum_le_sum
    intro i _
    unfold step
    split <;> grind

theorem dominance (p : State n) (c : ℕ → ℕ) (r : ℕ → Jobs n → ℝ)
    (init : r 0 = realState p) (slots : ∀ t, Slot (r t) (r (t+1)) (c t)) (t h : ℕ) :
    excess (realState (run p c t)) h ≤ excess (r t) h := by
  induction t generalizing h with
  | zero => simp [init, run]
  | succ t ih =>
    rw [run, lrpt (picked _ _)]
    exact le_trans (max_le_max (sub_le_sub (ih h) le_rfl) (ih (h+1)))
      (fractional (slots t) h)

end OnlineScheduling
#print axioms OnlineScheduling.canPick
#print axioms OnlineScheduling.fractional
#print axioms OnlineScheduling.lrpt
#print axioms OnlineScheduling.dominance
