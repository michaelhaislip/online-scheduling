import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Profile

open Finset
noncomputable section
namespace OnlineScheduling
variable {n : ℕ}

structure Input (n : ℕ) where
  p : State n
  D : ℕ
  m : ℕ
  c : ℕ → ℕ
  sizes : ∀ i, 1 ≤ p i ∧ p i ≤ D
  caps : ∀ t, 1 ≤ c t ∧ c t ≤ m

namespace Input
variable (I : Input n)

-- Necessary conditions only. Arbitrary real completion times are allowed.
structure Comparison where
  C : Jobs n → ℝ
  r : ℕ → Jobs n → ℝ
  init : r 0 = realState I.p
  feasible : ∀ t, Slot (r t) (r (t+1)) (I.c t)
  nn : ∀ i, 0 ≤ C i
  left : ∀ t i, 0 ≤ r t i
  deadline : ∀ t i, r t i ≤ max (C i - t) 0

abbrev R := run I.p I.c
def W := level I.p 0

theorem online (c' : ℕ → ℕ) (t : ℕ) (same : ∀ u < t, I.c u = c' u) :
    I.R t = run I.p c' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold R at *
    rw [run, run, ih (fun u hu => same u (by omega)), same t (by omega)]

theorem decreases (t : ℕ) (i : Jobs n) : I.R (t+1) i ≤ I.R t i := by
  unfold R
  rw [run]
  unfold step
  split <;> omega

theorem remaining (t : ℕ) : level (I.R t) 0 ≤ I.W - t := by
  induction t with
  | zero => simp [W, R, run]
  | succ t ih =>
    let s := pick (I.R t) (I.c t)
    have hp : Picks (I.R t) (I.c t) s := picked _ _
    have hd : level (I.R t) 0 = level (I.R (t+1)) 0 + s.card :=
      dropLevel _ _ _ hp.2.1
    by_cases h : 0 < s.card
    · omega
    · have hz : level (I.R t) 0 = 0 := by
        apply sum_eq_zero
        intro i _
        have he := card_eq_zero.mp (show s.card = 0 by omega)
        by_contra! hi
        have := (hp.2.2 i (by simp [he]) (by omega)).1
        have := (I.caps t).1
        omega
      omega

theorem doneBy (i : Jobs n) : I.R I.W i = 0 := by
  have h : I.R I.W i - 0 ≤ level (I.R I.W) 0 :=
    single_le_sum (f := fun j => I.R I.W j - 0) (fun j _ => Nat.zero_le _) (mem_univ i)
  have := I.remaining I.W
  omega

theorem finishes (i : Jobs n) : ∃ t, I.R t i = 0 := ⟨_, I.doneBy i⟩
def finish (i : Jobs n) := Nat.find (I.finishes i)

theorem active (i : Jobs n) (t : ℕ) : 0 < I.R t i ↔ t < I.finish i := by
  constructor
  · intro h
    by_contra! e
    have hm : Antitone (fun u => I.R u i) :=
      antitone_nat_of_succ_le (fun u => I.decreases u i)
    have he : I.R (I.finish i) i = 0 := Nat.find_spec (I.finishes i)
    have hh : I.R t i ≤ I.R (I.finish i) i := hm e
    omega
  · intro h
    by_contra! he
    have : I.finish i ≤ t := Nat.find_min' (I.finishes i) (by omega)
    omega

def cost : ℝ := ∑ i, (I.finish i : ℝ)
def count (t : ℕ) : ℝ := ∑ i, if 0 < I.R t i then (1 : ℝ) else 0

theorem counting : I.cost = ∑ t ∈ range I.W, I.count t := by
  unfold cost count
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he : I.finish i ≤ I.W := Nat.find_min' (I.finishes i) (I.doneBy i)
  simp_rw [I.active i]
  rw [sum_boole]
  congr 1
  have hf : (range I.W).filter (fun t => t < I.finish i) = range (I.finish i) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [hf, card_range]

theorem count_le (t : ℕ) : I.count t ≤ excess (realState (I.R t)) 0 := by
  rw [castLevel]
  unfold level count
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  split
  · exact_mod_cast (show 1 ≤ I.R t i - 0 by omega)
  · exact Nat.cast_nonneg _

end Input

theorem sampling (p C : ℝ) (hp : 1 ≤ p) (r : ℕ → ℝ)
    (small : ∀ t, r t ≤ p) (tail : ∀ t, r t ≤ max (C - t) 0) (H : ℕ) :
    ∑ t ∈ range H, r t ≤ p * max C 0 := by
  induction H generalizing C r with
  | zero => simp only [range_zero, sum_empty]; exact mul_nonneg (by linarith) (le_max_right _ _)
  | succ H ih =>
    rw [sum_range_succ']
    have hx := ih (C-1) (fun t => r (t+1)) (fun t => small _) (by
      intro t
      apply le_trans (tail (t+1))
      push_cast
      exact max_le_max (by linarith) le_rfl)
    by_cases h : 1 ≤ C
    · rw [max_eq_left (by linarith : 0 ≤ C)]
      rw [max_eq_left (by linarith : 0 ≤ C-1)] at hx
      linarith [small 0]
    · rw [max_eq_right (by linarith : C-1 ≤ 0), mul_zero] at hx
      have ht := tail 0
      simp only [Nat.cast_zero, sub_zero] at ht
      nlinarith [le_max_right C 0]

namespace Input
variable (I : Input n)

theorem strong (S : I.Comparison) :
    I.cost ≤ ∑ i, (I.p i : ℝ) * S.C i := by
  rw [I.counting]
  calc
    _ ≤ ∑ t ∈ range I.W, ∑ i, S.r t i := by
      apply sum_le_sum
      intro t _
      apply le_trans (I.count_le t)
      have hd := dominance I.p I.c S.r S.init S.feasible t 0
      simpa only [excess, Nat.cast_zero, sub_zero, max_eq_left (S.left t _)] using hd
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      have hm : Antitone (fun t => S.r t i) :=
        antitone_nat_of_succ_le (fun u => (S.feasible u).mono i)
      have hb : ∀ t, S.r t i ≤ (I.p i : ℝ) := by
        intro t
        have h : S.r t i ≤ S.r 0 i := hm (Nat.zero_le t)
        rw [S.init] at h
        exact h
      have hs := sampling (I.p i) (S.C i) (by exact_mod_cast (I.sizes i).1)
        (fun t => S.r t i) hb (fun t => S.deadline t i) I.W
      rw [max_eq_left (S.nn i)] at hs
      exact hs

theorem factor (S : I.Comparison) : I.cost ≤ I.D * ∑ i, S.C i := by
  apply le_trans (I.strong S)
  rw [mul_sum]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (I.sizes i).2) (S.nn i)

-- The offline class can be any nonempty set of costs admitting these observations.
theorem upper (costs : Set ℝ) (hne : costs.Nonempty)
    (obs : ∀ x ∈ costs, ∃ S : I.Comparison, x = ∑ i, S.C i) (pos : 0 < I.D) :
    I.cost ≤ I.D * sInf costs := by
  have hd : (0 : ℝ) < I.D := by exact_mod_cast pos
  rw [mul_comm, ← div_le_iff₀ hd]
  apply le_csInf hne
  intro x hx
  obtain ⟨S, rfl⟩ := obs x hx
  rw [div_le_iff₀ hd, mul_comm]
  exact I.factor S

-- Continuous residual trajectories, without any discretization of completion.
structure Trajectory where
  r : ℝ → Jobs n → ℝ
  C : Jobs n → ℝ
  start : r 0 = realState I.p
  nn : ∀ i, 0 ≤ C i
  nonneg : ∀ u, 0 ≤ u → ∀ i, 0 ≤ r u i
  finished : ∀ u, 0 ≤ u → ∀ i, r u i = 0 ↔ C i ≤ u
  dec : ∀ u v, 0 ≤ u → u ≤ v → ∀ i, r v i ≤ r u i
  speed : ∀ u v, 0 ≤ u → u ≤ v → ∀ i, r u i - r v i ≤ v-u
  capacity : ∀ (t : ℕ) (u v : ℝ), t ≤ u → u ≤ v → v ≤ (t : ℝ)+1 →
    ∑ i, (r u i - r v i) ≤ I.c t * (v-u)

def observe (S : I.Trajectory) : I.Comparison where
  C := S.C
  r t := S.r t
  init := by simpa using S.start
  feasible t := by
    push_cast
    have hn : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hl : (t : ℝ) ≤ (t : ℝ)+1 := by linarith
    exact ⟨fun i => by simpa using S.speed t (t+1) hn hl i,
      by simpa using S.capacity t t (t+1) le_rfl hl le_rfl,
      S.dec t (t+1) hn hl⟩
  nn := S.nn
  left t := S.nonneg t (Nat.cast_nonneg _)
  deadline t i := by
    rcases le_total (S.C i) (t : ℝ) with h|h
    · rw [(S.finished _ (Nat.cast_nonneg _) i).mpr h]
      exact le_max_right _ _
    · have he := S.speed t (S.C i) (Nat.cast_nonneg _) h i
      rw [(S.finished _ (S.nn i) i).mpr le_rfl, sub_zero] at he
      exact he.trans (le_max_left _ _)

theorem continuousStrong (S : I.Trajectory) :
    I.cost ≤ ∑ i, (I.p i : ℝ) * S.C i := I.strong (I.observe S)

theorem competitive (offline : Set I.Trajectory) (hne : offline.Nonempty) (pos : 0 < I.D) :
    I.cost ≤ I.D * sInf ((fun S : I.Trajectory => ∑ i, S.C i) '' offline) := by
  refine I.upper _ (hne.image _) ?_ pos
  rintro _ ⟨S, _, rfl⟩
  exact ⟨I.observe S, rfl⟩

end Input
end OnlineScheduling
#print axioms OnlineScheduling.Input.online
#print axioms OnlineScheduling.Input.doneBy
#print axioms OnlineScheduling.Input.active
#print axioms OnlineScheduling.Input.counting
#print axioms OnlineScheduling.Input.count_le
#print axioms OnlineScheduling.sampling
#print axioms OnlineScheduling.Input.strong
#print axioms OnlineScheduling.Input.factor
#print axioms OnlineScheduling.Input.upper
#print axioms OnlineScheduling.Input.observe
#print axioms OnlineScheduling.Input.continuousStrong
#print axioms OnlineScheduling.Input.competitive
