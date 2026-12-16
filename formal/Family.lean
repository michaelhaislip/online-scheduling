import Tail
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

open Finset
noncomputable section
namespace OnlineScheduling

-- A deterministic rule for one fixed maximum length, across all sizes.
structure Rule (D : ℕ) where
  act : ∀ {n} (I : Input n), I.D = D → I.Trajectory
  causal : ∀ {n} (I J : Input n) (hi : I.D = D) (hj : J.D = D), I.p = J.p →
    I.m = J.m → ∀ t : ℕ, (∀ u < t, I.c u = J.c u) →
      (act I hi).r t = (act J hj).r t

-- T = D - 1. Labels distinguish k long jobs and T batches of k short jobs.
structure Family where
  T : ℕ
  k : ℕ
  hk : 0 < k

namespace Family
variable (F : Family)

abbrev D := F.T + 1
abbrev Label := Fin F.k ⊕ (Fin F.T × Fin F.k)
abbrev N := Fintype.card F.Label
def idx : F.Label ≃ Jobs F.N := Fintype.equivFin _
def len : F.Label → ℕ := Sum.elim (fun _ => F.D) (fun _ => 1)
def size : State F.N := fun i => F.len (F.idx.symm i)

theorem number : F.N = F.D * F.k := by
  simp [N, Label, D, add_mul, add_comm]

theorem splitSum (f : Jobs F.N → ℝ) :
    ∑ i, f i = (∑ i, f (F.idx (.inl i))) +
      ∑ t, ∑ j, f (F.idx (.inr (t,j))) := by
  rw [← F.idx.sum_comp f, Fintype.sum_sum_type, Fintype.sum_prod_type]

def input (a : Bool) : Input F.N where
  p := F.size
  D := F.D
  m := F.D * F.k
  c t := if t < F.T then F.k else if a = true ∧ t = F.T then F.D * F.k else 1
  sizes i := by
    unfold size
    cases F.idx.symm i <;> simp [len, D]
  caps t := by
    have := F.hk
    have e : F.k ≤ F.D * F.k := by rw [D, add_mul, one_mul]; omega
    split_ifs <;> omega

abbrev A := F.input true
abbrev B := F.input false

theorem common (g : Rule F.D) :
    (g.act F.A rfl).r F.T = (g.act F.B rfl).r F.T := by
  apply g.causal F.A F.B rfl rfl rfl rfl F.T
  intro t h
  simp [A, B, input, h]

theorem initial (a : Bool) (S : (F.input a).Trajectory) :
    ∑ i, S.r 0 i = (F.D : ℝ)*F.k + (F.T : ℝ)*F.k := by
  rw [S.start, F.splitSum]
  simp [realState, input, size, len, mul_comm]

def mass (r : Jobs F.N → ℝ) := ∑ i, min (r i) 1

theorem massBounds (a : Bool) (S : (F.input a).Trajectory) :
    0 ≤ F.mass (S.r F.T) ∧ F.mass (S.r F.T) ≤ (F.D : ℝ)*F.k := by
  constructor
  · exact sum_nonneg fun i _ => le_min (S.nonneg _ (Nat.cast_nonneg _) i) zero_le_one
  · calc
      _ ≤ ∑ _i : Jobs F.N, (1 : ℝ) := sum_le_sum fun i _ => min_le_right _ _
      _ = _ := by simp [Jobs, F.number]

-- P from the analytical proof is exactly the total short-job service.
theorem shortWork (a : Bool) (S : (F.input a).Trajectory) :
    (F.D : ℝ)*F.k - F.mass (S.r F.T) =
    ∑ t, ∑ j, (1 - S.r F.T (F.idx (.inr (t,j)))) := by
  have hL (i : Fin F.k) : 1 ≤ S.r F.T (F.idx (.inl i)) := by
    have h := S.speed 0 F.T le_rfl (Nat.cast_nonneg _) (F.idx (.inl i))
    rw [S.start] at h
    simp [realState, input, size, len, D] at h
    linarith
  have hS (t : Fin F.T) (j : Fin F.k) : S.r F.T (F.idx (.inr (t,j))) ≤ 1 := by
    have h := S.dec 0 F.T le_rfl (Nat.cast_nonneg _) (F.idx (.inr (t,j)))
    rw [S.start] at h
    simpa [realState, input, size, len] using h
  unfold mass
  rw [F.splitSum]
  simp only [min_eq_right (hL _), min_eq_left (hS _ _), sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, D, Nat.cast_add, Nat.cast_one]
  ring

theorem lowerA (S : F.A.Trajectory) :
    ((F.D : ℝ)*F.k - F.mass (S.r F.T))^2 ≤ 2 * (F.D : ℝ) * Input.total S := by
  have pre := Input.interval S 0 F.T F.k (Nat.zero_le _) (by
    intro t _ h
    simp [A, input, h])
  rw [sum_sub_distrib, Nat.cast_zero, F.initial true S] at pre
  have recovery : ∑ i, S.r F.T i ≤ F.mass (S.r F.T) + ∑ i, S.r F.D i := by
    unfold mass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hn := S.nonneg F.D (Nat.cast_nonneg _) i
    have h := S.speed F.T F.D (Nat.cast_nonneg _) (by simp [D]) i
    have hd : (F.D : ℝ) = (F.T : ℝ) + 1 := by simp [D]
    rcases le_total (S.r F.T i) 1 with hl|hl
    · rw [min_eq_left hl]; linarith
    · rw [min_eq_right hl]; linarith
  have e : (F.D : ℝ)*F.k - F.mass (S.r F.T) ≤ ∑ i, S.r F.D i := by linarith
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr (F.massBounds true S).2) e 2)
  apply Input.tail S F.D _ _ _ (S.nonneg _ (Nat.cast_nonneg _)) _ (fun _ => le_rfl)
  · intro t ht
    unfold D at ht
    simp [A, input, show ¬t < F.T by omega, show t ≠ F.T by omega]
  · intro i
    have h := S.dec 0 F.D le_rfl (Nat.cast_nonneg _) i
    rw [S.start] at h
    exact h.trans (Nat.cast_le.mpr (F.A.sizes i).2)

theorem lowerB (S : F.B.Trajectory) :
    (F.mass (S.r F.T))^2 ≤ 2 * Input.total S := by
  simpa only [mul_one, mass] using
    (Input.tail S F.T (by intro t ht; simp [B, input, not_lt.mpr ht])
      (fun i => min (S.r F.T i) 1) 1
      (fun i => le_min (S.nonneg _ (Nat.cast_nonneg _) i) zero_le_one)
      (fun _ => min_le_right _ _) (fun _ => min_le_left _ _))

end Family
end OnlineScheduling
#print axioms OnlineScheduling.Family.common
#print axioms OnlineScheduling.Family.shortWork
#print axioms OnlineScheduling.Family.lowerA
#print axioms OnlineScheduling.Family.lowerB
