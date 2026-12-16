import Ratio
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OnlineScheduling
open Input Family

-- An explicit, deliberately loose coefficient for the one-sided rate only.
def overhead (d : ℝ) := 2*d^3 + d^2 + 2*d
def rateConstant (d : ℝ) := d + 2*overhead d + 1

theorem rateGap (d k : ℝ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (R : ℝ) (hR : R = d - rateConstant d / Real.sqrt k) (hr : 0 ≤ R) :
    charge d (Real.sqrt k) (R*(d^2*k)) (R*serialCost d k) <
      Real.sqrt k * (d*k)^2 := by
  let s := Real.sqrt k
  have ss : s^2 = k := Real.sq_sqrt (by linarith)
  have hs : 1 ≤ s := by nlinarith [Real.sqrt_nonneg k, show 0 ≤ s from Real.sqrt_nonneg _]
  have h0 : 0 < d := by linarith
  have hh : 0 ≤ overhead d := by unfold overhead; positivity
  have hc : 0 < rateConstant d := by unfold rateConstant; linarith
  have sp : 0 < s := by linarith
  have hEq : (d-R)*s = rateConstant d := by
    rw [hR, sub_sub_cancel]
    exact div_mul_cancel₀ _ sp.ne'
  have le : R ≤ d := by nlinarith
  have hcoef : 2*s*d^3 + d^2 + 2*d - 2 ≤ s * overhead d := by
    unfold overhead
    linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ d^2 + 2*d)]
  have he : (s+1)*R ≤ 2*s*d :=
    mul_le_mul (by linarith) le hr (by positivity)
  have extra : (s+1)*R*((2*s*d^3 + d^2 + 2*d - 2)*k) ≤ 2*overhead d*d*k^2 := by
    calc
      _ ≤ (s+1)*R*(s*overhead d*k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (by linarith)) (by positivity)
      _ ≤ 2*s*d*(s*overhead d*k) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = 2*overhead d*d*k^2 := by
        rw [show 2*s*d*(s*overhead d*k) = 2*overhead d*d*s^2*k by ring, ss]
        ring
  have main : (s+1)*R + 2*overhead d < s*d := by
    unfold rateConstant at hEq
    linarith
  have key := mul_lt_mul_of_pos_right main (by positivity : 0 < d*k^2)
  change charge d s _ _ < s * _
  unfold charge serialCost
  linarith only [extra, key]

theorem ratePositive (d : ℝ) (hd : 1 ≤ d) : 0 < rateConstant d := by
  unfold rateConstant overhead
  have : 0 < d := by linarith
  positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- One of the original two inputs attains this lower bound in expectation.
theorem quantitative {U : Model} (hu : Covers U) (F : Family) (g : RandomRule F.D μ) :
    ENNReal.ofReal ((F.D : ℝ) - rateConstant F.D / Real.sqrt F.k) ≤
      max (expected g F.A rfl / ENNReal.ofReal (benchmark (U F.A)))
          (expected g F.B rfl / ENNReal.ofReal (benchmark (U F.B))) := by
  let R := (F.D : ℝ) - rateConstant F.D / Real.sqrt F.k
  by_cases hr : 0 ≤ R
  · have hn : 0 < F.N := by rw [F.number]; exact Nat.mul_pos (Nat.succ_pos _) F.hk
    have hd : (1 : ℝ) ≤ F.D := by exact_mod_cast Nat.succ_pos F.T
    have hk : (1 : ℝ) ≤ F.k := by exact_mod_cast F.hk
    have gap := rateGap F.D F.k hd hk R rfl hr
    rw [← F.costA, ← F.costB] at gap
    have h := expectedGap F g _ _ _ (Real.sqrt_nonneg _)
      (mul_nonneg hr (Finset.sum_nonneg fun i _ => F.planA.nn i))
      (mul_nonneg hr (Finset.sum_nonneg fun i _ => F.planB.nn i)) gap
    have transfer (I : Input F.N) (S : I.Trajectory) (mem : S ∈ U I)
        (x : ℝ≥0∞) (hx : ENNReal.ofReal (R * total S) < x) :
        ENNReal.ofReal R ≤ x / ENNReal.ofReal (benchmark (U I)) := by
      have hb := ENNReal.ofReal_pos.mpr (benchmark_pos hu I hn)
      apply (ENNReal.le_div_iff_mul_le (Or.inl hb.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
      rw [← ENNReal.ofReal_mul hr]
      exact (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left (benchmark_le mem) hr)).trans hx.le
    rcases h with ha|hb
    · exact le_max_of_le_left (transfer F.A F.planA (hu.plans F).1 _ ha)
    · exact le_max_of_le_right (transfer F.B F.planB (hu.plans F).2 _ hb)
  · change ENNReal.ofReal R ≤ _
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hr)]
    exact bot_le

end OnlineScheduling
#print axioms OnlineScheduling.rateGap
#print axioms OnlineScheduling.ratePositive
#print axioms OnlineScheduling.quantitative
