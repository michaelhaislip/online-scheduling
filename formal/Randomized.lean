import Expectation

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OnlineScheduling
open Input Family

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Sanity check of the cost convention and inclusion of pure rules.
def pureRule {D : ℕ} (ν : Measure Ω) (g : Rule D) : RandomRule D ν :=
  onTape (fun _ => g) (fun _ _ => aemeasurable_const)

theorem pureCost {D n : ℕ} (g : Rule D) (I : Input n) (h : I.D = D) :
    expected (pureRule μ g) I h = ENNReal.ofReal (total (g.act I h)) := by
  change (∫⁻ _ : Ω, ENNReal.ofReal (total (g.act I h)) ∂μ) = _
  rw [lintegral_const, measure_univ, mul_one]

-- The test is on the expectations of the two fixed inputs. A pointwise
-- disjunction of failures on individual tapes would not justify this conclusion.
theorem expectedGap (F : Family) (g : RandomRule F.D μ) (w x y : ℝ)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (gap : charge F.D w x y < w * ((F.D : ℝ)*F.k)^2) :
    ENNReal.ofReal x < expected g F.A rfl ∨
    ENNReal.ofReal y < expected g F.B rfl := by
  have hd : (0 : ℝ) ≤ F.D := Nat.cast_nonneg _
  have hn : 0 ≤ charge F.D w x y := by
    have h := charge_mono hd hw hx hy
    simpa [charge] using h
  have strict := (ENNReal.ofReal_lt_ofReal_iff (hn.trans_lt gap)).mpr gap
  rw [realCharge hd hw hx hy] at strict
  by_contra! h
  exact strict.not_ge ((expectedBound F g w hw).trans
    (add_le_add (mul_le_mul_of_nonneg_left h.1 bot_le) (mul_le_mul_of_nonneg_left h.2 bot_le)))

-- The pair is selected using only T, R and b, even before the tape law.
theorem randomPair (T : ℕ) (R b : ℝ) (hr : 0 ≤ R) (hb : 0 ≤ b)
    (hlt : R < (T : ℝ)+1) :
    ∃ (k : ℕ) (hk : 0 < k), let F : Family := ⟨T,k,hk⟩
      ∀ {Ξ : Type u} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (g : RandomRule F.D ν),
        ENNReal.ofReal (R * total F.planA + b) < expected g F.A rfl ∨
        ENNReal.ofReal (R * total F.planB + b) < expected g F.B rfl := by
  obtain ⟨k,w,hk,hw,gap⟩ := large_instance (T+1 : ℕ) R b (by simp) hr (by simpa using hlt)
  refine ⟨k,hk,?_⟩
  intro F Ξ m ν prob g
  apply expectedGap F g w _ _ hw
  · exact add_nonneg (mul_nonneg hr (Finset.sum_nonneg fun i _ => F.planA.nn i)) hb
  · exact add_nonneg (mul_nonneg hr (Finset.sum_nonneg fun i _ => F.planB.nn i)) hb
  · rw [F.costA,F.costB]
    exact gap

-- Extended costs include infinite expectations. Truncating a negative target
-- at zero makes the asserted failure stronger.
theorem randomizedLower (D : ℕ) (hd : 1 ≤ D) (R b : ℝ) (hlt : R < D)
    (U : ∀ {n} (I : Input n), Set I.Trajectory)
    (admits : ∀ F : Family, F.D = D → F.planA ∈ U F.A ∧ F.planB ∈ U F.B)
    (g : RandomRule D μ) :
    ∃ (n : ℕ) (I : Input n) (h : I.D = D), 0 < n ∧
      ENNReal.ofReal (R * benchmark (U I) + b) < expected g I h := by
  cases D with
  | zero => omega
  | succ T =>
    have hl : max R 0 < (T : ℝ)+1 := by
      push_cast at hlt
      exact max_lt hlt (by linarith [Nat.cast_nonneg (α := ℝ) T])
    obtain ⟨k,hk,h⟩ := randomPair.{u} T (max R 0) (max b 0)
      (le_max_right _ _) (le_max_right _ _) hl
    let F : Family := ⟨T,k,hk⟩
    have hn : 0 < F.N := by rw [F.number]; exact Nat.mul_pos (Nat.succ_pos _) hk
    obtain ⟨ha,hb⟩ := admits F rfl
    rcases h μ g with hA|hB
    · exact ⟨F.N,F.A,rfl,hn,lt_of_le_of_lt
        (ENNReal.ofReal_mono (add_le_add (compare_plan ha R) (le_max_left b 0))) hA⟩
    · exact ⟨F.N,F.B,rfl,hn,lt_of_le_of_lt
        (ENNReal.ofReal_mono (add_le_add (compare_plan hb R) (le_max_left b 0))) hB⟩

theorem randomizedOpt (D : ℕ) (hd : 1 ≤ D) (R b : ℝ) (hlt : R < D)
    (g : RandomRule D μ) :
    ∃ (n : ℕ) (I : Input n) (h : I.D = D), 0 < n ∧
      ENNReal.ofReal (R * I.opt + b) < expected g I h := by
  simpa [benchmark, opt, Set.image_univ] using
    randomizedLower D hd R b hlt (fun _ => Set.univ) (by simp) g

end OnlineScheduling
#print axioms OnlineScheduling.pureCost
#print axioms OnlineScheduling.expectedGap
#print axioms OnlineScheduling.randomPair
#print axioms OnlineScheduling.randomizedLower
#print axioms OnlineScheduling.randomizedOpt
