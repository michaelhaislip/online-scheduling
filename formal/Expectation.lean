import Lower
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace OnlineScheduling
open Input

-- A failed run has infinite cost. No moment or sure-termination assumption.
def loss {n : ℕ} {I : Input n} : Option I.Trajectory → ℝ≥0∞
  | none => ∞
  | some S => ENNReal.ofReal (total S)

variable {Ω : Type*} [MeasurableSpace Ω]

-- One tape law across inputs. Only the necessary boundary condition is imposed.
-- Each pair and time can have its own exceptional null set.
structure RandomRule (D : ℕ) (μ : Measure Ω) where
  act : ∀ {n} (I : Input n), I.D = D → Ω → Option I.Trajectory
  measurable : ∀ {n} (I : Input n) (h : I.D = D),
    AEMeasurable (fun ω => loss (act I h ω)) μ
  causal : ∀ {n} (I J : Input n) (hi : I.D = D) (hj : J.D = D), I.p = J.p →
    I.m = J.m → ∀ t : ℕ, (∀ u < t, I.c u = J.c u) →
    ∀ᵐ ω ∂μ, ∀ A B, act I hi ω = some A → act J hj ω = some B → A.r t = B.r t

variable {μ : Measure Ω} {D : ℕ}

def expected (g : RandomRule D μ) {n : ℕ} (I : Input n) (h : I.D = D) : ℝ≥0∞ :=
  ∫⁻ ω, loss (g.act I h ω) ∂μ

-- A tape-indexed family of total deterministic policies induces this model.
def onTape (f : Ω → Rule D)
    (hm : ∀ {n} (I : Input n) (h : I.D = D),
      AEMeasurable (fun ω => loss (some ((f ω).act I h))) μ) : RandomRule D μ where
  act I h ω := some ((f ω).act I h)
  measurable := hm
  causal I J hi hj hp hm' t hist := by
    apply ae_of_all
    intro ω A B ha hb
    cases ha
    cases hb
    exact (f ω).causal I J hi hj hp hm' t hist

-- Direct adapter for policies whose boundary state reads the finite history
-- and tape. The history omits capacity t, which is revealed at that boundary.
-- The consistency condition only needs to hold on completed runs.
def fromHistory
    (out : ∀ {n} (I : Input n), I.D = D → Ω → Option I.Trajectory)
    (state : ∀ {n}, State n → ℕ → (t : ℕ) → (Fin t → ℕ) → Ω → Jobs n → ℝ)
    (hm : ∀ {n} (I : Input n) (h : I.D = D),
      AEMeasurable (fun ω => loss (out I h ω)) μ)
    (agree : ∀ {n} (I : Input n) (h : I.D = D) (t : ℕ),
      ∀ᵐ ω ∂μ, ∀ A, out I h ω = some A →
        A.r t = state I.p I.m t (fun i => I.c i.val) ω) : RandomRule D μ where
  act := out
  measurable := hm
  causal I J hi hj hp hm' t hist := by
    filter_upwards [agree I hi t, agree J hj t] with ω left right
    intro A B a b
    have same : (fun i : Fin t => I.c i.val) = (fun i : Fin t => J.c i.val) :=
      funext fun i => hist i.val i.isLt
    rw [left A a, right B b, hp, hm', same]

theorem randomCommon (F : Family) (g : RandomRule F.D μ) :
    ∀ᵐ ω ∂μ, ∀ A B, g.act F.A rfl ω = some A → g.act F.B rfl ω = some B →
      A.r F.T = B.r F.T := by
  apply g.causal F.A F.B rfl rfl rfl rfl F.T
  intro t h
  simp [Family.A, Family.B, Family.input, h]

def weightA (d w : ℝ) := (w+1)*w*(2*d)
def weightB (w : ℝ) := (w+1)*2

theorem charge_eq (d w x y : ℝ) :
    charge d w x y = weightA d w * x + weightB w * y := by
  unfold charge weightA weightB
  ring

theorem realCharge {d w x y : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (charge d w x y) =
      ENNReal.ofReal (weightA d w) * ENNReal.ofReal x +
      ENNReal.ofReal (weightB w) * ENNReal.ofReal y := by
  have ha : 0 ≤ weightA d w :=
    mul_nonneg (mul_nonneg (by linarith) hw) (by linarith)
  have hb : 0 ≤ weightB w := mul_nonneg (by linarith) (by norm_num)
  rw [charge_eq, ENNReal.ofReal_add (mul_nonneg ha hx) (mul_nonneg hb hy),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

theorem tapeBound (F : Family) (g : RandomRule F.D μ) (w : ℝ) (hw : 0 ≤ w) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal (w * ((F.D : ℝ)*F.k)^2) ≤
      ENNReal.ofReal (weightA F.D w) * loss (g.act F.A rfl ω) +
      ENNReal.ofReal (weightB w) * loss (g.act F.B rfl ω) := by
  filter_upwards [randomCommon F g] with ω same
  rcases hw.eq_or_lt with h|h
  · simp [← h]
  have hd : (0 : ℝ) < F.D := by exact_mod_cast Nat.succ_pos F.T
  have ha : 0 < weightA F.D w :=
    mul_pos (mul_pos (by linarith) h) (by linarith)
  have hb : 0 < weightB w := mul_pos (by linarith) (by norm_num)
  cases ea : g.act F.A rfl ω with
  | none => rw [loss, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']; simp
  | some A =>
    cases eb : g.act F.B rfl ω with
    | none => simp [loss, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne']
    | some B =>
      have he := ENNReal.ofReal_mono (combinePair F A B (same A B ea eb) w hw)
      rw [realCharge (x := total A) (y := total B) hd.le hw (Finset.sum_nonneg fun i _ => A.nn i)
        (Finset.sum_nonneg fun i _ => B.nn i)] at he
      exact he

variable [IsProbabilityMeasure μ]

theorem expectedBound (F : Family) (g : RandomRule F.D μ) (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal (w * ((F.D : ℝ)*F.k)^2) ≤
      ENNReal.ofReal (weightA F.D w) * expected g F.A rfl +
      ENNReal.ofReal (weightB w) * expected g F.B rfl := by
  have h := lintegral_mono_ae (tapeBound F g w hw)
  rw [lintegral_const, measure_univ, mul_one,
      lintegral_add_left' ((g.measurable F.A rfl).const_mul _),
      lintegral_const_mul'' _ (g.measurable F.A rfl),
      lintegral_const_mul'' _ (g.measurable F.B rfl)] at h
  exact h

end OnlineScheduling
#print axioms OnlineScheduling.onTape
#print axioms OnlineScheduling.fromHistory
#print axioms OnlineScheduling.randomCommon
#print axioms OnlineScheduling.realCharge
#print axioms OnlineScheduling.tapeBound
#print axioms OnlineScheduling.expectedBound
