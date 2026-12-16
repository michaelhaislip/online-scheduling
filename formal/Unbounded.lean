import Ratio

open MeasureTheory
noncomputable section
namespace OnlineScheduling
open Input
universe u

-- The bound D can even be announced and the rule reselected for every D.
-- An algorithm for unbounded lengths restricts to such a family by ignoring D.
theorem noUniformConstant (R b : ℝ) :
    ∃ D : ℕ, 1 ≤ D ∧ R < D ∧ ∀ U : Model, Covers U →
      (∀ g : Rule D, ∃ (n : ℕ) (I : Input n) (h : I.D = D), 0 < n ∧
        R * benchmark (U I) + b < total (g.act I h)) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (g : RandomRule D μ), ∃ (n : ℕ) (I : Input n) (h : I.D = D), 0 < n ∧
        ENNReal.ofReal (R * benchmark (U I) + b) < expected g I h) := by
  obtain ⟨D,h⟩ := exists_nat_gt (max R 0)
  obtain ⟨hr,hp⟩ := max_lt_iff.mp h
  have hd : 1 ≤ D := by exact_mod_cast hp
  refine ⟨D,hd,hr,?_⟩
  intro U hu
  constructor
  · exact deterministicLower D hd R b hr U (fun F _ => hu.plans F)
  · intro Ω m μ prob g
    exact randomizedLower D hd R b hr U (fun F _ => hu.plans F) g

-- Explicit negations. The tape space and law may vary with the announced bound.
theorem unboundedDet {U : Model} (hu : Covers U) :
    ¬ ∃ R b : ℝ, ∀ D : ℕ, 1 ≤ D → ∃ g : Rule D,
      ∀ (n : ℕ) (I : Input n) (h : I.D = D), 0 < n →
        total (g.act I h) ≤ R * benchmark (U I) + b := by
  rintro ⟨R,b,uniform⟩
  obtain ⟨D,hd,_,fails⟩ := noUniformConstant.{0} R b
  obtain ⟨g,hg⟩ := uniform D hd
  obtain ⟨n,I,h,hn,bad⟩ := (fails U hu).1 g
  exact bad.not_ge (hg n I h hn)

theorem unboundedRand {U : Model} (hu : Covers U) :
    ¬ ∃ R b : ℝ, ∀ D : ℕ, 1 ≤ D →
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (g : RandomRule D μ),
      ∀ (n : ℕ) (I : Input n) (h : I.D = D), 0 < n →
        expected g I h ≤ ENNReal.ofReal (R * benchmark (U I) + b) := by
  rintro ⟨R,b,uniform⟩
  obtain ⟨D,hd,_,fails⟩ := noUniformConstant.{u} R b
  obtain ⟨Ω,m,μ,prob,g,hg⟩ := uniform D hd
  obtain ⟨n,I,h,hn,bad⟩ := (fails U hu).2 μ g
  exact bad.not_ge (hg n I h hn)

end OnlineScheduling
#print axioms OnlineScheduling.noUniformConstant
#print axioms OnlineScheduling.unboundedDet
#print axioms OnlineScheduling.unboundedRand
