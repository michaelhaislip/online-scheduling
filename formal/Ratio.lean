import Service

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OnlineScheduling
open Input

variable {n D : ℕ} {U : Model}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- The lower bounds need only agreement at integer boundaries. For the actual
-- policy classes require the entire service path during the revealed slot.
def SameSlot (I J : Input n) (t : ℕ) :=
  I.p = J.p ∧ I.m = J.m ∧ ∀ u ≤ t, I.c u = J.c u

def Agree {I J : Input n} (S : I.Trajectory) (Q : J.Trajectory) (t : ℕ) :=
  ∀ v : ℝ, t ≤ v → v ≤ (t : ℝ)+1 → S.r v = Q.r v

def Legal (U : Model) (g : Rule D) : Prop :=
  (∀ {n} (I : Input n) (h : I.D = D), g.act I h ∈ U I) ∧
  ∀ {n} (I J : Input n) (hi : I.D = D) (hj : J.D = D) (t : ℕ),
    SameSlot I J t → Agree (g.act I hi) (g.act J hj) t

def RandomLegal (U : Model) (g : RandomRule D μ) : Prop :=
  (∀ {n} (I : Input n) (h : I.D = D),
    ∀ᵐ ω ∂μ, ∀ S, g.act I h ω = some S → S ∈ U I) ∧
  ∀ {n} (I J : Input n) (hi : I.D = D) (hj : J.D = D) (t : ℕ), SameSlot I J t →
    ∀ᵐ ω ∂μ, ∀ S Q, g.act I hi ω = some S → g.act J hj ω = some Q → Agree S Q t

theorem lrptLegal (hu : Covers U) (D : ℕ) : Legal U (slotwise D) := by
  constructor
  · intro n I h
    exact hu I (wholeLRPT I)
  intro n I J hi hj t h v lo up
  obtain ⟨hp,_,hc⟩ := h
  have he : I.R t = J.R t := by
    have e := I.online J.c t (fun u lt => hc u lt.le)
    rw [hp] at e
    exact e
  have ec : I.crew t = J.crew t := by
    unfold crew
    rw [he, hc t le_rfl]
  funext i
  change I.path v i = J.path v i
  rw [I.localPath t v lo up, J.localPath t v lo up]
  unfold piece
  rw [ec, he]

theorem pureLegal {g : Rule D} (hg : Legal U g) : RandomLegal U (pureRule μ g) := by
  constructor
  · intro n I h
    apply ae_of_all
    intro ω S e
    change some (g.act I h) = some S at e
    cases e
    exact hg.1 I h
  intro n I J hi hj t hist
  apply ae_of_all
  intro ω S Q a b
  change some (g.act I hi) = some S at a
  change some (g.act J hj) = some Q at b
  cases a
  cases b
  exact hg.2 I J hi hj t hist

-- Supremum over arbitrary finite nonempty job sets. Input includes m, the
-- complete infinite capacity profile, job sizes and the proof of feasibility.
abbrev Score (D : ℕ) := ∀ (n : ℕ) (I : Input n), I.D = D → ℝ≥0∞

def worst (U : Model) (D : ℕ) (f : Score D) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (I : Input n) (h : I.D = D),
    f n I h / ENNReal.ofReal (benchmark (U I))

def detScore (g : Rule D) : Score D := fun _ I h => ENNReal.ofReal (total (g.act I h))
def randScore (g : RandomRule D μ) : Score D := fun _ I h => expected g I h

def detValue (U : Model) (D : ℕ) : ℝ≥0∞ :=
  ⨅ (g : Rule D) (_ : Legal U g), worst U D (detScore g)

def randValue (U : Model) (D : ℕ) (ν : Measure Ω) : ℝ≥0∞ :=
  ⨅ (g : RandomRule D ν) (_ : RandomLegal U g), worst U D (randScore g)

theorem worst_le_iff (hu : Covers U) (f : Score D) (R : ℝ) (hr : 0 ≤ R) :
    worst U D f ≤ ENNReal.ofReal R ↔
    ∀ (n : ℕ), 0 < n → ∀ (I : Input n) (h : I.D = D),
      f n I h ≤ ENNReal.ofReal (R * benchmark (U I)) := by
  simp only [worst, iSup_le_iff]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  apply forall_congr'
  intro I
  apply forall_congr'
  intro h
  have pos := ENNReal.ofReal_pos.mpr (benchmark_pos hu I hn)
  rw [ENNReal.div_le_iff pos.ne' ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hr]

theorem lrptUpper (hu : Covers U) (hd : 1 ≤ D) :
    worst U D (detScore (slotwise D)) ≤ ENNReal.ofReal D := by
  apply (worst_le_iff hu _ _ (Nat.cast_nonneg D)).mpr
  intro n hn I h
  subst D
  exact ENNReal.ofReal_mono (I.competitive (U I) (hu.nonempty I) hd)

theorem detLower (hu : Covers U) (hd : 1 ≤ D) (g : Rule D) :
    ENNReal.ofReal D ≤ worst U D (detScore g) := by
  by_contra! h
  obtain ⟨R,hr,hlt,hD⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have pos : (0 : ℝ) < D := by exact_mod_cast hd
  obtain ⟨n,I,hi,hn,bad⟩ := deterministicLower D hd R 0
    ((ENNReal.ofReal_lt_ofReal_iff pos).mp hD) U (fun F _ => hu.plans F) g
  rw [add_zero] at bad
  have bound := (worst_le_iff hu _ _ hr).mp hlt.le n hn I hi
  exact bad.not_ge ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hr (benchmark_pos hu I hn).le)).mp bound)

theorem exactDet (hu : Covers U) (hd : 1 ≤ D) :
    detValue U D = D := by
  rw [← ENNReal.ofReal_natCast]
  apply le_antisymm
  · exact iInf_le_of_le (slotwise D) (iInf_le_of_le (lrptLegal hu D) (lrptUpper hu hd))
  · exact le_iInf fun g => le_iInf fun _ => detLower hu hd g

variable [IsProbabilityMeasure μ]

theorem randLower (hu : Covers U) (hd : 1 ≤ D) (g : RandomRule D μ) :
    ENNReal.ofReal D ≤ worst U D (randScore g) := by
  by_contra! h
  obtain ⟨R,hr,hlt,hD⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have pos : (0 : ℝ) < D := by exact_mod_cast hd
  obtain ⟨n,I,hi,hn,bad⟩ := randomizedLower D hd R 0
    ((ENNReal.ofReal_lt_ofReal_iff pos).mp hD) U (fun F _ => hu.plans F) g
  rw [add_zero] at bad
  exact bad.not_ge ((worst_le_iff hu _ _ hr).mp hlt.le n hn I hi)

theorem exactRand (hu : Covers U) (hd : 1 ≤ D) :
    randValue U D μ = D := by
  rw [← ENNReal.ofReal_natCast]
  apply le_antisymm
  · refine iInf_le_of_le (pureRule μ (slotwise D))
      (iInf_le_of_le (pureLegal (lrptLegal hu D)) ?_)
    have eq : randScore (pureRule μ (slotwise D)) = detScore (slotwise D) := by
      funext n I h
      exact pureCost _ _ _
    rw [eq]
    exact lrptUpper hu hd
  · exact le_iInf fun g => le_iInf fun _ => randLower hu hd g

-- Both sides use the same schedule class. The tape law is arbitrary.
theorem scheduling (D : ℕ) (hd : 1 ≤ D) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    detValue preemptive D = D ∧ randValue preemptive D ν = D ∧
    detValue whole D = D ∧ randValue whole D ν = D :=
  ⟨exactDet preemptive_covers hd, exactRand preemptive_covers hd,
    exactDet whole_covers hd, exactRand whole_covers hd⟩

end OnlineScheduling
#print axioms OnlineScheduling.lrptLegal
#print axioms OnlineScheduling.pureLegal
#print axioms OnlineScheduling.worst_le_iff
#print axioms OnlineScheduling.lrptUpper
#print axioms OnlineScheduling.detLower
#print axioms OnlineScheduling.exactDet
#print axioms OnlineScheduling.randLower
#print axioms OnlineScheduling.exactRand
#print axioms OnlineScheduling.scheduling
