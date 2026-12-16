import Randomized
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Finset
noncomputable section
namespace OnlineScheduling
open Input

abbrev Model := ∀ {n : ℕ} (I : Input n), Set I.Trajectory

-- A fixed binary rate per job throughout each slot.
def whole : Model := fun I => {S | ∀ t : ℕ, ∃ a : Jobs _ → ℝ,
    (∀ i, a i = 0 ∨ a i = 1) ∧ (∑ i, a i) ≤ (I.c t : ℝ) ∧
    ∀ u v : ℝ, t ≤ u → u ≤ v → v ≤ (t : ℝ)+1 →
      ∀ i, S.r u i - S.r v i = a i * (v-u)}

-- Measurable busy times within each slot. The job is either running or idle.
-- Only the restriction of each E i to [t,t+1) is relevant.
def preemptive : Model := fun I => {S | ∀ t : ℕ, ∃ E : Jobs _ → Set ℝ,
    (∀ i, MeasurableSet (E i)) ∧
    (∀ x ∈ Set.Ico (t : ℝ) (t+1), (∑ i, (E i).indicator (fun _ => (1 : ℝ)) x) ≤ I.c t) ∧
    ∀ u v : ℝ, t ≤ u → u ≤ v → v ≤ (t : ℝ)+1 →
      ∀ i, S.r u i - S.r v i = volume.real (Set.Ico u v ∩ E i)}

def Covers (U : Model) := ∀ {n : ℕ} (I : Input n), whole I ⊆ U I

theorem whole_covers : Covers whole := fun _ => Set.Subset.rfl

theorem preemptive_covers : Covers preemptive := by
  intro n I S hs t
  obtain ⟨a,bin,cap,work⟩ := hs t
  let E : Jobs n → Set ℝ := fun i => if a i = 1 then Set.univ else ∅
  refine ⟨E, ?_, ?_, ?_⟩
  · intro i
    unfold E
    split <;> simp
  · intro x _
    apply le_trans _ cap
    apply sum_le_sum
    intro i _
    rcases bin i with h|h <;> simp [E,h]
  · intro u v lo h hi i
    rw [work u v lo h hi i]
    rcases bin i with ha|ha
    · simp [E,ha,Measure.real]
    · simp [E,ha,Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h)]

variable {n : ℕ}

theorem wholeLRPT (I : Input n) : I.witness ∈ whole I := by
  intro t
  refine ⟨fun i => if i ∈ I.crew t then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> simp
  · rw [sum_boole]
    simp only [filter_mem_eq_inter, univ_inter]
    exact Nat.cast_le.mpr (I.legal t).1
  · intro u v lo h hi i
    change I.path u i - I.path v i = _
    rw [I.localPath t u lo (h.trans hi), I.localPath t v (lo.trans h) hi]
    unfold piece
    dsimp only
    split <;> linarith

theorem blockService (s p t : ℕ) (u v : ℝ) (lo : (t : ℝ) ≤ u) (h : u ≤ v)
    (hi : v ≤ (t : ℝ)+1) :
    remWork s p u - remWork s p v = busy s p t * (v-u) := by
  apply le_antisymm (slotCharge s p t u v lo h hi)
  unfold busy
  split
  · rename_i hb
    have hs : (s : ℝ) ≤ t := by exact_mod_cast hb.1
    have ht : (t : ℝ)+1 ≤ (s : ℝ)+p := by exact_mod_cast hb.2
    unfold remWork
    rw [max_eq_left (by linarith : 0 ≤ (s : ℝ)+p-u),
        max_eq_left (by linarith : 0 ≤ (s : ℝ)+p-v),
        min_eq_right (by linarith : (s : ℝ)+p-u ≤ p),
        min_eq_right (by linarith : (s : ℝ)+p-v ≤ p)]
    linarith
  · rw [zero_mul]
    exact sub_nonneg.mpr (unitSpeed s p u v h).1

theorem wholeBlocks (I : Input n) (s : Jobs n → ℕ)
    (legal : ∀ t, ∑ i, busy (s i) (I.p i) t ≤ I.c t) :
    I.blocks s legal ∈ whole I := by
  intro t
  refine ⟨fun i => busy (s i) (I.p i) t, ?_, legal t, ?_⟩
  · intro i
    dsimp only [busy]
    split <;> simp
  · exact fun u v lo h hi i => blockService _ _ t u v lo h hi

theorem Covers.plans {U : Model} (hu : Covers U) (F : Family) :
    F.planA ∈ U F.A ∧ F.planB ∈ U F.B :=
  ⟨hu F.A (wholeBlocks _ _ F.loadA), hu F.B (wholeBlocks _ _ F.loadB)⟩

theorem Covers.nonempty {U : Model} (hu : Covers U) (I : Input n) :
    (U I).Nonempty := ⟨I.witness, hu I (wholeLRPT I)⟩

theorem benchmark_pos {U : Model} (hu : Covers U) (I : Input n) (hn : 0 < n) :
    0 < benchmark (U I) := by
  apply lt_of_lt_of_le zero_lt_one
  apply le_csInf ((hu.nonempty I).image _)
  rintro _ ⟨S,_,rfl⟩
  let i : Jobs n := ⟨0,hn⟩
  have hi := S.speed 0 (S.C i) le_rfl (S.nn i) i
  rw [S.start, (S.finished _ (S.nn i) i).mpr le_rfl, sub_zero, sub_zero] at hi
  have hp : (1 : ℝ) ≤ realState I.p i := by
    unfold realState
    exact_mod_cast (I.sizes i).1
  exact (hp.trans hi).trans (single_le_sum (f := S.C) (fun j _ => S.nn j) (mem_univ i))

end OnlineScheduling
#print axioms OnlineScheduling.preemptive_covers
#print axioms OnlineScheduling.wholeLRPT
#print axioms OnlineScheduling.blockService
#print axioms OnlineScheduling.wholeBlocks
#print axioms OnlineScheduling.Covers.plans
#print axioms OnlineScheduling.benchmark_pos
