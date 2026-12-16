import Family

open Finset
noncomputable section
namespace OnlineScheduling

-- A contiguous whole-slot schedule. Every job occupies [s, s+p).
def busy (s p t : ℕ) : ℝ := if s ≤ t ∧ t < s+p then 1 else 0

def remWork (s p : ℕ) (u : ℝ) : ℝ :=
  min (p : ℝ) (max ((s : ℝ) + p - u) 0)

theorem unitSpeed (s p : ℕ) (u v : ℝ) (h : u ≤ v) :
    remWork s p v ≤ remWork s p u ∧ remWork s p u - remWork s p v ≤ v-u := by
  unfold remWork
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem slotCharge (s p t : ℕ) (u v : ℝ) (lo : (t : ℝ) ≤ u) (h : u ≤ v)
    (hi : v ≤ (t : ℝ)+1) :
    remWork s p u - remWork s p v ≤ busy s p t * (v-u) := by
  unfold busy
  split
  · rw [one_mul]
    exact (unitSpeed s p u v h).2
  · rename_i hn
    rw [zero_mul]
    unfold remWork
    rcases lt_or_ge t s with ht|ht
    · have hh : (t : ℝ)+1 ≤ s := by exact_mod_cast ht
      rw [min_eq_left (le_trans (by linarith) (le_max_left _ _)),
          min_eq_left (le_trans (by linarith) (le_max_left _ _))]
      simp
    · have hh : (s : ℝ)+p ≤ t := by exact_mod_cast (show s+p ≤ t by omega)
      rw [max_eq_right (by linarith : (s : ℝ)+p-u ≤ 0),
          max_eq_right (by linarith : (s : ℝ)+p-v ≤ 0)]
      simp

namespace Input
variable {n : ℕ} (I : Input n)

def blocks (s : Jobs n → ℕ) (legal : ∀ t, ∑ i, busy (s i) (I.p i) t ≤ I.c t) :
    I.Trajectory where
  C i := (s i : ℝ) + I.p i
  r u i := remWork (s i) (I.p i) u
  start := by
    funext i
    unfold remWork realState
    exact min_eq_left ((by linarith [Nat.cast_nonneg (α := ℝ) (s i)] :
      (I.p i : ℝ) ≤ s i + (I.p i : ℝ) - 0).trans (le_max_left _ _))
  nn i := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  nonneg _ _ _ := le_min (Nat.cast_nonneg _) (le_max_right _ _)
  finished u _ i := by
    have hp : (1 : ℝ) ≤ I.p i := by exact_mod_cast (I.sizes i).1
    unfold remWork
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> intro <;> linarith
  dec u v _ h i := (unitSpeed _ _ u v h).1
  speed u v _ h i := (unitSpeed _ _ u v h).2
  capacity t u v lo h hi := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (legal t) (sub_nonneg.mpr h))
    rw [sum_mul]
    exact sum_le_sum fun i _ => slotCharge _ _ _ _ _ lo h hi

def opt := sInf (Set.range fun S : I.Trajectory => total S)

theorem opt_le (S : I.Trajectory) : I.opt ≤ total S := by
  apply csInf_le _ (Set.mem_range_self S)
  refine ⟨0, ?_⟩
  rintro _ ⟨Q,rfl⟩
  exact sum_nonneg (fun i _ => Q.nn i)

end Input

namespace Family
variable (F : Family)

def startA : F.Label → ℕ := Sum.elim (fun _ => 0) (fun _ => F.T)
def startB : F.Label → ℕ := Sum.elim (fun i => F.T + F.D * i.val) (fun b => b.1.val)

theorem loadA (t : ℕ) : ∑ i, busy (F.startA (F.idx.symm i)) (F.A.p i) t ≤ F.A.c t := by
  rw [F.splitSum]
  simp only [A, input, size, Equiv.symm_apply_apply, startA, len, Sum.elim_inl,
    Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases lt_trichotomy t F.T with h|h|h
  · simp [busy, D, h, not_le.mpr h, show t < F.T+1 by omega]
  · subst t
    simp [busy, D]
    linarith
  · simp [busy, D, h.ne', h.not_gt, show ¬t < F.T+1 by omega]

theorem atMostOne {q : ℕ} (s : Fin q → ℕ) (p t : ℕ)
    (sep : ∀ i j, i < j → s i + p ≤ s j) :
    ∑ i, busy (s i) p t ≤ 1 := by
  by_cases e : ∃ i, s i ≤ t ∧ t < s i + p
  · obtain ⟨i, hi⟩ := e
    rw [sum_eq_single i]
    · simp [busy, hi]
    · intro j _ hji
      unfold busy
      rw [ite_eq_right]
      rcases lt_or_gt_of_ne hji with h|h
      · have := sep j i h
        omega
      · have := sep i j h
        omega
    · simp
  · have hz : ∀ i, busy (s i) p t = 0 := fun i => ite_eq_right (fun h => e ⟨i,h⟩)
    simp [hz]

theorem loadB (t : ℕ) : ∑ i, busy (F.startB (F.idx.symm i)) (F.B.p i) t ≤ F.B.c t := by
  rw [F.splitSum]
  simp only [B, input, size, Equiv.symm_apply_apply, startB, len, Sum.elim_inl,
    Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Bool.false_eq_true,
    false_and, ite_false, ← mul_sum]
  by_cases h : t < F.T
  · have hz (i : Fin F.k) : busy (F.T + F.D * i.val) F.D t = 0 := ite_eq_right (by omega)
    have hs := atMostOne (fun i : Fin F.T => i.val) 1 t (by intro i j h; exact h)
    simp only [hz, sum_const_zero, zero_add, ite_eq_left h]
    simpa using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) F.k)
  · have hz (i : Fin F.T) : busy i.val 1 t = 0 := ite_eq_right (by omega)
    simp only [hz, sum_const_zero, mul_zero, add_zero, ite_eq_right h, Nat.cast_one]
    apply atMostOne (fun i : Fin F.k => F.T + F.D * i.val) F.D t
    intro i j hij
    have he := Nat.mul_le_mul_left F.D (show i.val+1 ≤ j.val from hij)
    rw [Nat.mul_add, Nat.mul_one] at he
    omega

def planA := F.A.blocks (fun i => F.startA (F.idx.symm i)) F.loadA
def planB := F.B.blocks (fun i => F.startB (F.idx.symm i)) F.loadB

theorem costA : Input.total F.planA = (F.D : ℝ)^2 * F.k := by
  have he (i : Jobs F.N) : F.planA.C i = F.D := by
    change (F.startA (F.idx.symm i) : ℝ) + F.size i = _
    unfold size
    cases F.idx.symm i <;> simp [startA,len,D]
  unfold Input.total
  simp [he, Jobs, F.number]
  ring

theorem triangular (n : ℕ) : ∑ i : Fin n, ((i.val : ℝ) + 1) = (n : ℝ)*(n+1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1)]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

def serialCost (d k : ℝ) := k*d*(d-1)/2 + k*(d-1) + d*k*(k+1)/2

theorem costB : Input.total F.planB = serialCost F.D F.k := by
  unfold Input.total
  rw [F.splitSum]
  have hL (i : Fin F.k) :
      F.planB.C (F.idx (.inl i)) = (F.T : ℝ) + F.D * ((i.val : ℝ)+1) := by
    simp [planB, Input.blocks, startB, B, input, size, len]
    ring
  have hS (t : Fin F.T) (i : Fin F.k) :
      F.planB.C (F.idx (.inr (t,i))) = (t.val : ℝ) + 1 := by
    simp [planB, Input.blocks, startB, B, input, size, len]
  simp_rw [hL, hS]
  rw [sum_add_distrib, ← mul_sum, triangular]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [triangular]
  unfold serialCost D
  push_cast
  ring

theorem optA : F.A.opt ≤ (F.D : ℝ)^2 * F.k := (F.A.opt_le F.planA).trans_eq F.costA
theorem optB : F.B.opt ≤ serialCost F.D F.k := (F.B.opt_le F.planB).trans_eq F.costB

end Family
end OnlineScheduling
#print axioms OnlineScheduling.Input.blocks
#print axioms OnlineScheduling.Family.loadA
#print axioms OnlineScheduling.Family.loadB
#print axioms OnlineScheduling.Family.costA
#print axioms OnlineScheduling.Family.costB
#print axioms OnlineScheduling.Family.optA
#print axioms OnlineScheduling.Family.optB
