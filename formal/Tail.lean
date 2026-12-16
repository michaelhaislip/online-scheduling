import Upper
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace OnlineScheduling.Input
variable {n : ℕ} {I : Input n} (S : I.Trajectory)

def total := ∑ i, S.C i

theorem interval (a b k : ℕ) (ab : a ≤ b) (cap : ∀ t, a ≤ t → t < b → I.c t ≤ k) :
    ∑ i, (S.r a i - S.r b i) ≤ (k : ℝ) * (b - (a : ℝ)) := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have old := ih (fun t ht ht' => cap t ht (by omega))
    have now := S.capacity b b (b+1) le_rfl (by linarith) le_rfl
    have hb : (I.c b : ℝ) ≤ k := by exact_mod_cast cap b h (by omega)
    rw [sum_sub_distrib] at old now ⊢
    push_cast
    linarith

theorem serial (a : ℕ) (cap : ∀ t ≥ a, I.c t = 1)
    (v : ℝ) (av : (a : ℝ) ≤ v) :
    ∑ i, (S.r a i - S.r v i) ≤ v - a := by
  let b := ⌊v⌋₊
  have ab : a ≤ b := Nat.le_floor av
  have bv : (b : ℝ) ≤ v := Nat.floor_le ((Nat.cast_nonneg a).trans av)
  have old := interval S a b 1 ab (fun t h _ => (cap t h).le)
  have now := S.capacity b b v le_rfl bv (Nat.lt_floor_add_one v).le
  rw [cap b ab] at now
  rw [sum_sub_distrib] at old now ⊢
  push_cast at old now
  linarith

-- Charge each ordered pair to the later completion (ties may be counted twice).
theorem tail (a : ℕ) (cap : ∀ t ≥ a, I.c t = 1) (w : Jobs n → ℝ) (L : ℝ)
    (nn : ∀ i, 0 ≤ w i) (small : ∀ i, w i ≤ L) (left : ∀ i, w i ≤ S.r a i) :
    (∑ i, w i)^2 ≤ 2 * L * total S := by
  classical
  let f := fun i j => if S.C j ≤ S.C i then w j else 0
  have load (i : Jobs n) : ∑ j, f i j ≤ S.C i := by
    let v := max (a : ℝ) (S.C i)
    have av : (a : ℝ) ≤ v := le_max_left _ _
    have nv := (Nat.cast_nonneg a).trans av
    apply le_trans _ ((serial S a cap v av).trans (show v - a ≤ S.C i by
      unfold v
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [S.nn i]) (by linarith [Nat.cast_nonneg (α := ℝ) a])))
    apply sum_le_sum
    intro j _
    unfold f
    split
    · rename_i h
      rw [(S.finished v nv j).mpr (h.trans (le_max_right _ _)), sub_zero]
      exact left j
    · exact sub_nonneg.mpr (S.dec a v (Nat.cast_nonneg _) av j)
  have bound : ∑ i, ∑ j, w i * f i j ≤ L * total S := by
    unfold total
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (load i) (nn i)).trans
      (mul_le_mul_of_nonneg_right (small i) (S.nn i))
  have both : (∑ i, w i)^2 ≤ ∑ i, ∑ j, (w i * f i j + w j * f j i) := by
    rw [sq, sum_mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    unfold f
    split_ifs <;> linarith [mul_nonneg (nn i) (nn j)]
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun i j => w j * f j i)] at both
  linarith
end OnlineScheduling.Input
#print axioms OnlineScheduling.Input.interval
#print axioms OnlineScheduling.Input.serial
#print axioms OnlineScheduling.Input.tail
