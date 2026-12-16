import Upper
open Finset
noncomputable section
namespace OnlineScheduling.Input
variable {n : ℕ} (I : Input n)

def crew (t : ℕ) := pick (I.R t) (I.c t)

theorem legal (t : ℕ) : Picks (I.R t) (I.c t) (I.crew t) := picked _ _

def piece (t : ℕ) (u : ℝ) (i : Jobs n) : ℝ :=
  I.R t i - if i ∈ I.crew t then u - t else 0

def path (u : ℝ) := I.piece ⌊u⌋₊ u

theorem endpoint (t : ℕ) (i : Jobs n) :
    I.piece t ((t : ℝ)+1) i = I.R (t+1) i := by
  have e : I.R (t+1) = step (I.R t) (I.crew t) := rfl
  rw [e]
  unfold piece step
  split
  · rename_i h
    rw [Nat.cast_sub ((I.legal t).2.1 i h)]
    push_cast
    linarith
  · simp

theorem localPath (t : ℕ) (u : ℝ) (lo : (t : ℝ) ≤ u) (hi : u ≤ (t : ℝ)+1)
    (i : Jobs n) : I.path u i = I.piece t u i := by
  rcases hi.eq_or_lt with he | h
  · rw [he, I.endpoint]
    unfold path
    rw [← Nat.cast_succ, Nat.floor_natCast]
    simp [piece]
  · unfold path
    rw [Nat.floor_eq_iff (by exact (Nat.cast_nonneg t).trans lo) |>.2 ⟨lo,h⟩]

theorem slope (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (i : Jobs n) :
    I.path v i ≤ I.path u i ∧ I.path u i - I.path v i ≤ v-u := by
  let a := ⌊u⌋₊
  let b := ⌊v⌋₊
  have au : (a : ℝ) ≤ u := Nat.floor_le hu
  have bv : (b : ℝ) ≤ v := Nat.floor_le (hu.trans huv)
  have ua : u < (a : ℝ)+1 := Nat.lt_floor_add_one u
  have vb : v < (b : ℝ)+1 := Nat.lt_floor_add_one v
  rw [I.localPath a u au ua.le, I.localPath b v bv vb.le]
  by_cases hab : a = b
  · rw [hab]
    unfold piece
    split <;> constructor <;> linarith
  have ab : a+1 ≤ b := by have : a ≤ b := Nat.floor_mono huv; omega
  have hm : Antitone (fun t => (I.R t i : ℝ)) :=
    antitone_nat_of_succ_le (fun t => Nat.cast_le.mpr (I.decreases t i))
  have hg : Monotone (fun t => (I.R t i : ℝ) + t) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [← I.endpoint]
    unfold piece
    push_cast
    split <;> linarith
  have h1 : (I.R b i : ℝ) ≤ I.R (a+1) i := hm ab
  have h2 : (I.R (a+1) i : ℝ) + (↑(a+1 : ℕ) : ℝ) ≤ (I.R b i : ℝ) + b := hg ab
  rw [← I.endpoint] at h1 h2
  push_cast at h2
  unfold piece at *
  split_ifs at * <;> constructor <;> linarith

def witness : I.Trajectory where
  r := I.path
  C i := I.finish i
  start := by funext i; simp [path, piece, R, run, realState]
  nn i := Nat.cast_nonneg _
  nonneg u hu i := by
    have h := (I.slope u (↑(⌊u⌋₊+1 : ℕ)) hu (by push_cast; exact (Nat.lt_floor_add_one u).le) i).1
    apply le_trans _ h
    unfold path
    rw [Nat.floor_natCast]
    unfold piece
    simp only [sub_self, ite_self, sub_zero]
    exact Nat.cast_nonneg _
  finished u hu i := by
    let t := ⌊u⌋₊
    have hl : (t : ℝ) ≤ u := Nat.floor_le hu
    have hh : u < (t : ℝ)+1 := Nat.lt_floor_add_one u
    rw [I.localPath t u hl hh.le]
    by_cases he : 0 < I.R t i
    · have h1 : (1 : ℝ) ≤ I.R t i := by exact_mod_cast he
      have h2 : (t : ℝ)+1 ≤ I.finish i := by exact_mod_cast (I.active i t).mp he
      unfold piece
      split <;> constructor <;> intro <;> linarith
    · have ht : I.finish i ≤ t := le_of_not_gt (mt (I.active i t).mpr he)
      have hn : i ∉ I.crew t := fun h => he ((I.legal t).2.1 i h)
      simp [piece, hn, show I.R t i = 0 by omega]
      exact (Nat.cast_le.mpr ht).trans hl
  dec u v hu h i := (I.slope u v hu h i).1
  speed u v hu h i := (I.slope u v hu h i).2
  capacity t u v hl huv hh := by
    have e : ∀ i, I.path u i - I.path v i = if i ∈ I.crew t then v-u else 0 := by
      intro i
      rw [I.localPath t u hl (huv.trans hh), I.localPath t v (hl.trans huv) hh]
      unfold piece
      split <;> linarith
    simp_rw [e]
    rw [sum_ite_mem]
    simp only [univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (I.legal t).1) (sub_nonneg.mpr huv)

theorem offlineBound (pos : 0 < I.D) :
    (∑ i, I.witness.C i) ≤ I.D * sInf (Set.range fun S : I.Trajectory => ∑ i, S.C i) := by
  have h := I.competitive Set.univ ⟨I.witness, Set.mem_univ _⟩ pos
  rw [Set.image_univ] at h
  exact h

end OnlineScheduling.Input
#print axioms OnlineScheduling.Input.legal
#print axioms OnlineScheduling.Input.witness
#print axioms OnlineScheduling.Input.offlineBound
