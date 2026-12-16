import Offline
import Witness

noncomputable section
namespace OnlineScheduling
open Input Family

-- The upper-bound algorithm inhabits the same rule class.
def slotwise (D : ℕ) : Rule D where
  act I _ := I.witness
  causal I J _ _ hp _ t h := by
    have he := I.online J.c t h
    rw [hp] at he
    funext i
    change I.path t i = J.path t i
    unfold path
    rw [Nat.floor_natCast]
    unfold piece
    simp only [sub_self, ite_self, sub_zero]
    exact congrArg (fun r : State _ => (r i : ℝ)) he

theorem slotwiseBound {n D : ℕ} (I : Input n) (h : I.D = D) (hd : 1 ≤ D) :
    total ((slotwise D).act I h) ≤ (D : ℝ) * I.opt := by
  subst D
  exact I.offlineBound hd

-- Complete the square to eliminate the shared prefix statistic.
def charge (d w a b : ℝ) := (w + 1) * (w * (2*d*a) + 2*b)

theorem charge_mono {d w a b x y : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w)
    (ha : a ≤ x) (hb : b ≤ y) : charge d w a b ≤ charge d w x y := by
  unfold charge
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha (by linarith)) hw) (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem combinePair (F : Family) (A : F.A.Trajectory) (B : F.B.Trajectory)
    (common : A.r F.T = B.r F.T) (w : ℝ) (hw : 0 ≤ w) :
    w * ((F.D : ℝ)*F.k)^2 ≤ charge F.D w (total A) (total B) := by
  have ha := F.lowerA A
  have hb := F.lowerB B
  rw [common] at ha
  let y := F.mass (B.r F.T)
  let x := (F.D : ℝ)*F.k
  calc
    _ ≤ (w+1)*(w*(x-y)^2 + y^2) := by
      change w * x^2 ≤ _
      linarith only [sq_nonneg (w*(x-y)-y)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left ha hw) hb) (by linarith)

theorem combine (F : Family) (g : Rule F.D) (w : ℝ) (hw : 0 ≤ w) :
    w * ((F.D : ℝ)*F.k)^2 ≤ charge F.D w
      (total (g.act F.A rfl)) (total (g.act F.B rfl)) :=
  combinePair F _ _ (F.common g) w hw

-- If w(d-R)=R+1, the leading coefficient of the gap is d.
theorem large_instance (d R b : ℝ) (hd : 1 ≤ d) (hr : 0 ≤ R) (hlt : R < d) :
    ∃ (k : ℕ) (w : ℝ), 0 < k ∧ 0 ≤ w ∧
    charge d w (R*(d^2*k)+b) (R*serialCost d k+b) < w*(d*k)^2 := by
  let w := (R+1)/(d-R)
  have hw : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have he : w*(d-R) = R+1 := div_mul_cancel₀ _ (by linarith)
  let L := (w+1)*(w*2*d*R*d^2 + R*(d^2+2*d-2))
  let E := (w+1)*(w*2*d*b + 2*b)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (L+|E|))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hk
  refine ⟨k,w,by exact_mod_cast (show (0 : ℝ) < k by linarith),hw,?_⟩
  have gap : L*k + E < d*(k : ℝ)^2 := by
    have h3 := mul_lt_mul_of_pos_right h2 (by linarith : (0 : ℝ) < k)
    have h4 := mul_le_mul_of_nonneg_left h1.le (abs_nonneg E)
    have h5 := mul_le_mul_of_nonneg_right hd (sq_nonneg (k : ℝ))
    linarith [le_abs_self E]
  have identity : w*(d*k)^2 - charge d w (R*(d^2*k)+b) (R*serialCost d k+b) =
      d*(k : ℝ)^2 - (L*k + E) := by
    unfold charge serialCost L E
    linarith only [congrArg (fun z : ℝ => z*d*(k : ℝ)^2) he]
  linarith only [gap, identity]

-- k and both inputs are fixed before the choice of the scheduling rule.
theorem fixed_pair (T : ℕ) (R b : ℝ) (hr : 0 ≤ R) (hlt : R < (T : ℝ)+1) :
    ∃ (k : ℕ) (hk : 0 < k), let F : Family := ⟨T,k,hk⟩
      ∀ g : Rule F.D,
        R * total F.planA + b < total (g.act F.A rfl) ∨
        R * total F.planB + b < total (g.act F.B rfl) := by
  obtain ⟨k,w,hk,hw,gap⟩ := large_instance (T+1 : ℕ) R b (by simp) hr (by simpa using hlt)
  refine ⟨k,hk,?_⟩
  intro F g
  by_contra! h
  have ha : total (g.act F.A rfl) ≤ R*total F.planA+b := h.1
  have hb : total (g.act F.B rfl) ≤ R*total F.planB+b := h.2
  rw [F.costA] at ha
  rw [F.costB] at hb
  exact gap.not_ge ((combine F g w hw).trans
    (charge_mono (Nat.cast_nonneg _) hw ha hb))

-- Any offline comparison class containing the two displayed whole-slot schedules
-- suffices. In particular this covers the physical as well as relaxed benchmark.
def benchmark {n : ℕ} {I : Input n} (U : Set I.Trajectory) :=
  sInf ((fun S => total S) '' U)

theorem benchmark_le {n : ℕ} {I : Input n} {U : Set I.Trajectory}
    {S : I.Trajectory} (h : S ∈ U) : benchmark U ≤ total S := by
  apply csInf_le _ (Set.mem_image_of_mem _ h)
  refine ⟨0,?_⟩
  rintro _ ⟨Q,_,rfl⟩
  exact Finset.sum_nonneg fun i _ => Q.nn i

theorem compare_plan {n : ℕ} {I : Input n} {U : Set I.Trajectory}
    {S : I.Trajectory} (h : S ∈ U) (R : ℝ) :
    R * benchmark U ≤ max R 0 * total S := by
  have hn : 0 ≤ benchmark U := by
    apply le_csInf ⟨total S, Set.mem_image_of_mem _ h⟩
    rintro _ ⟨Q,_,rfl⟩
    exact Finset.sum_nonneg fun i _ => Q.nn i
  exact (mul_le_mul_of_nonneg_right (le_max_left R 0) hn).trans
    (mul_le_mul_of_nonneg_left (benchmark_le h) (le_max_right R 0))

theorem deterministicLower (D : ℕ) (hd : 1 ≤ D) (R b : ℝ) (hlt : R < D)
    (U : ∀ {n} (I : Input n), Set I.Trajectory)
    (admits : ∀ F : Family, F.D = D → F.planA ∈ U F.A ∧ F.planB ∈ U F.B)
    (g : Rule D) :
    ∃ (n : ℕ) (I : Input n) (h : I.D = D), 0 < n ∧
      R * benchmark (U I) + b < total (g.act I h) := by
  cases D with
  | zero => omega
  | succ T =>
    have hl : max R 0 < (T : ℝ)+1 := by
      push_cast at hlt
      exact max_lt hlt (by linarith [Nat.cast_nonneg (α := ℝ) T])
    obtain ⟨k,hk,h⟩ := fixed_pair T (max R 0) b (le_max_right _ _) hl
    let F : Family := ⟨T,k,hk⟩
    have hn : 0 < F.N := by rw [F.number]; exact Nat.mul_pos (Nat.succ_pos _) hk
    obtain ⟨ha,hb⟩ := admits F rfl
    rcases h g with hA|hB
    · exact ⟨F.N,F.A,rfl,hn,lt_of_le_of_lt (add_le_add_left (compare_plan ha R) b) hA⟩
    · exact ⟨F.N,F.B,rfl,hn,lt_of_le_of_lt (add_le_add_left (compare_plan hb R) b) hB⟩

theorem deterministicOpt (D : ℕ) (hd : 1 ≤ D) (R b : ℝ) (hlt : R < D) (g : Rule D) :
    ∃ (n : ℕ) (I : Input n) (h : I.D = D), 0 < n ∧
      R * I.opt + b < total (g.act I h) := by
  simpa [benchmark, opt, Set.image_univ] using
    deterministicLower D hd R b hlt (fun _ => Set.univ) (by simp) g

end OnlineScheduling
#print axioms OnlineScheduling.slotwise
#print axioms OnlineScheduling.slotwiseBound
#print axioms OnlineScheduling.combinePair
#print axioms OnlineScheduling.combine
#print axioms OnlineScheduling.large_instance
#print axioms OnlineScheduling.fixed_pair
#print axioms OnlineScheduling.deterministicLower
#print axioms OnlineScheduling.deterministicOpt
