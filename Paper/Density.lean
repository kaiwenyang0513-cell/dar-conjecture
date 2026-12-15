module

public import Paper.Sections

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

open WithLp
namespace SectionSpace
variable {N : ℕ} [NeZero N]

/-! ## The tilted marginal of the Cartesian power

The functions p and q are densities with respect to Euclidean volume.
The identity with the section volume is pointwise. -/

def p (D : Set X) (x : X) :=
  D.indicator (fun y => weight (tilt volume D) y / psi volume D) x

def joint (D : Set X) (x : Slots X N) := ∏ i, p D (x i)

def q (N : ℕ) [NeZero N] (D : Set X) (y : X) :=
  area N D y * Real.exp (scaleN N * ⟪tilt volume D,y⟫) / (psi volume D)^N

theorem p_nn (D : Set X) (x : X) : 0 ≤ p D x :=
  indicator_nonneg (fun _ _ => div_nonneg (weight_pos _ _).le (Tilt.nonneg _ _)) _

theorem p_max (hd : Window D) : ∃ M : ℝ, 0 < M ∧ ∀ x, p D x ≤ M := by
  obtain ⟨x,hx,he⟩ := hd.compact.exists_isMaxOn hd.toSolid.ne
    ((weight_cont (tilt volume D)).div_const (psi volume D)).continuousOn
  have hp := div_pos (weight_pos (tilt volume D) x) (psi_pos volume hd)
  refine ⟨_,hp,fun y => ?_⟩
  by_cases hy : y ∈ D
  · rw [p,indicator_of_mem hy]
    exact he hy
  rw [p,indicator_of_notMem hy]
  exact hp.le

theorem mass_p (hd : Window D) : (∫ x, p D x) = 1 := by
  unfold p
  rw [integral_indicator hd.compact.measurableSet,integral_div]
  exact div_eq_of_eq_mul (psi_pos volume hd).ne' (by rw [one_mul];exact (best_tilt volume hd).best)

theorem mean_p (hd : Window D) (v : X) : (∫ x, p D x * ⟪v,x⟫) = 0 := by
  simp only [p,← indicator_mul_left D _ (fun x => ⟪v,x⟫)]
  rw [integral_indicator hd.compact.measurableSet]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
  exact div_eq_zero_iff.mpr (Or.inl ((best_tilt volume hd).zero v))

theorem joint_formula (D : Set X) :
    joint (N:=N) D = (power N D).indicator
      (fun x => weight (tilt volume D) (total X N x) / (psi volume D)^N) := by
  ext x
  by_cases hx : x ∈ power N D
  · rw [indicator_of_mem hx,joint]
    have hx' (i : ZMod N) : p D (x i) = weight (tilt volume D) (x i) / psi volume D :=
      indicator_of_mem (hx i) _
    simp_rw [hx']
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,ZMod.card,
      weight,total_apply,inner_sum,Real.exp_sum]
    rfl
  rw [indicator_of_notMem hx,joint]
  unfold power at hx
  simp only [mem_ofPred_eq,not_forall] at hx
  obtain ⟨i,hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

theorem joint_int (hd : Window D) {f : Slots X N → ℝ} (hf : Continuous f) :
    Integrable (fun x => joint D x*f x) volume := by
  simp only [joint_formula,← indicator_mul_left (power N D) _ f]
  rw [integrable_indicator_iff (compact_power N hd.compact).measurableSet]
  exact (((weight_cont _).comp (total X N).continuous_of_finiteDimensional).div_const _
    |>.mul hf).continuousOn.integrableOn_compact (compact_power N hd.compact)

theorem joint_mass (N : ℕ) [NeZero N] (hd : Window D) :
    (∫ x : Slots X N, joint D x) = 1 := by
  simpa only [joint,mass_p hd,Finset.prod_const_one] using
    independent (N:=N) (fun _ => p D)

theorem one_row_zero (hd : Window D) (i : ZMod N) (v : X) :
    (∫ x : Slots X N, joint D x * ⟪v,x i⟫) = 0 := by
  let F := fun j : ZMod N => fun x => p D x * (if j=i then ⟪v,x⟫ else 1)
  have he (x : Slots X N) : joint D x * ⟪v,x i⟫ = ∏ j, F j (x j) := by
    unfold F joint
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [he]
  rw [independent]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa only [F,ite_true] using mean_p hd v

theorem joint_mean (N : ℕ) [NeZero N] (hd : Window D) (v : X) :
    (∫ x : Slots X N, joint D x * ⟪v,normalized X N x⟫) = 0 := by
  simp only [normalized_apply,total_apply,real_inner_smul_right,inner_sum,
    mul_left_comm (joint D _) (scaleN N)⁻¹,Finset.mul_sum]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,one_row_zero hd,mul_zero,Finset.sum_const_zero]
  intro i _
  exact (joint_int hd (continuous_const.inner (PiLp.continuous_apply 2
    (fun _ : ZMod N => X) i))).const_mul _

theorem q_nonneg (N : ℕ) [NeZero N] (D : Set X) (y : X) : 0 ≤ q N D y := by
  unfold q area
  exact div_nonneg (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
    (pow_nonneg (Tilt.nonneg _ _) _)

theorem q_zero (N : ℕ) [NeZero N] (D : Set X) :
    q N D 0 = volume.real (flat N D) / (psi volume D)^N := by
  simp [q,area,flat]

theorem q_zero_pos (N : ℕ) [NeZero N] (hd : Window D) : 0 < q N D 0 := by
  rw [q_zero]
  exact div_pos ((flat_window N hd).pos _) (pow_pos (psi_pos volume hd) _)

theorem q_meas (N : ℕ) [NeZero N] (hd : IsCompact D) : Measurable (q N D) :=
  ((area_measurable N hd).mul (continuous_const.mul
    (continuous_const.inner continuous_id)).rexp.measurable).div_const _

theorem q_off (N : ℕ) [NeZero N] (hd : Convex ℝ D) {y : X}
    (hy : y ∉ scaleN N • D) : q N D y = 0 := by
  simp [q,area,slice_empty N hd hy]

theorem density_formula (N : ℕ) [NeZero N] (hd : Window D) (y : X) :
    (∫ z : E X N, joint D (z.val + lift N y)) = q N D y := by
  let a := Real.exp (scaleN N * ⟪tilt volume D,y⟫) / (psi volume D)^N
  have he : (fun z : E X N => joint D (z.val + lift N y)) =
      (slice N D y).indicator (fun _ => a) := by
    ext z
    rw [joint_formula]
    by_cases h : z ∈ slice N D y
    · rw [indicator_of_mem h,indicator_of_mem (show z.val + lift N y ∈ power N D from h)]
      rw [map_add,show total X N z.val = 0 from z.property,zero_add,total_lift,
        weight,real_inner_smul_right]
    rw [indicator_of_notMem h,indicator_of_notMem (show z.val + lift N y ∉ power N D from h)]
  rw [he,integral_indicator (compact_slice N hd.compact y).measurableSet,setIntegral_const,
    smul_eq_mul,q,area,← mul_div_assoc]

end SectionSpace

end Paper
end
