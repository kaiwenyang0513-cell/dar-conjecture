module

public import Paper.BendingIntegral

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder

open Equality Sections.Windows
namespace Blur
open Bochner Metric ContinuousLinearMap Quadratic
open scoped Convolution NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [HasContDiffBump X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {x v : X} {f g : X → ℝ} {h : X → Y} {n : ℕ} {b c t : ℝ} {U : Set X}

/-! ## A smooth averaging kernel controlling the derivative at half its scale -/

def fine (n : ℕ) := 2*n+1

theorem fine_grows : Tendsto fine atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id

theorem half (n : ℕ) : radius (fine n) = radius n/2 := by
  simp only [radius,fine,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [HasContDiffBump X] in
theorem fine_mass (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) :
    mass X (fine n) = 2^finrank ℝ X * mass X n := by
  rw [mass,half,div_pow,inv_div,mass,div_eq_mul_inv]

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem plateau (μ : Measure X) [μ.IsAddHaarMeasure] (hx : ‖x‖ ≤ radius (fine n)) :
    mollifier μ n x = mass X n * (1 / ∫ y, (Minors.kernel (X:=X) 0) y ∂μ) := by
  rw [mollifier,scale,ContDiffBump.normed_def,ContDiffBump.one_of_mem_closedBall]
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (positive n)),inv_mul_le_iff₀ (positive n)]
  simpa [half,Minors.kernel,div_eq_mul_inv] using hx

theorem derivative_control (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ, 0 < C ∧ ∀ n (v x : X), ‖v‖ = 1 →
      ‖part v (mollifier μ (fine n)) x‖ ≤ C/radius n * mollifier μ n x := by
  let k := (Minors.kernel (X:=X) 0).normed μ
  let a := ∫ y, (Minors.kernel (X:=X) 0) y ∂μ
  have ha : 0 < a := ContDiffBump.integral_pos _
  have hc : HasCompactSupport k := ContDiffBump.hasCompactSupport_normed _
  have hs : ContDiff ℝ (⊤ : ℕ∞) k := (Minors.kernel 0).contDiff_normed
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  let C := (2:ℝ)^finrank ℝ X * 2 * (|M|+1) * a
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun n v x hv => ?_⟩
  have hr := positive n
  by_cases hx : ‖x‖ ≤ radius (fine n)
  · have hb (z : X) : ‖part v k z‖ ≤ |M|+1 := by
      apply ((fderiv ℝ k z).le_opNorm v).trans
      rw [hv,mul_one]
      exact (hM z).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    rw [plateau μ hx,mollifier,scale_derivative hs,norm_mul,
      Real.norm_of_nonneg (mul_nonneg (mass_pos _).le (inv_nonneg.mpr (positive _).le))]
    refine (mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (mass_pos _).le
      (inv_nonneg.mpr (positive _).le))).trans_eq ?_
    rw [fine_mass,half]
    change _ = C / radius n * (mass X n * (1/a))
    unfold C
    field_simp
  have he : x ∉ tsupport (part v (mollifier μ (fine n))) := fun hu => hx
    (mem_closedBall_zero_iff.mp (supported μ _ (tsupport_fderiv_apply_subset ℝ v hu)))
  rw [image_eq_zero_of_notMem_tsupport he,norm_zero]
  exact mul_nonneg (div_pos hC hr).le (nonneg μ n _)

end Blur
end Paper
end
