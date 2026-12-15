module

public import Paper.SolidNormals
public import Mathlib.MeasureTheory.Covering.DensityTheorem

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

/-! ## All directions occur in the tangent cone at a density point -/

def DenseAt (μ : Measure X) (D : Set X) (x : X) : Prop :=
  ∀ k : ℕ, ∀ w : ℝ → X, ∀ δ : ℝ → ℝ, Tendsto δ (𝓝[>] (0:ℝ)) (𝓝[>] 0) →
    (∀ᶠ t in 𝓝[>] (0:ℝ), x ∈ closedBall (w t) (k*δ t)) →
    Tendsto (fun t => μ (D ∩ closedBall (w t) (δ t)) / μ (closedBall (w t) (δ t)))
      (𝓝[>] (0:ℝ)) (𝓝 1)

theorem dense_ae (μ : Measure X) [μ.IsAddHaarMeasure] (D : Set X) :
    ∀ᵐ x ∂μ.restrict D, DenseAt μ D x := by
  unfold DenseAt
  rw [ae_all_iff]
  intro k
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{_,0} μ D k] with x hx
  exact fun w δ h₁ h₂ => hx w δ h₁ h₂

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] [BorelSpace X] in
theorem DenseAt.approx (h : DenseAt μ D x) (v : X) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ y ∈ D, dist (t⁻¹ • (y-x)) v ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (‖v‖/ε)
  have ht : Tendsto (fun t : ℝ => t*ε) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using ((show Continuous (fun t : ℝ => t*ε) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)),
      eventually_mem_nhdsWithin.mono fun _ ht => mul_pos ht hε⟩
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), x ∈ closedBall (x+t • v) (k*(t*ε)) := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [mem_closedBall,dist_self_add_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hε).mp hk).le (le_of_lt ht)
  have hs := (h k (fun t => x+t • v) _ ht hb).eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,h₁,h₂⟩ := (hs.and (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨y,hy,hz⟩ := nonempty_of_measure_ne_zero
    (show μ (D ∩ closedBall (x+t • v) (t*ε)) ≠ 0 from fun he => by
      change 0 < μ (D ∩ closedBall (x+t • v) (t*ε)) / _ at ht
      simp [he] at ht)
  refine ⟨t,h₁,h₂,y,hy,?_⟩
  rw [dist_eq_norm,show t⁻¹ • (y-x)-v = t⁻¹ • (y-(x+t • v)) by
    rw [← sub_sub,smul_sub _ (y-x),inv_smul_smul₀ h₁.ne'],norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos h₁,inv_mul_le_iff₀ h₁]
  simpa only [mem_closedBall,dist_eq_norm] using hz

end Sections
end Paper
end
