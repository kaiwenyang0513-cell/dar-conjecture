module

public import Paper.SmoothedField
public import Paper.VariableMultiplier

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Blur
open Quadratic Bochner Metric ContinuousLinearMap
open scoped Convolution ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f g : X → Y} {x v : X} {r : ℝ} {n : ℕ} {K U : Set X}

variable [HasContDiffBump X] {L : X → Y →L[ℝ] Z}

/-! ## Differentiation of the commutator of convolution with a multiplier -/

def comm (μ : Measure X) (L : X → Y →L[ℝ] Z) (v : X) (n : ℕ) (f : X → Y) (x : X) :=
  part v (fun y => L y (mix μ n f y)) x - part v (mix μ n (fun y => L y (f y))) x

omit [CompleteSpace Y] [CompleteSpace Z] in
theorem comm_smooth (h : ContDiff ℝ ∞ L) (hc : HasCompactSupport L)
    (hf : MemLp f 2 μ) (v : X) (n : ℕ) : ContDiff ℝ ∞ (comm μ L v n f) := by
  have hm := mix_smooth (hf.locallyIntegrable (by norm_num)) n
  have hi := mix_smooth ((apply_compact hf h.continuous hc).locallyIntegrable (by norm_num)) n
  exact (((h.clm_apply hm).fderiv_right (by simp)).clm_apply contDiff_const).sub
    ((hi.fderiv_right (by simp)).clm_apply contDiff_const)

omit [CompleteSpace Y] [CompleteSpace Z] in
theorem comm_eq (h : ContDiff ℝ ∞ L) (hf : MemLp f 2 μ) (v : X) (n : ℕ) (x : X) :
    comm μ L v n f x = part v L x (mix μ n f x) + L x (part v (mix μ n f) x) -
      part v (mix μ n (fun y => L y (f y))) x := by
  have hm := mix_smooth (hf.locallyIntegrable (by norm_num)) n
  rw [comm,((rate h.contDiffAt v).apply (rate hm.contDiffAt v)).eq]

omit [CompleteSpace Y] in
theorem part_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x v : X) (n : ℕ) :
    part v (mix μ n (f-g)) x = part v (mix μ n f) x - part v (mix μ n g) x := by
  rw [mix_sub hf hg]
  exact ((rate (mix_smooth (hf.locallyIntegrable (by norm_num)) n).contDiffAt v).sub
    (rate (mix_smooth (hg.locallyIntegrable (by norm_num)) n).contDiffAt v)).eq

omit [CompleteSpace Y] [CompleteSpace Z] in
theorem comm_sub (h : ContDiff ℝ ∞ L) (hc : HasCompactSupport L)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (v : X) (n : ℕ) :
    comm μ L v n (f-g) = comm μ L v n f - comm μ L v n g := by
  have h₁ := apply_compact hf h.continuous hc
  have h₂ := apply_compact hg h.continuous hc
  have he : (fun y => L y ((f-g) y)) =
      (fun y => L y (f y)) - fun y => L y (g y) := by ext y; simp
  funext x
  rw [comm_eq h (hf.sub hg),Pi.sub_apply,comm_eq h hf,comm_eq h hg,he,
    part_sub hf hg,part_sub h₁ h₂,mix_sub hf hg,Pi.sub_apply,map_sub,map_sub]
  abel

theorem comm_formula (h : ContDiff ℝ ∞ L) (hc : HasCompactSupport L)
    (hf : MemLp f 2 μ) (v : X) (n : ℕ) (x : X) :
    comm μ L v n f x = ∫ z, mollifier μ n z • part v L x (f (x-z)) +
      part v (mollifier μ n) z • ((L x - L (x-z)) (f (x-z))) ∂μ := by
  have hj := mix_integrable hf n x
  have hk := derivative_integrable hf n x v
  have hi := apply_compact hf h.continuous hc
  have he := derivative_integrable hi n x v
  rw [comm_eq h hf,formula,derivative hf,derivative hi,
    ← (part v L x).integral_comp_comm hj,← (L x).integral_comp_comm hk,
    ← integral_add ((part v L x).integrable_comp hj) ((L x).integrable_comp hk)]
  have hu : Integrable (fun z => part v L x (mollifier μ n z • f (x-z)) +
      L x (part v (mollifier μ n) z • f (x-z))) μ :=
    ((part v L x).integrable_comp hj).add ((L x).integrable_comp hk)
  rw [← integral_sub hu he]
  apply integral_congr_ae
  filter_upwards with z
  simp only [map_smul,_root_.sub_apply,smul_sub,add_sub_assoc]

end Blur
end Paper
end
