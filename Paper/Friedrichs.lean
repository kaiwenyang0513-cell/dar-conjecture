module

public import Paper.CommutatorBound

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

/-! ## Friedrichs' commutator lemma for smooth local coefficients -/

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace Y] [CompleteSpace Z] [HasContDiffBump X] in
theorem compact_apply (hc : HasCompactSupport L) (f : X → Y) :
    HasCompactSupport fun x => L x (f x) := by
  refine HasCompactSupport.intro hc ?_
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx]
  rfl

theorem on_smooth (h : ContDiff ℝ ∞ L) (hc : HasCompactSupport L)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (μ : Measure X) [μ.IsAddHaarMeasure] (v : X) :
    Small μ (fun n => comm μ L v n f) := by
  let g := fun x => L x (f x)
  have hg : ContDiff ℝ ∞ g := h.clm_apply hf
  have hm : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hk
  have h₁ := (approximation hm).apply_compact
    ((h.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=v))) (hc.fderiv_apply ℝ v)
  have ht : MemLp (part v f) 2 μ := ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    |>.memLp_of_hasCompactSupport (hk.fderiv_apply ℝ v)
  have h₂ := (approximation ht).apply_compact h.continuous hc
  have hu : MemLp (part v g) 2 μ := ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
    |>.memLp_of_hasCompactSupport ((compact_apply hc f).fderiv_apply ℝ v)
  have h₃ := approximation hu
  convert h₃.sub (h₁.add h₂) using 1
  funext n x
  have he : part v g x = part v L x (f x) + L x (part v f x) :=
    ((rate h.contDiffAt v).apply (rate hf.contDiffAt v)).eq
  rw [comm_eq h hm]
  change _ - part v (mix μ n g) x = _
  rw [derivative_right hg (compact_apply hc f),derivative_right hf hk]
  simp only [Pi.sub_apply,Pi.add_apply,map_sub,he]
  simp only [part]
  abel

theorem friedrichs (h : ContDiff ℝ ∞ L) (hc : HasCompactSupport L)
    (hf : MemLp f 2 μ) (v : X) :
    Small μ (fun n => comm μ L v n f) := by
  obtain ⟨C,hC,hb⟩ := comm_bound h hc μ v
  exact by_density hf hC (fun n _ _ h₁ h₂ => comm_sub h hc h₁ h₂ v n) hb
    (fun _ hg hk => (on_smooth h hc hg hk μ v).2)

end Blur
end Paper
end
