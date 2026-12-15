module

public import Paper.LawScaling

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## Divergence identity for the vector field x exp ⟪a,x⟫

The radial flow contracts the whole body by 1-t. Its two derivatives give
the boundary flux and the integral of the divergence, respectively.
-/

omit [Nontrivial X] in
theorem dilation_deriv (hd : Window D) (a : X) :
    HasDerivWithinAt (fun t : ℝ => Tilt.mass volume ((1-t) • D) a)
      (-((d:ℝ)*Tilt.mass volume D a + wtIntegral volume D a (fun x => ⟪a,x⟫))) (Ici 0) 0 := by
  have hm := exp_deriv volume hd.compact a
    (show Continuous (fun x => ⟪-a,x⟫) from continuous_const.inner continuous_id)
  have hv := (((hasDerivAt_id' (0:ℝ)).const_sub 1).pow d).mul hm
  have he : wtIntegral volume D a (fun x => ⟪-a,x⟫) =
      -wtIntegral volume D a (fun x => ⟪a,x⟫) := by
    simp only [wtIntegral,inner_neg_left,mul_neg,integral_neg]
  simp only [Pi.pow_apply,sub_zero,one_pow,mul_one,one_mul,mul_neg,zero_mul,add_zero,he] at hv
  have hx : -(↑d* Tilt.mass volume D a + wtIntegral volume D a (fun x => ⟪a,x⟫)) =
      -(d:ℝ) * (∫ x in D, exp ⟪a,x⟫) + -wtIntegral volume D a (fun x => ⟪a,x⟫) := by
    unfold Tilt.mass
    ring
  rw [hx]
  apply hv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht
  rw [mass_scale volume D a (sub_pos.mpr ht)]
  simp only [Tilt.mass,Pi.mul_apply,Pi.pow_apply,real_inner_smul_left,inner_neg_left,mul_neg,← sub_eq_add_neg,
    sub_mul,one_mul]

theorem divergence (hd : Window D) (a : X) :
    surface volume D (fun u x => weight a x * ht D u) =
      (d:ℝ)*Tilt.mass volume D a + wtIntegral volume D a (fun x => ⟪a,x⟫) := by
  let F := Test.direction (ht D) hd.continuous
  have h : HasDerivWithinAt (fun t => Tilt.mass volume ((F.cut hd).perturb t) a)
      (-surface volume D (fun u x => weight a x * ht D u)) (Ici 0) 0 := by
    apply right_deriv
    rw [perturb_zero,F.body]
    exact F.variation volume hd (weight_cont a)
  apply neg_injective
  symm
  apply same_deriv (dilation_deriv hd a)
  apply h.congr_of_eventuallyEq_of_mem _ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht
  rw [← cut_by_height hd (sub_pos.mpr ht)]

theorem normalization (hd : Window D) : (∫ u, ht D u ∂normalLaw D) = d := by
  rw [normal_integral hd hd.continuous.measurable,divergence hd,(best_tilt volume hd).zero,
    add_zero,(best_tilt volume hd).best,mul_div_cancel_right₀ _ (psi_pos volume hd).ne']

theorem cone_probability (hd : Window D) : IsProbabilityMeasure (coneLaw D) := by
  have := cone_finite hd
  have h := cone_integral hd (fun _ => 1)
  have hn : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
  simp only [integral_const,smul_eq_mul,mul_one,normalization hd,div_self hn] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

end Equality

end Paper
end
