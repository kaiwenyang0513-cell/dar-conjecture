module

public import Paper.RadialJacobian
public import Paper.OpenGraph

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
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

variable [Nontrivial Y] (R : NormalChart X Y I)

/-! ## Substitution over the cone on the whole punctured sphere -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] in
theorem cone_inverse (hd : Window D) (hz : 0 < z.1) :
    rate D (R.cone D z) = z.1 ∧ R.angle (R.cone D z) = z.2 ∧
      project D (R.cone D z) = R.ray D z.2 := by
  unfold cone
  rw [rate_hom hd hz.le,Gauge.edge hd |>.mp (R.ray_boundary hd z.2),mul_one,
    R.angle_smul _ hz,R.angle_ray hd,project_smul hd hz,Gauge.project_eq hd (R.ray_boundary hd _)]
  exact ⟨rfl,rfl,rfl⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] in
theorem cone_injective (hd : Window D) :
    InjOn (R.cone D) (Ioc (0:ℝ) 1 ×ˢ univ) := by
  intro z hz w hw he
  have h := R.cone_inverse hd hz.1.1
  rw [he,(R.cone_inverse hd hw.1.1).1,(R.cone_inverse hd hw.1.1).2.1] at h
  exact Prod.ext h.1.symm h.2.1.symm

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem cone_full [Nonempty I] (hd : Window D) :
    R.cone D '' (Ioc (0:ℝ) 1 ×ˢ univ) =ᵐ[volume] D := by
  have hdim : 2 ≤ finrank ℝ Y := by
    rw [finrank_eq_card_basis R.b.toBasis,Fintype.card_option]
    have := Fintype.card_pos (α:=I)
    omega
  filter_upwards [project_avoids volume hd hdim (project D R.pole),
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ:=volume) (0:Y))] with y hne hy
  change y ≠ 0 at hy
  apply propext
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [← rate_iff hd,(R.cone_inverse hd hz.1.1).1]
    exact hz.1.2
  intro h
  have hp : ‖y‖⁻¹ • y ≠ R.pole := fun he => hne (by
    rw [← he,project_smul hd (inv_pos.mpr (norm_pos_iff.mpr hy))])
  exact ⟨(rate D y,R.angle y),⟨⟨rate_pos hd hy,(rate_iff hd).mpr h⟩,mem_univ _⟩,by
    change rate D y • R.ray D (R.angle y) = y
    rw [R.ray_angle hd hy hp,reconstruct hd]⟩

theorem cone_substitute [Nonempty I] (hd : Window D) (hp : Padded D a) (g : Y → ℝ≥0∞) :
    (∫⁻ y in D, g y) = ∫⁻ z in Ioc (0:ℝ) 1 ×ˢ (univ : Set X),
      ENNReal.ofReal (z.1 ^ Fintype.card I * R.coneJac D z.2) * g (R.cone D z) := by
  have hc : ContDiff ℝ 1 (R.cone D) := contDiff_fst.smul ((R.ray_C1 hd hp).comp contDiff_snd)
  rw [← Measure.restrict_congr_set (R.cone_full hd),R.substitute
    (measurableSet_Ioc.prod MeasurableSet.univ) (R.cone_injective hd)
    (fun z _ => (hc.differentiable (by simp) z).hasFDerivAt)]
  refine lintegral_congr_ae ((ae_restrict_mem (measurableSet_Ioc.prod
    MeasurableSet.univ)).mono fun z hz => ?_)
  dsimp only
  rw [R.cone_jac hd hp hz.1.1.le]

end NormalChart
end Paper
end
