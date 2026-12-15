module

public import Paper.IntegratedMatrix
public import Paper.SectionMeasures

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

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Local bounds relative to the zeroth measure (§5.1) -/

theorem density_measurable (D : Set X) (i j : Idx I p) :
    Measurable fun x => H.density b D p x i j :=
  (Coef.minor_cont b i j).measurable.comp (measurable_fderiv ℝ (H.grad D))

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem density_bound (hd : Rounded D) (hO : Bornology.IsBounded O) (i j : Idx I p) :
    ∃ C, ∀ x ∈ H.pull D O, ‖H.density b D p x i j‖ ≤ C := by
  obtain ⟨a,ha⟩ := hd.padded
  obtain ⟨M,hM,hs⟩ := hO.subset_ball_lt 0 0
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Y →L[ℝ] Y) (lip M a)).exists_bound_of_continuousOn
    (Coef.minor_cont b i j).continuousOn
  refine ⟨C,fun x hx => hC (H.hess D x) ?_⟩
  have hx' : x ∈ H.patch D M :=
    ⟨hx.1,by simpa only [mem_ball,dist_zero_right] using hs hx.2⟩
  rw [mem_closedBall,dist_zero_right]
  exact norm_fderiv_le_of_lipschitzOn ℝ ((H.open_patch hd M).mem_nhds hx')
    (H.lipschitz hd.toSolid ha hM.le)

theorem entries (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (p : ℕ) : Forms.SummableEntries (H.density b D p) (volume.restrict (H.pull D O)) := by
  intro i j
  obtain ⟨C,hC⟩ := H.density_bound b hd hO i j
  apply IntegrableOn.of_bound ((measure_mono inter_subset_left).trans_lt
    (H.base_finite hd.toSolid)) (H.density_measurable b D i j).aestronglyMeasurable C
  exact (ae_restrict_mem (H.pull_measurable hd ho)).mono hC

theorem density_psd (hd : Rounded D) (ho : MeasurableSet O) (p : ℕ) :
    ∀ᵐ x ∂volume.restrict (H.pull D O), (H.density b D p x).PosSemidef := by
  filter_upwards [ae_restrict_mem (H.pull_measurable hd ho), ae_restrict_of_ae (H.ae_twice hd)]
    with x hx hh
  exact lift_psd p (Coef.positive b (H.symmetry hd hx.1 (hh hx.1)) (H.psd hd hx.1 (hh hx.1)))

theorem matrix_positive (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (p : ℕ) : (H.sectionMatrix b D p O).PosSemidef :=
  Forms.positive (H.entries b hd ho hO p) (H.density_psd b hd ho p) (fun _ _ => rfl)

theorem test (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (v : Idx I p → ℝ) : Compound.eval (H.sectionMatrix b D p O) v =
      ∫ x in H.pull D O, Compound.eval (H.density b D p x) v :=
  Forms.quadratic (H.entries b hd ho hO p) (fun _ _ => rfl) v

end Upper

end Sections
end Paper
end
