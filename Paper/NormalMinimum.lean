module

public import Paper.NestedNormals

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Bochner.Minimum DeRham Compound
variable {p : ℕ} {P : Periods X p} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

/-! ## The unweighted minimum in the chart of normal directions -/

variable (N K L)

def domain (t : ℝ) := {x | 0 < height K L (t,N.u x)}

def energyDensity (t : ℝ) (α : Smooth X p) (x : X) :=
  (N.chart K L).frame.mass (t,x) *
    eval (lift p ((N.chart K L).R (t,x))⁻¹) (Bochner.coefficients N.e.toBasis p (α.val x))

def energy (μ : Measure X) (t : ℝ) (α : Smooth X p) :=
  ∫ x in N.domain K L t, N.energyDensity K L t α x ∂μ

def minimum (μ : Measure X) (P : Periods X p) (t : ℝ) :=
  sInf (N.energy K L μ t '' {α | P.represents (N.domain K L t) α})

variable {N K L}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial Y] in
theorem Pair.domain_open (H : Pair K L) (N : NormalChart X Y I) (t : ℝ) :
    IsOpen (N.domain K L t) :=
  isOpen_lt continuous_const
    (continuous_const.sub ((rate_continuous H.second).comp
      ((H.position_smooth N).continuous.comp (continuous_const.prodMk continuous_id))))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Pair.gap_on (H : Pair K L) (ht : t < 1) (hx : x ∈ N.domain K L t) :
    0 < gap K L (N.u x) :=
  H.speed_positive (N.unit x) ht ((rate_iff H.second).mp (sub_pos.mp hx).le)

omit [MeasurableSpace X] [BorelSpace X] in
theorem Pair.density_eq (H : Pair K L) (ht : t ∈ Ico 0 1)
    (α : Smooth X p) (hx : x ∈ N.domain K L t) :
    N.energyDensity K L t α x =
      base (fun y => (N.chart K L).frame.model.matrix (t,y)) (encode N.e.toBasis p α) x := by
  have hg := H.gap_on ht.2 hx
  have hh := H.frames (z:=(t,x)) ⟨ht.1,ht.2.le⟩ hg
  let G := (N.chart K L).frame
  have he : (G.model.jet (t,x)).B = ((N.chart K L).R (t,x))⁻¹ :=
    hh.co.trans (congrArg Inv.inv ((N.chart K L).metric_eq (t,x)))
  rw [base,Bochner.Model.matrix,_root_.smul_apply,dotProduct_smul,smul_eq_mul,
    ← Bochner.metric_eq,encode_apply,Bochner.Model.co,Bochner.metric_components N.e.toBasis
      (G.model.jet (t,x)).symm,he]
  rfl

omit [μ.IsAddHaarMeasure] in
theorem Pair.energy_eq (H : Pair K L) (ht : t ∈ Ico 0 1)
    (N : NormalChart X Y I) (α : Smooth X p) :
    N.energy K L μ t α =
      value (μ.restrict (N.domain K L t)) (fun x => (N.chart K L).frame.model.matrix (t,x))
        (encode N.e.toBasis p α) :=
  integral_congr_ae ((ae_restrict_mem (H.domain_open N t).measurableSet).mono
    fun _ hx => H.density_eq ht α hx)

omit [μ.IsAddHaarMeasure] in
theorem Pair.minimum_eq (H : Pair K L) (ht : t ∈ Ico 0 1)
    (N : NormalChart X Y I) (P : Periods X p) :
    N.minimum K L μ P t =
      (N.chart K L).frame.model.family.raw N.e.toBasis P μ t := by
  rw [minimum,Family.raw,least,Periods.trials,Set.image_image]
  apply congrArg sInf
  apply congrArg (fun f => f '' {α | P.represents (N.domain K L t) α})
  funext α
  exact H.energy_eq ht N α

end NormalChart
end Paper
end
