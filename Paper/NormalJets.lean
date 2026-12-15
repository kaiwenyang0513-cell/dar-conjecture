module

public import Paper.SupportPeriod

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

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

open DeRham Bochner.Minimum
variable {S : Set X} {W M : Set Y} {ξ : Smooth Y p}

/-! ## A sequence with a.e. convergence of the normal derivatives -/

def normalJet (R : NormalChart X Y I) (x : X) (z : Y) (F : Y →L[ℝ] Y →L[ℝ] ℝ) :=
  ((‖z‖⁻¹ • tangentProj (unitize z)).comp
    ((InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp F)).comp
      (fderiv ℝ R.u x)

omit [FiniteDimensional ℝ X] in
theorem normal_jet (R : NormalChart X Y I) (hd : Window D) (hp : Padded D a)
    (hh : DifferentiableAt ℝ (fderiv ℝ (rate D)) (R.u x)) :
    fderiv ℝ (R.normal D) x =
      R.normalJet x (Gauge.gradient D (R.u x)) (hess (rate D) (R.u x)) := by
  have hn := R.ne_zero x
  have hg := gradient_deriv hd hp hn hh
  have ht' := (unit_derivative (NormalChart.gradient_ne hd hn)).comp _ hg
  have he : Gauge.normal D =ᶠ[𝓝 (R.u x)] unitize ∘ Gauge.gradient D :=
    (eventually_ne_nhds hn).mono fun y hy => (NormalChart.gradient_normal hd hy).symm
  exact ((ht'.congr_of_eventuallyEq he).comp x
    (R.smooth.differentiable (by simp) x).hasFDerivAt).fderiv

theorem compose_limit {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Z : Type*} {l : Filter Z} {u : Z → B →L[ℝ] C} {v : Z → A →L[ℝ] B}
    {U : B →L[ℝ] C} {V : A →L[ℝ] B} (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => (u i).comp (v i)) l (𝓝 (U.comp V)) := by
  have h : Continuous (fun z : (B →L[ℝ] C) × (A →L[ℝ] B) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  exact (h.tendsto _).comp (hu.prodMk_nhds hv)

omit [FiniteDimensional ℝ X] [Nontrivial Y] in
theorem jet_limit (R : NormalChart X Y I) {z : ℕ → Y} {F : ℕ → Y →L[ℝ] Y →L[ℝ] ℝ}
    {G : Y →L[ℝ] Y →L[ℝ] ℝ} (x : X) (hz : Tendsto z atTop (𝓝 y)) (hy : y ≠ 0)
    (hf : Tendsto F atTop (𝓝 G)) :
    Tendsto (fun i => R.normalJet x (z i) (F i)) atTop (𝓝 (R.normalJet x y G)) := by
  have hu := (hz.norm.inv₀ (norm_ne_zero_iff.mpr hy)).smul hz
  have ht' := (tangent_continuous.tendsto _).comp hu
  let B := (InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact compose_limit (compose_limit ((hz.norm.inv₀ (norm_ne_zero_iff.mpr hy)).smul ht')
    (compose_limit (tendsto_const_nhds (x:=B)) hf)) (tendsto_const_nhds (x:=fderiv ℝ R.u x))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]

theorem jet_convergence (R : NormalChart X Y I) (hk : Window K) (hp : Padded K a)
    (hs : Limit P K) (hP : ∀ i, SmoothBody (P i))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => hess (rate (P i)) (R.u x)) atTop
      (𝓝 (hess (rate K) (R.u x)))) :
    ∀ᵐ x ∂volume, Tendsto (fun i => fderiv ℝ (R.normal (P i)) x) atTop
      (𝓝 (fderiv ℝ (R.normal K) x)) := by
  filter_upwards [ht,R.directions_ae (measurableSet_of_differentiableAt ℝ _) (twice_ae hk hp)]
    with x hx hd
  have hn := R.ne_zero x
  have hz := hs.gradient hp (w:=fun _ => R.u x) tendsto_const_nhds (fun _ => hn) hn
  rw [R.normal_jet hk hp hd]
  refine (R.jet_limit x hz (gradient_ne hk hn) hx).congr fun i => ?_
  obtain ⟨b,hb⟩ := (hP i).padded
  exact (R.normal_jet (hs.each i) hb (((hP i).smooth_gauge (hs.each i) hn).fderiv_right
    (m:=∞) (by simp) |>.differentiableAt (by simp))).symm

end NormalChart
end Paper
end
