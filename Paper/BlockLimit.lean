module

public import Paper.BlockAverage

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

open Rotations
variable {f g : Y → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty I] {β : X → Idx I p → ℝ}

/-! ## Transferring the a.e. limits to the radial chart -/

theorem directions_ae {P : Y → Prop} (hm : MeasurableSet {y | P y})
    (hp : ∀ᵐ y ∂directions Y, P y) : ∀ᵐ x ∂volume, P (R.u x) := by
  have hb : SmoothBody (ballRef Y) := by
    simpa only [one_smul] using (Rotations.smooth_ball (X:=Y) zero_lt_one)
  obtain ⟨a,ha⟩ := hb.padded
  have h := (R.law_null ball_window ha (P:=fun z => P z.2) (hm.preimage measurable_snd)).mp
    (law_direction hm hp)
  filter_upwards [h] with x hx
  change P (R.ray (ballRef Y) x) at hx
  simpa only [ray,project,rate_ball,R.unit,inv_one,one_smul] using hx

theorem block_regular (hd : Window D) (hp : Padded D a) :
    ∀ᵐ x ∂volume, (R.block (rate D) x).PosSemidef ∧
      R.second D x = R.factor D x • R.block (rate D) x := by
  filter_upwards [R.directions_ae (measurableSet_of_differentiableAt ℝ _) (twice_ae hd hp),
    R.form_ae hd hp] with x hx hs
  have he := R.hess_second hd hp hx
  refine ⟨?_,he⟩
  have h := hs.2.smul (inv_pos.mpr (R.factor_pos hd x)).le
  rwa [he,inv_smul_smul₀ (R.factor_pos hd x).ne'] at h

theorem directions_limit {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : ℕ → Y → E} {G : Y → E} (hf : ∀ n, Measurable (F n)) (hg : Measurable G)
    (h : ∀ᵐ y ∂directions Y, Tendsto (fun i => F i y) atTop (𝓝 (G y))) :
    ∀ᵐ x ∂volume, Tendsto (fun i => F i (R.u x)) atTop (𝓝 (G (R.u x))) := by
  have hm := measurableSet_tendsto (l:=atTop) (𝓝 0)
    (f:=fun n y => ‖F n y-G y‖) (fun n => ((hf n).sub hg).norm)
  have ha := R.directions_ae (P:=fun y =>
    Tendsto (fun i => ‖F i y-G y‖) atTop (𝓝 0)) hm
    (h.mono fun _ hy => tendsto_iff_norm_sub_tendsto_zero.mp hy)
  exact ha.mono fun _ hx => tendsto_iff_norm_sub_tendsto_zero.mpr hx

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [Nontrivial Y] [Nonempty I] in
theorem block_tendsto {F : ℕ → Y → ℝ} {G : Y → ℝ}
    (ht : Tendsto (fun i => hess (F i) (R.u x)) atTop (𝓝 (hess G (R.u x)))) :
    Tendsto (fun i => R.block (F i) x) atTop (𝓝 (R.block G x)) := by
  let V (H : Y →L[ℝ] Y →L[ℝ] ℝ) :=
    Matrix.of fun i j => H (R.tangentMap x j) (R.tangentMap x i)
  have hv : Continuous V := continuous_matrix fun _ _ =>
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact (hv.tendsto (hess G (R.u x))).comp ht

theorem block_limit (hd : Window D) (hp : Padded D a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume,
      Tendsto (fun i => R.block (avg R.b (φ i) (rate D)) x) atTop (𝓝 (R.block (rate D) x)) := by
  obtain ⟨φ,hφ,hs⟩ := hess_subsequence R.b hd hp
  have h := R.directions_limit (F:=fun i => hess (avg R.b (φ i) (rate D)))
    (G:=hess (rate D)) (fun _ => measurable_fderiv ℝ _) (measurable_fderiv ℝ _) hs
  exact ⟨φ,hφ,h.mono fun x hx => R.block_tendsto
    (F:=fun i => avg R.b (φ i) (rate D)) (G:=rate D) (x:=x) hx⟩

end NormalChart
end Paper
end
