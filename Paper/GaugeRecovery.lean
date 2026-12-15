module

public import Paper.RadialMultiplier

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

/-! ## The fixed-parameter estimate for the initial radial energy -/

def floorMetric (η : ℝ) (x : X) := η • R.block (fun y => ‖y‖) x

def nearMetric (K : Set Y) (n : ℕ) (η : ℝ) (x : X) :=
  R.floorMetric η x + R.block (avg R.b n (rate K)) x

omit [FiniteDimensional ℝ X] [Nontrivial Y] in
theorem floor_positive (hη : 0 < η) (x : X) : (R.floorMetric η x).PosDef :=
  (R.sphere_positive x).smul hη

omit [FiniteDimensional ℝ X] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem floor_cont (η : ℝ) : Continuous (R.floorMetric η) :=
  (continuous_const (y:=η)).smul (R.block_cont (f:=fun y => ‖y‖) fun _ hu => contDiffAt_id.norm ℝ hu)

omit [FiniteDimensional ℝ X] in
theorem nearMetric_pos (hk : Window K) (hη : 0 < η) (n : ℕ) (x : X) :
    (R.nearMetric K n η x).PosDef :=
  (R.floor_positive hη x).add_posSemidef (R.avg_psd hk n x)

omit [FiniteDimensional ℝ X] in
theorem near_cont (hk : Window K) (η : ℝ) (n : ℕ) : Continuous (R.nearMetric K n η) :=
  (R.floor_cont η).add (R.block_cont (R.avg_regular hk n))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]
    {β : X → Idx I p → ℝ} {W : ℝ≥0∞} {φ : ℕ → ℕ}

theorem fixed_metric (hk : Window K) (hl : Window L) (hp : Padded K a)
    (he : rate K R.pole < rate L R.pole) (hb : Measurable β)
    (hi : MemLp β 2 (volume.restrict (R.contactDomain K L)))
    (hw : R.radialEnergy K L K β < W) (hη : 0 < η)
    (hφ : ∀ᵐ x ∂volume, Tendsto (fun i => R.block (avg R.b (φ i) (rate K)) x)
      atTop (𝓝 (R.block (rate K) x))) :
    ∀ᶠ i in atTop, (∫⁻ x in R.contactDomain K L, weighted (R.multiplier K L p)
      (R.nearMetric K (φ i) η) β x) < W := by
  let F (x : X) := R.floorMetric η x + R.block (rate K) x
  let μ := volume.restrict (R.contactDomain K L)
  have hm : ∀ᵐ x ∂μ, x ∈ closure (R.contactDomain K L) :=
    (ae_restrict_mem (R.contact_open hk L).measurableSet).mono fun _ hx => subset_closure hx
  have ht : ∀ᵐ x ∂μ, (F x).PosDef ∧
      Tendsto (fun i => R.nearMetric K (φ i) η x) atTop (𝓝 (F x)) := by
    filter_upwards [ae_restrict_of_ae hφ,ae_restrict_of_ae (R.block_regular hk hp)] with x hx hs
    exact ⟨(R.floor_positive hη x).add_posSemidef hs.1,tendsto_const_nhds.add hx⟩
  have h := dominated_cost (A:=fun i => R.nearMetric K (φ i) η)
    (R.radial_compact hk hl he) hm (R.multiplier_cont hk hl hp p) (R.floor_cont η)
    (fun x _ => R.floor_positive hη x) (fun i => R.near_cont hk η (φ i))
    (fun i x _ => le_add_of_nonneg_right
      (Matrix.nonneg_iff_posSemidef.mpr (R.avg_psd hk (φ i) x))) ht hb hi
  refine h.eventually (gt_mem_nhds ?_)
  apply lt_of_le_of_lt _ hw
  rw [R.radial_formula hk hp]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (R.block_regular hk hp)] with x hx
  exact weighted_mono (N:=F) hx.1 (le_add_of_nonneg_left
    (Matrix.nonneg_iff_posSemidef.mpr (R.floor_positive hη x).posSemidef)) _ _

end NormalChart
end Paper
end
