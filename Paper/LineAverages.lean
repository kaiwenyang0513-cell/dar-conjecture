module

public import Paper.LineData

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

open Bochner Bochner.Field Bochner.Minimum Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

open Blur
variable {n : ℕ} {δ : ℝ} {b₀ : Idx J p → ℝ}

variable {e} {k : ℕ → ℕ} {W : Y → ℝ≥0∞}

/-! ## Passing to a limit along a segment of finite majorant integral -/

structure Sample (e : OrthonormalBasis J ℝ Y) (K L : Set Y) (T : ℝ) (β : Y → Idx J p → ℝ)
    (k : ℕ → ℕ) (W : Y → ℝ≥0∞) (x v : Y) (δ : ℝ) : Prop where
  estimates : Estimates e K L T β k W
  line : Ruling K L T x v δ
  left : W x ≠ ⊤
  right : W (along x v 1) ≠ ⊤
  finite : (∫⁻ s in Ioc (0:ℝ) 1, W (along x v s)) ≠ ⊤

namespace Sample
variable (h : Sample e K L T β k W x v δ)
include h

theorem valid (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t), W (along x v s) ≠ ⊤ := by
  have h₁ : (∫⁻ s in Ioc (0:ℝ) t, (W ∘ along x v) s) ≠ ⊤ :=
    ne_top_of_le_ne_top h.finite (lintegral_mono_set (Ioc_subset_Ioc le_rfl ht.2))
  exact (ae_lt_top (h.estimates.measurable.comp (along_cont x v).measurable) h₁).mono
    fun _ he => he.ne

theorem averages (ht : t ∈ Icc (0:ℝ) 1) (b : Idx J p → ℝ) :
    IntegrableOn (fun s => errorEnergy e K L T β b (along x v s)) (Ioc (0:ℝ) t) ∧
    Tendsto (fun i => ∫ s in Ioc (0:ℝ) t, mix volume (k i) (errorEnergy e K L T β b)
      (along x v s)) atTop (𝓝 (∫ s in Ioc (0:ℝ) t, errorEnergy e K L T β b (along x v s))) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 t)
  let g := errorEnergy e K L T β b
  let F := fun i s => mix volume (k i) g (along x v s)
  let D := fun s => ‖energyMap b‖ * (W (along x v s)).toReal
  have hd : Integrable D ν :=
    (integrable_toReal_of_lintegral_ne_top
      (h.estimates.measurable.comp (along_cont x v).measurable).aemeasurable
      (ne_top_of_le_ne_top h.finite (lintegral_mono_set (Ioc_subset_Ioc le_rfl ht.2)))).const_mul _
  have hm (i : ℕ) : AEStronglyMeasurable (F i) ν :=
    ((mix_smooth (h.estimates.solution.error_mem b).locallyIntegrable (k i)).continuous.comp
      (along_cont x v)).aestronglyMeasurable
  have ha : ∀ᵐ s ∂ν, s ∈ Icc (0:ℝ) 1 ∧ W (along x v s) ≠ ⊤ :=
    ((ae_restrict_mem measurableSet_Ioc).and (h.valid ht)).mono fun _ hs =>
      ⟨⟨hs.1.1.le,hs.1.2.trans ht.2⟩,hs.2⟩
  have he : ∀ᵐ s ∂ν, Tendsto (fun i => F i s) atTop (𝓝 (g (along x v s))) :=
    ha.mono fun _ hs => h.estimates.energy_limit (h.line.here hs.1) hs.2 b
  have hu (i s) (hh : W (along x v s) ≠ ⊤)
      (hi : closedBall (along x v s) (Blur.radius (k i)) ⊆ region K L T) :
      ‖F i s‖ ≤ D s := by
    unfold F g D
    rw [← h.estimates.smoothed_energy b hi]
    exact ((energyMap b).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((h.estimates.averages _ hh).bound i) (norm_nonneg _))
  have hm' := h.estimates.growing.tendsto_atTop.eventually
    (h.line.near h.estimates.solution.tube)
  constructor
  · refine hd.mono' (aestronglyMeasurable_of_tendsto_ae _ hm he) ?_
    filter_upwards [ha,he] with s hs hu'
    exact le_of_tendsto hu'.norm (hm'.mono fun i hi =>
      hu i s hs.2 (hi s (h.line.central hs.1)))
  exact tendsto_integral_filter_of_dominated_convergence (F:=F) D (Eventually.of_forall hm)
    (hm'.mono fun i hi => ha.mono fun s hs => hu i s hs.2 (hi s (h.line.central hs.1))) hd he

end Sample

end Sweep
end Paper
end
