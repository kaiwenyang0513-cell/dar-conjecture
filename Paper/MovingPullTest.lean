module

public import Paper.FixedPullTest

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
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

variable {g : X → Idx I p → ℝ} {ψ : ℝ → ℝ} {J₀ : Set ℝ}

open scoped NNReal
variable {F : ℕ → X → Y} {e : X → Y} {v : X → Idx J p → ℝ}
    {w : ℕ → X → Idx J p → ℝ} {l : ℝ≥0} {σ : Measure Y}

/-! ## Simultaneous variation of the coefficients and the normal map -/

omit [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y]

theorem test_mem (R : NormalChart X Y I) (hw : IsOpen W)
    (h : LipschitzOnWith l e (closure W)) (hv : MemLp v 2 (volume.restrict W)) :
    MemLp (fun x => pullVector R.e.toBasis d.toBasis (fderiv ℝ e x) (v x))
      2 (volume.restrict W) := by
  obtain ⟨B,_,hB⟩ := R.pull_bound d l p
  have hm := (continuous_pullVector (p:=p) R.e.toBasis d.toBasis).comp_aestronglyMeasurable
    ((measurable_fderiv ℝ e).aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  refine hv.of_le_mul (c:=B) hm ?_
  filter_upwards [ae_restrict_mem hw.measurableSet] with x hx
  exact hB _ (norm_fderiv_le_of_lipschitzOn ℝ
    (mem_of_superset (hw.mem_nhds hx) subset_closure) h) _

theorem testValue_sub (R : NormalChart X Y I) (hw : IsOpen W)
    (h : LipschitzOnWith l e (closure W)) {w : X → Idx J p → ℝ}
    (hv : MemLp v 2 (volume.restrict W)) (hz : MemLp w 2 (volume.restrict W))
    (hg : MemLp g 2 (volume.restrict W)) :
    R.testValue d W e (v-w) g = R.testValue d W e v g - R.testValue d W e w g := by
  unfold testValue
  rw [← integral_sub (dot_mem (R.test_mem d hw h hv) hg) (dot_mem (R.test_mem d hw h hz) hg)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply,pullVector,mulVec_sub,sub_dotProduct]

theorem moving_pull_test (R : NormalChart X Y I) (hw : IsOpen W) (hs : IsCompact (closure W))
    (h : LipschitzOnWith l e (closure W)) (hF : ∀ᶠ n in atTop, LipschitzOnWith l (F n) (closure W))
    (ht : TendstoUniformlyOn F e atTop (closure W))
    (hv : MemLp v 2 (volume.restrict W)) (hh : ∀ᶠ n in atTop, MemLp (w n) 2 (volume.restrict W))
    (hz : Tendsto (fun i => size (volume.restrict W) (w i-v)) atTop (𝓝 0))
    (hg : MemLp g 2 (volume.restrict W)) :
    Tendsto (fun i => R.testValue d W (F i) (w i) g) atTop (𝓝 (R.testValue d W e v g)) := by
  obtain ⟨B,_,hB⟩ := R.pull_bound d l p
  have h₁ : Tendsto (fun i => R.testValue d W (F i) (w i-v) g) atTop (𝓝 0) := by
    have hu := (((hz.const_mul (B^2)).sqrt).const_mul (Fintype.card (Idx I p):ℝ)).mul_const
      (Real.sqrt (size (volume.restrict W) g))
    rw [mul_zero,Real.sqrt_zero,mul_zero,zero_mul] at hu
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hF,hh] with i hi hi'
    refine (dot_size (R.test_mem d hw hi (hi'.sub hv)) hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
        (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
    apply size_mono (hi'.sub hv)
    filter_upwards [ae_restrict_mem hw.measurableSet] with x hx
    exact hB _ (norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (hw.mem_nhds hx) subset_closure) hi) _
  have hl := h₁.add (R.fixed_pull_test d hw hs h hF ht hv hg)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [hh,hF] with i hi hF'
  rw [R.testValue_sub d hw hF' hi hv hg,sub_add_cancel]

end NormalChart
end Paper
end
