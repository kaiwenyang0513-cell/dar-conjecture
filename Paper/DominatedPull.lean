module

public import Paper.MovingPullTest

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

/-! ## Weak continuity for measurable forms of finite pullback energy -/

omit [Nontrivial Y] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem test_cutoff (R : NormalChart X Y I) (he : Measurable e) (ha : Measurable α₀)
    (g : X → Idx I p → ℝ) (W : Set X) (m : ℕ) :
    (∫ x in (e ⁻¹' tailSet α₀ m)ᶜ, pullField R.e.toBasis d.toBasis e α₀ x ⬝ᵥ g x
      ∂volume.restrict W) = R.testValue d W e (Quadratic.cutoff α₀ m ∘ e) g := by
  rw [← integral_indicator ((tail_meas ha m).preimage he).compl]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : e x ∈ tailSet α₀ m
  · rw [indicator_of_notMem (show x ∉ (e ⁻¹' tailSet α₀ m)ᶜ from notMem_compl_iff.mpr hx),
      Function.comp_apply,Quadratic.cutoff,indicator_of_notMem (notMem_compl_iff.mpr hx),pullVector,
      mulVec_zero,zero_dotProduct]
  rw [indicator_of_mem (show x ∈ (e ⁻¹' tailSet α₀ m)ᶜ from hx),
    Function.comp_apply,Quadratic.cutoff,indicator_of_mem (show e x ∈ (tailSet α₀ m)ᶜ from hx)]
  rfl

omit [Nontrivial Y] in
theorem dominated_pull (R : NormalChart X Y I) [IsFiniteMeasure σ]
    (hw : IsOpen W) (hs : IsCompact (closure W)) (ha : Measurable α₀)
    (h : LipschitzOnWith l e (closure W))
    (hF : ∀ᶠ n in atTop, LipschitzOnWith l (F n) (closure W))
    (ht : TendstoUniformlyOn F e atTop (closure W))
    (hc : 0 < C) (he : DominatedMap (volume.restrict W) σ C e)
    (hD : ∀ᶠ n in atTop, DominatedMap (volume.restrict W) σ C (F n))
    (hi : MemLp (pullField R.e.toBasis d.toBasis e α₀) 2 (volume.restrict W))
    (hb : ∀ᶠ n in atTop,
      MemLp (pullField R.e.toBasis d.toBasis (F n) α₀) 2 (volume.restrict W) ∧
      size (volume.restrict W) (pullField R.e.toBasis d.toBasis (F n) α₀) ≤ B)
    (hg : MemLp g 2 (volume.restrict W)) :
    Tendsto (fun i => ∫ x in W, pullField R.e.toBasis d.toBasis (F i) α₀ x ⬝ᵥ g x)
      atTop (𝓝 (∫ x in W, pullField R.e.toBasis d.toBasis e α₀ x ⬝ᵥ g x)) := by
  let : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hs.measure_lt_top).ne
  apply uncut hg ha he hD hi hb
  intro m
  have hu := cutoff_mem (σ:=σ) ha m
  have hh : ∀ᵐ x ∂volume.restrict W, Tendsto (fun n => F n x) atTop (𝓝 (e x)) :=
    (ae_restrict_mem hw.measurableSet).mono fun _ hx => ht.tendsto_at (subset_closure hx)
  have hz := composition_limit hc he hD hh hu
  have hl := R.moving_pull_test d hw hs h hF ht (he.square hu).1
    (hD.mono fun _ h' => (h'.square hu).1) hz hg
  rw [R.test_cutoff d he.measurable ha]
  exact hl.congr' (hD.mono fun _ hn => (R.test_cutoff d hn.measurable ha g W m).symm)

end NormalChart
end Paper
end
