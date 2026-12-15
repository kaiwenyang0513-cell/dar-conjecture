module

public import Paper.LocalTests
public import Paper.HessianCoordinates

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

namespace Coef
open Minors
open scoped NNReal
variable (b : OrthonormalBasis I ℝ Y) (i j : Idx I p)
    {f : Y → Y} {A : ℕ → Y → Y} {S T : Set Y} {C : ℝ≥0}

/-! ## Differential minors in orthonormal coordinates -/

def component (a : Fin p) := innerSL ℝ (b (pick i a))

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem coordinate_minor (ha : DifferentiableAt ℝ f z₀) :
    lift p (mat b (fderiv ℝ f z₀)) i j =
      minor (fun a => component b i a ∘ f) (b ∘ pick j) z₀ := by
  rw [Compound.entry,minor]
  congr 1
  ext k l
  rw [submatrix_apply,entry,jac,Matrix.of_apply,dir,fderiv_comp z₀
    (component b i k).differentiableAt ha,(component b i k).fderiv]
  rfl

theorem coordinate_integral (hf : LipschitzOnWith C f S)
    (ht : T ⊆ interior S) (hm : MeasurableSet T) (ψ : Y → ℝ) :
    (∫ y in T, ψ y * lift p (mat b (fderiv ℝ f y)) i j) =
      ∫ y in T, ψ y * minor (fun a => component b i a ∘ f) (b ∘ pick j) y := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (hf.ae_differentiableWithinAt_of_mem (μ:=volume)),
    ae_restrict_mem hm] with y hy hy'
  rw [coordinate_minor b i j ((hy (interior_subset (ht hy'))).differentiableAt
    (mem_interior_iff_mem_nhds.mp (ht hy')))]

theorem weak_lift (hs : IsCompact S) (ht : T ⊆ interior S) (hm : MeasurableSet T)
    (hA : ∀ᶠ k in atTop, LipschitzOnWith C (A k) S)
    (hf : LipschitzOnWith C f S) (h : TendstoUniformlyOn A f atTop S)
    {ψ : Y → ℝ} {u : ℕ → Y → ℝ} (hψ : ContinuousOn ψ S)
    (hu : ∀ᶠ k in atTop, ContinuousOn (u k) S) (hc : TendstoUniformlyOn u ψ atTop T) :
    Tendsto (fun k => ∫ y in T, u k y * lift p (mat b (fderiv ℝ (A k) y)) i j)
      atTop (𝓝 (∫ y in T, ψ y * lift p (mat b (fderiv ℝ f y)) i j)) := by
  let L := fun a => ‖component b i a‖₊ * C
  have hl := weak_vary_compact (μ:=volume) (L:=L) (A:=fun k a => component b i a ∘ A k)
    (F:=fun a => component b i a ∘ f) (b ∘ pick j) hs ht hm
    (hA.mono fun k hk a => (component b i a).lipschitzWith.comp_lipschitzOnWith hk)
    (fun a => (component b i a).lipschitzWith.comp_lipschitzOnWith hf)
    (fun a => (component b i a).uniformContinuous.comp_tendstoUniformlyOn h) hψ hu hc
  rw [coordinate_integral b i j hf ht hm]
  apply hl.congr'
  filter_upwards [hA] with k hk
  exact (coordinate_integral b i j hk ht hm (u k)).symm

end Coef

end Sections
end Paper
end
