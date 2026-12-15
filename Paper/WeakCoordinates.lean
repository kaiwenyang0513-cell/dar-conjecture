module

public import Paper.CostLower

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

namespace Compound
open Minors
open scoped NNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J] {p : ℕ}
    (b : Basis I ℝ X) (c : OrthonormalBasis J ℝ Y) (i : Idx J p) (j : Idx I p)
    {g : X → Y} {G : ℕ → X → Y} {S V : Set X} {C : ℝ≥0}

/-! ## Weak convergence of rectangular derivative minors against integrable tests -/

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [MeasurableSpace X] [BorelSpace X] in
theorem rectangular_minor {x : X} (hd : DifferentiableAt ℝ g x) :
    lift p (coord b c.toBasis (fderiv ℝ g x)) i j =
      minor (fun k => Coef.component c i k ∘ g) (b ∘ pick j) x := by
  rw [Compound.entry,minor]
  congr 1
  ext k l
  rw [submatrix_apply,coord_inner,jac,Matrix.of_apply,dir,fderiv_comp x
    (Coef.component c i k).differentiableAt hd,(Coef.component c i k).fderiv]
  rfl

theorem rect_integral (hg : LipschitzOnWith C g S)
    (hv : V ⊆ interior S) (hm : MeasurableSet V) (ψ : X → ℝ) :
    (∫ x in V, ψ x * lift p (coord b c.toBasis (fderiv ℝ g x)) i j ∂μ) =
      ∫ x in V, ψ x * minor (fun k => Coef.component c i k ∘ g) (b ∘ pick j) x ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (hg.ae_differentiableWithinAt_of_mem (μ:=μ)),
    ae_restrict_mem hm] with x hd hx
  rw [rectangular_minor b c i j ((hd (interior_subset (hv hx))).differentiableAt
    (mem_interior_iff_mem_nhds.mp (hv hx)))]

theorem weak_rect [HasContDiffBump X] (hs : IsCompact S) (hv : V ⊆ interior S)
    (hm : MeasurableSet V) (hG : ∀ᶠ n in atTop, LipschitzOnWith C (G n) S)
    (hg : LipschitzOnWith C g S) (hc : TendstoUniformlyOn G g atTop S)
    {ψ : X → ℝ} (hψ : IntegrableOn ψ V μ) :
    Tendsto (fun n => ∫ x in V, ψ x * lift p (coord b c.toBasis (fderiv ℝ (G n) x)) i j ∂μ)
      atTop (𝓝 (∫ x in V, ψ x * lift p (coord b c.toBasis (fderiv ℝ g x)) i j ∂μ)) := by
  let L := fun k => ‖Coef.component c i k‖₊ * C
  have hl := weak_compact (μ:=μ) (L:=L) (A:=fun n k => Coef.component c i k ∘ G n)
    (F:=fun k => Coef.component c i k ∘ g) (b ∘ pick j) hs hv hm
    (hG.mono fun n hn k => (Coef.component c i k).lipschitzWith.comp_lipschitzOnWith hn)
    (fun k => (Coef.component c i k).lipschitzWith.comp_lipschitzOnWith hg)
    (fun k => (Coef.component c i k).uniformContinuous.comp_tendstoUniformlyOn hc) hψ
  rw [rect_integral b c i j hg hv hm]
  exact hl.congr' (hG.mono fun _ hn => (rect_integral b c i j hn hv hm ψ).symm)

end Compound
end Paper
end
