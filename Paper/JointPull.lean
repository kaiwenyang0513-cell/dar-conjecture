module

public import Paper.JointClosed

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

open Bochner Bochner.Field Bochner.Minimum DeRham Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

/-! ## Local pullbacks of smooth closed forms and weak tests -/

omit [Nontrivial Y] in
theorem closed_pull {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [LinearOrder I] [Fintype I] (b : Basis I ℝ X) {W : Set X} {α : Smooth X p}
    (ha : ClosedOn α W) (ho : IsOpen U) {g : Y → X} (hg : ∀ y ∈ U, ContDiffAt ℝ ∞ g y)
    (hW : MapsTo g U W)
    (he : ∀ y ∈ U, β y = pullField e.toBasis b g (fun x => coefficients b p (α.val x)) y) :
    Closed e U β := by
  intro φ hφ hk hi w
  obtain ⟨g',hg',hc⟩ := DeRham.extension hk ho hi hg
  have hm : MapsTo g' (tsupport φ) W :=
    fun y hy => (hc _ hy).self_of_nhds.symm ▸ hW (hi hy)
  have hu := smooth_closed e (ha.pullback hg' hm) φ hφ hk Subset.rfl w
  refine Eq.trans ?_ hu
  apply setIntegral_congr_fun hk.measurableSet
  intro y hy
  dsimp only
  rw [he y (hi hy),pull_apply,pull_coeff e.toBasis b,pullField,(hc y hy).fderiv_eq,
    (hc y hy).self_of_nhds]

omit [Nontrivial Y] in
theorem closed_limit {V : ℕ → Set Y} (hw : Quadratic.Weak volume γ β)
    (h : ∀ n, Closed e (V n) (γ n))
    (hu : ∀ K : Set Y, IsCompact K → K ⊆ U → ∀ᶠ n in atTop, K ⊆ V n) :
    Closed e U β := by
  intro φ hφ hk hi w
  have ht := (hw.restrict hk.measurableSet).tests _ (test_mem e p hφ hk w)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    ((hu _ hk hi).mono fun n hn => (h n φ hφ hk hn w).symm))

omit [Nontrivial Y] in
theorem Closed.sub {β' : Y → Idx J p → ℝ}
    (h : Closed e U β) (h' : Closed e U β') (hb : MemLp β 2 volume)
    (hb' : MemLp β' 2 volume) : Closed e U (β-β') := by
  intro φ hφ hk hi w
  have ht := test_mem e p hφ hk w
  simp only [Pi.sub_apply,sub_dotProduct]
  rw [integral_sub (dot_mem (hb.restrict _) ht) (dot_mem (hb'.restrict _) ht),
    h φ hφ hk hi,h' φ hφ hk hi,sub_zero]

end Sweep
end Paper
end
