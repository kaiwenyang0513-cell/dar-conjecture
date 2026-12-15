module

public import Paper.GraphHessian
public import Paper.SecondRemainder
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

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

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ## Symmetry and positivity at every Hessian point -/

def dual (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ

def hess (D : Set X) (z : Y) := fderiv ℝ (H.grad D) z

theorem derivative_near (hd : Rounded D) (hb : b₀ ∈ H.base D) :
    ∀ᶠ z in 𝓝 b₀, HasFDerivAt (H.neg D) (dual Y (H.grad D z)) z := by
  filter_upwards [isOpen_interior.mem_nhds hb] with z hz
  exact H.derivative hd hz

theorem second (hd : Rounded D) (hb : b₀ ∈ H.base D)
    (h : DifferentiableAt ℝ (H.grad D) b₀) :
    HasFDerivAt (fderiv ℝ (H.neg D)) ((dual Y).comp (H.hess D b₀)) b₀ := by
  apply ((dual Y).hasFDerivAt.comp _ h.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [H.derivative_near hd hb] with z hz
  exact hz.fderiv

theorem symmetry (hd : Rounded D) (hb : b₀ ∈ H.base D)
    (h : DifferentiableAt ℝ (H.grad D) b₀) (v w : Y) :
    ⟪H.hess D b₀ v,w⟫ = ⟪H.hess D b₀ w,v⟫ :=
  second_derivative_symmetric_of_eventually_of_real (H.derivative_near hd hb)
    ((dual Y).hasFDerivAt.comp _ h.hasFDerivAt) v w

theorem psd (hd : Rounded D) (hb : b₀ ∈ H.base D)
    (h : DifferentiableAt ℝ (H.grad D) b₀) (v : Y) : 0 ≤ ⟪H.hess D b₀ v,v⟫ := by
  have ht := second_limit ((H.derivative_near hd hb).mono fun _ hz => hz.differentiableAt)
    (H.second hd hb h) v
  apply ge_of_tendsto ht
  have hc : Tendsto (fun t : ℝ => b₀+t • v) (𝓝[>] 0) (𝓝 b₀) := by
    simpa using (show Continuous (fun t : ℝ => b₀+t • v) by fun_prop).continuousWithinAt
      (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
  filter_upwards [hc.eventually (isOpen_interior.mem_nhds hb)] with t ht'
  have he := H.support hd.toSolid hb (interior_subset ht')
  change ⟪H.grad D b₀,b₀+t • v-b₀⟫ ≤ _ at he
  rw [add_sub_cancel_left,real_inner_smul_right] at he
  rw [remainder,(H.derivative hd hb).fderiv,innerSL_apply_apply]
  exact div_nonneg (sub_nonneg.mpr he) (by positivity)

end Upper

end Sections
end Paper
end
