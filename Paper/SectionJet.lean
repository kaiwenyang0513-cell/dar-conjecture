module

public import Paper.MongeDensity
public import Paper.GraphJets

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

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The jet of the negative upper height at a specified support point -/

omit [MeasurableSpace Y] [BorelSpace Y]

def realize := b.toBasis.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap

def displaced (D : Set X) (x y : Y) := H.neg D (x+y)

theorem jet (hd : Rounded D) (hb : b₀ ∈ H.base D)
    (h : DifferentiableAt ℝ (H.grad D) b₀) :
    Jet (realize b) (dual Y (H.grad D b₀)) (H.displaced D b₀) (Coef.mat b (H.hess D b₀)) := by
  have hs (x : Y) : HasFDerivAt (fun y => b₀+y) (ContinuousLinearMap.id ℝ Y) x :=
    (hasFDerivAt_id x).const_add b₀
  have hu : ∀ᶠ x in 𝓝 (0:Y), b₀+x ∈ H.base D := by
    apply (hs 0).continuousAt.tendsto.eventually
    rw [add_zero]
    exact isOpen_interior.mem_nhds hb
  have ha (x : Y) (hx : b₀+x ∈ H.base D) :
      HasFDerivAt (H.displaced D b₀) (dual Y (H.grad D (b₀+x))) x := by
    exact (H.derivative hd hx).comp x (hs x)
  have hz : b₀ + 0 ∈ H.base D := by rwa [add_zero]
  refine ⟨hu.mono (fun x hx => (ha x hx).differentiableAt),?_,
    (dual Y).comp (H.hess D b₀),?_,?_⟩
  · simpa only [add_zero] using (ha _ hz).fderiv
  · have hm : HasFDerivAt (fun y => H.grad D (b₀+y)) (H.hess D b₀) 0 := by
      have hf : HasFDerivAt (H.grad D) (H.hess D b₀) (b₀+0) := by
        rw [add_zero]; exact h.hasFDerivAt
      exact hf.comp _ (hs _)
    apply ((dual Y).hasFDerivAt.comp 0 hm).congr_of_eventuallyEq
    filter_upwards [hu] with y hy using (ha y hy).fderiv
  intro e
  have he : (b.repr (realize b e)).ofLp = e := by
    simpa only [b.coe_toBasis_repr] using! b.toBasis.equivFun.apply_symm_apply e
  change ⟪H.hess D b₀ (realize b e),realize b e⟫ = _
  rw [← Coef.quadratic b (H.hess D b₀) (realize b e),he]

end Upper

end Sections
end Paper
end
