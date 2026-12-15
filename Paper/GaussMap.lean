module

public import Paper.SlopeSphere
public import Paper.RadialDerivative
public import Paper.SymmetricGraph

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

variable [Nontrivial X]

/-! ## Differentiating the Gauss map at a twice differentiable graph point -/

def horizontalRay (D : Set X) (v : X) := H.F.proj (Radial.project D v)

theorem local_normal (hd : Window D) (ha : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (ht : 0 < ⟪u,H.e⟫) :
    Gauge.normal D =ᶠ[𝓝 x] H.sphereMap ∘ H.grad D ∘ H.horizontalRay D := by
  have hb := Gauge.boundary hd.toSolid hx (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hn : x ≠ 0 := fun he => hb.2 (he.symm ▸ hd.zero)
  have hc : ContinuousAt (fun z => ⟪Gauge.normal D z,H.e⟫) x :=
    (Gauge.normal_cont hd ha hn).inner continuousAt_const
  have hp : 0 < ⟪Gauge.normal D x,H.e⟫ := by rw [normal_at hd ha hu hx]; exact ht
  filter_upwards [eventually_ne_nhds hn,hc.eventually (lt_mem_nhds hp)] with z hz he
  obtain ⟨hz',hf⟩ := Gauge.normal_spec hd hz
  change Gauge.normal D z = H.sphereMap (H.grad D (H.F.proj (Radial.project D z)))
  rw [H.grad_eq ⟨hd.toSolid,_,ha⟩ he hf,H.sphere_inverse hz' he]

theorem gauss_derivative (hd : Window D) (ha : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (ht : 0 < ⟪u,H.e⟫)
    (hg : DifferentiableAt ℝ (H.grad D) (H.F.proj x)) :
    DifferentiableAt ℝ (Gauge.normal D) x ∧
      ∀ v, shape D u x v =
        H.slopeDiff u (H.hess D (H.F.proj x) (H.F.proj (tangentProj u v))) := by
  have hb := Gauge.boundary hd.toSolid hx (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  obtain ⟨hp,hv⟩ := radial_derivative hd ha hb
  have he : H.horizontalRay D x = H.F.proj x := by
    rw [horizontalRay,Gauge.project_eq hd hb]
  have hr : HasFDerivAt (H.horizontalRay D)
      (H.F.proj.toContinuousLinearMap.comp (fderiv ℝ (Radial.project D) x)) x :=
    H.F.proj.toContinuousLinearMap.hasFDerivAt.comp _ hp.hasFDerivAt
  have hf : HasFDerivAt (H.grad D) (H.hess D (H.F.proj x)) (H.horizontalRay D x) := by
    rw [he]; exact hg.hasFDerivAt
  have hs : HasFDerivAt H.sphereMap (H.slopeDiff u) ((H.grad D ∘ H.horizontalRay D) x) := by
    rw [Function.comp_apply,he,H.grad_eq ⟨hd.toSolid,_,ha⟩ ht hx]
    exact H.sphere_derivative hu ht
  have hh := (hs.comp x (hf.comp x hr)).congr_of_eventuallyEq (H.local_normal hd ha hu hx ht)
  refine ⟨hh.differentiableAt,fun v => ?_⟩
  rw [normal_at hd ha hu hx] at hv
  rw [shape,hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply,hv _ (tangent_orthogonal hu v)]
  rfl

end Upper

end Sections
end Paper
end
