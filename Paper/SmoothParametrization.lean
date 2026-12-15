module

public import Paper.RadiiNeighborhood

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

/-! ## Substitution of the support parametrization into the geometric identities -/

variable [Nontrivial Y]
omit [FiniteDimensional ℝ X]

theorem Pair.surface (H : Pair K L) (hg : 0 < gap K L (N.u z.2))
    (hq : N.position K L z ≠ 0) (hp : (N.interpolate K L z).PosDef) :
    (N.chart K L).Regular z := by
  refine ⟨H.normal_smooth hg,(H.position_smooth N).contDiffAt,H.affine N z,?_,?_,?_,
    ?_,H.right.smooth_gauge H.second hq,rate_convex H.second⟩
  · rw [H.velocity]
    exact H.rescaled_speed hg
  · intro i
    change ⟪N.scaled K L z.2,Bochner.part (0,N.e i) (N.position K L) z⟫ = 0
    rw [scaled,real_inner_smul_left,H.spatial_tangent,mul_zero]
  · intro i
    rw [H.velocity]
    exact H.speed_normal hg _
  rw [H.metric hg]
  exact hp.smul (inv_pos.mpr hg)

theorem Pair.near (H : Pair K L) (ht : z.1 ∈ Icc 0 1)
    (hg : 0 < gap K L (N.u z.2)) :
    ∀ᶠ w in 𝓝 z, (N.chart K L).Regular w := by
  have hq : N.position K L z ≠ 0 := H.point_nonzero (N.ne_zero _) ht
  have hs : Continuous (fun z : ℝ × X => gap K L (N.u z.2)) :=
    (H.gap_smooth N).continuous.comp continuous_snd
  filter_upwards [H.positive_near N ht,hs.continuousAt.eventually (lt_mem_nhds hg),
    (H.position_smooth N).continuous.continuousAt.eventually (eventually_ne_nhds hq)]
      with w hw h₁ h₂
  exact H.surface h₁ h₂ hw

theorem Pair.valid (H : Pair K L) (ht : z.1 ∈ Icc 0 1)
    (hg : 0 < gap K L (N.u z.2)) :
    (N.chart K L).frame.model.Valid z := Bochner.Surface.metric_valid (H.near ht hg)

theorem Pair.frames (H : Pair K L) (ht : z.1 ∈ Icc 0 1)
    (hg : 0 < gap K L (N.u z.2)) :
    (N.chart K L).frame.Good z := (H.near ht hg).mono fun _ h => h.frames

end NormalChart
end Paper
end
