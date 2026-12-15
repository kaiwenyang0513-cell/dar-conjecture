module

public import Paper.LabelDerivative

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

variable (N : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

namespace Front
variable {N} (h : N.Front K L T)
include h

/-! ## Duality of the differential of the rescaled normal with the velocity frame -/

theorem split (hz : z ∈ N.normalSlab K L T) (w : Y) :
    ∃ s : ℝ, w = s • speed K L (N.u z.2) +
      fderiv ℝ (N.position K L) z (0,fderiv ℝ (N.label K L) (N.position K L z) w) := by
  let D := fderiv ℝ (N.position K L) z
  let E := LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap (h.rank hz) N.toAmbient.toLinearEquiv.finrank_eq
  obtain ⟨⟨s,v⟩,he⟩ := E.surjective w
  change D (s,v) = w at he
  have hl : fderiv ℝ (N.label K L) (N.position K L z) (D (s,v)) = v :=
    DFunLike.congr_fun (h.position_label hz) (s,v)
  have hs : D (1,0) = speed K L (N.u z.2) := h.pair.velocity N z
  refine ⟨s,?_⟩
  rw [← he,hl,← hs,← map_smul]
  change D (s,v) = D (s • ((1:ℝ),(0:X))) + D (0,v)
  rw [← map_add]
  simp

theorem pairing (hz : z ∈ N.normalSlab K L T) (i : I) (w : Y) :
    ⟪fderiv ℝ (N.scaled K L) z.2 (N.e i),w⟫ =
      ∑ j, N.e.toBasis.repr (fderiv ℝ (N.label K L) (N.position K L z) w) j *
        (N.chart K L).R z j i := by
  obtain ⟨s,he⟩ := h.split hz w
  conv_lhs => rhs; rw [he]
  rw [inner_add_right,real_inner_smul_right,h.pair.speed_normal (h.gap_at hz),mul_zero,zero_add]
  let v := fderiv ℝ (N.label K L) (N.position K L z) w
  have hv : (0,v) = ∑ j, N.e.toBasis.repr v j • ((0:ℝ),N.e j) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    simpa only [Prod.snd_sum,Prod.smul_snd,OrthonormalBasis.coe_toBasis] using
      (N.e.toBasis.sum_repr v).symm
  change ⟪_,fderiv ℝ (N.position K L) z (0,v)⟫ = _
  rw [hv,map_sum,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,real_inner_smul_right]
  have hh : (N.chart K L).R z j i = (N.chart K L).R z i j :=
    congrFun (congrFun (isHermitian_iff_isSymm.mp (h.metric_pos hz).isHermitian) i) j
  rw [hh]
  rfl

variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)

theorem matrix (hz : z ∈ N.normalSlab K L T) :
    coord N.e.toBasis d.toBasis (fderiv ℝ (N.scaled K L) z.2) =
    (coord d.toBasis N.e.toBasis (fderiv ℝ (N.label K L) (N.position K L z)))ᵀ *
      (N.chart K L).R z := by
  ext j i
  rw [coord_inner,OrthonormalBasis.coe_toBasis,real_inner_comm,h.pairing hz,Matrix.mul_apply]
  simp only [transpose_apply,coord_apply,OrthonormalBasis.coe_toBasis]

end Front

end NormalChart
end Paper
end
