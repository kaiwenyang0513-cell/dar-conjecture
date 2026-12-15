module

public import Paper.RescaledNormal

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

/-! ## Positive definiteness in arbitrary spherical coordinates -/

def tangentMap (N : NormalChart X Y I) (x : X) (i : I) := fderiv ℝ N.u x (N.e i)
def radii (N : NormalChart X Y I) (D : Set Y) (x : X) :=
  Bochner.secondMatrix (ht D) (N.u x) (N.tangentMap x)

omit [FiniteDimensional ℝ X]

theorem radii_positive (N : NormalChart X Y I) (h : SmoothBody D) (x : X) :
    (N.radii D x).PosDef := by
  have hu := N.ne_zero x
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    exact (h.smooth _ hu).isSymmSndFDerivAt (by simp) _ _
  intro a ha
  rw [star_trivial]
  change 0 < Compound.eval (Bochner.secondMatrix (ht D) (N.u x) (N.tangentMap x)) a
  let v := N.e.toBasis.equivFun.symm a
  have hv : v ≠ 0 := (map_ne_zero_iff _ N.e.toBasis.equivFun.symm.injective).mpr ha
  have hm : (∑ i, a i • N.tangentMap x i) = fderiv ℝ N.u x v := by
    simp only [v,Basis.equivFun_symm_apply,map_sum,map_smul,tangentMap]
    rfl
  rw [Bochner.second_eval,hm,← h.contact_hessian hu,real_inner_comm]
  exact h.curvature_pos (N.unit x) (N.tangent x v)
    ((map_ne_zero_iff _ (N.immersive x)).mpr hv)

omit [FiniteDimensional ℝ Y] in
theorem radii_smooth (N : NormalChart X Y I) (h : SmoothBody D) :
    ContDiff ℝ ∞ (N.radii D) := by
  have hc : ContDiff ℝ ∞ (fun x => fderiv ℝ (fderiv ℝ (ht D)) (N.u x)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (((h.smooth _ (N.ne_zero x)).fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).comp
        x N.smooth.contDiffAt
  have ht (i : I) : ContDiff ℝ ∞ (N.tangentMap · i) :=
    (N.smooth.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  exact contDiff_iff_contDiffAt.mpr fun x => Bochner.smooth_matrix fun i j =>
    ((hc.clm_apply (ht j)).clm_apply (ht i)).contDiffAt

def interpolate (N : NormalChart X Y I) (K L : Set Y) (z : ℝ × X) :=
  (1-z.1) • N.radii K z.2 + z.1 • N.radii L z.2

omit [FiniteDimensional ℝ Y] in
theorem Pair.interpolate_smooth (H : Pair K L) (N : NormalChart X Y I) :
    ContDiff ℝ ∞ (N.interpolate K L) :=
  ((contDiff_const.sub contDiff_fst).smul ((N.radii_smooth H.left).comp contDiff_snd)).add
    (contDiff_fst.smul ((N.radii_smooth H.right).comp contDiff_snd))

theorem Pair.interpolate_symm (H : Pair K L) (N : NormalChart X Y I) (z : ℝ × X) :
    (N.interpolate K L z).IsHermitian :=
  ((N.radii_positive H.left z.2).isHermitian.smul (IsSelfAdjoint.all _)).add
    ((N.radii_positive H.right z.2).isHermitian.smul (IsSelfAdjoint.all _))

theorem Pair.interpolate_pos (H : Pair K L) (N : NormalChart X Y I) (ht : z.1 ∈ Icc 0 1) :
    (N.interpolate K L z).PosDef := by
  rcases ht.2.eq_or_lt with h|h
  · simpa only [interpolate,h,sub_self,zero_smul,zero_add,one_smul] using!
      N.radii_positive H.right z.2
  exact ((N.radii_positive H.left z.2).smul (sub_pos.mpr h)).add_posSemidef
    ((N.radii_positive H.right z.2).posSemidef.smul ht.1)

end NormalChart
end Paper
end
