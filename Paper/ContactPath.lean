module

public import Paper.StereographicChart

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

/-! ## The affine motion of a support point at a fixed normal -/

omit [FiniteDimensional ℝ X] in
theorem Pair.point_pairing (H : Pair K L) (hu : u ≠ 0) (t : ℝ) :
    ⟪u,point K L t u⟫ = (1-t)*ht K u + t*ht L u := by
  rw [point,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    (H.left.contact_mem hu).2,(H.right.contact_mem hu).2]

omit [FiniteDimensional ℝ X] in
theorem Pair.speed_pairing (H : Pair K L) (hu : u ≠ 0) :
    ⟪u,speed K L u⟫ = gap K L u := by
  rw [speed,inner_sub_right,(H.left.contact_mem hu).2,(H.right.contact_mem hu).2,gap]

omit [FiniteDimensional ℝ X] in
theorem Pair.point_nonzero (H : Pair K L) (hu : u ≠ 0) (ht : t ∈ Icc (0:ℝ) 1) :
    point K L t u ≠ 0 := by
  intro he
  have hh := H.point_pairing hu t
  rw [he,inner_zero_right] at hh
  rcases ht.1.eq_or_lt with h|h
  · rw [← h] at hh
    exact (ht_pos H.first hu).ne (by simpa using hh)
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ht_pos H.first hu).le)
    (mul_pos h (ht_pos H.second hu))).ne hh

omit [FiniteDimensional ℝ X] in
theorem Pair.point_smooth (H : Pair K L) (hu : u ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Y => point K L z.1 z.2) (t,u) :=
  ((contDiffAt_const.sub contDiffAt_fst).smul
    ((H.left.smooth_contact hu).comp (t,u) (f:=Prod.snd) contDiffAt_snd)).add
    (contDiffAt_fst.smul ((H.right.smooth_contact hu).comp (t,u) (f:=Prod.snd) contDiffAt_snd))

omit [FiniteDimensional ℝ X] in
theorem Pair.position_smooth (H : Pair K L) (N : NormalChart X Y I) :
    ContDiff ℝ ∞ (N.position K L) :=
  contDiff_iff_contDiffAt.mpr fun z => (H.point_smooth (N.ne_zero z.2) z.1).comp z
    (f:=fun z : ℝ × X => (z.1,N.u z.2))
    (contDiffAt_fst.prodMk (N.smooth.contDiffAt.comp z contDiffAt_snd))

omit [FiniteDimensional ℝ X] in
theorem Pair.velocity (H : Pair K L) (N : NormalChart X Y I) (z : ℝ × X) :
    (N.chart K L).vel none z = speed K L (N.u z.2) := by
  have ht := (Bochner.rate (x:=z) (H.position_smooth N).contDiffAt (1,0)).along
  have hd : HasDerivAt (fun s : ℝ => N.position K L (z+s • (1,0))) (speed K L (N.u z.2)) 0 := by
    simp only [position,point,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
      smul_zero,smul_eq_mul,mul_one,add_zero]
    have hh := (hasDerivAt_id' (0:ℝ)).const_add z.1
    convert ((hh.const_sub 1).smul_const (contact K (N.u z.2))).add
      (hh.smul_const (contact L (N.u z.2))) using 1
    rw [speed,neg_smul,one_smul,one_smul,add_comm,sub_eq_add_neg]
  exact ht.unique hd

omit [FiniteDimensional ℝ X] in
theorem Pair.affine (H : Pair K L) (N : NormalChart X Y I) (z : ℝ × X) :
    Bochner.part (1,0) ((N.chart K L).vel none) z = 0 := by
  have hs : ContDiffAt ℝ ∞ ((N.chart K L).vel none) z :=
    Bochner.part_smooth (H.position_smooth N).contDiffAt (1,0)
  have ht := (Bochner.rate hs (1,0)).along
  have he : (fun s : ℝ => (N.chart K L).vel none (z+s • (1,0))) =
      fun _ => speed K L (N.u z.2) := by
    funext s
    rw [H.velocity]
    simp
  rw [he] at ht
  exact ht.unique (hasDerivAt_const _ _)

end NormalChart
end Paper
end
