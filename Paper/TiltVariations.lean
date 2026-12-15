module

public import Paper.TiltHeight
public import Paper.UniformGradients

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

namespace Tilted
variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {q w : Z} {τ σ : V} {O : Set Y}

namespace Planes
variable (C : Planes Y V Z) (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Z] [BorelSpace Z]

/-! ## The function of the tilt at a fixed horizontal point -/

open scoped NNReal

omit [FiniteDimensional ℝ V] in
theorem top_convex (hd : Rounded D) (hq : q ∈ C.room H D) :
    ConvexOn ℝ univ (C.top H D q) := by
  refine ⟨convex_univ,?_⟩
  intro t _ s _ a b ha hb hab
  obtain ⟨x,hx,he,hz⟩ := C.top_attained H hd hq (a • t + b • s)
  rw [← hz,smul_eq_mul,smul_eq_mul]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (C.below H hd hx he t) ha)
    (mul_le_mul_of_nonneg_left (C.below H hd hx he s) hb))
  rw [score,score,score,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  apply le_of_eq
  linear_combination -⟪H.e,x⟫ * hab

omit [FiniteDimensional ℝ V] in
theorem top_lip (hd : Rounded D) (hq : q ∈ C.room H D) :
    ∃ M : ℝ≥0, LipschitzWith M (C.top H D q) := by
  obtain ⟨m,hm⟩ := hd.compact.exists_bound_of_continuousOn
    (C.A.proj.continuous_of_finiteDimensional.comp
      H.F.proj.continuous_of_finiteDimensional).continuousOn
  have he (t s : V) : C.top H D q t - C.top H D q s ≤ (m.toNNReal:ℝ) * dist t s := by
    obtain ⟨x,hx,he,hz⟩ := C.top_attained H hd hq t
    have hi := C.below H hd hx he s
    rw [← hz]
    apply (sub_le_sub_left hi _).trans
    rw [score,score,add_sub_add_left_eq_sub,← inner_sub_left,dist_eq_norm,mul_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((hm x hx).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))
  refine ⟨m.toNNReal,LipschitzWith.of_dist_le_mul fun t s => ?_⟩
  rw [Real.dist_eq]
  exact abs_le'.mpr ⟨he t s,by rw [neg_sub,dist_comm];exact he s t⟩

omit [FiniteDimensional ℝ V] in
theorem maximizing (hd : Rounded D) (hv : σ ∈ C.domain H D q)
    (he : C.partialSlope H D q σ = τ) (ht : DifferentiableAt ℝ (C.top H D q) τ) :
    fderiv ℝ (C.top H D q) τ = innerSL ℝ σ := by
  let x := H.graph D (C.join σ q)
  have hx : x ∈ D := (H.tangent hd.toSolid (b₀:=C.join σ q) hv).1
  have hq : C.out H x = q := by
    change C.B.proj (H.F.proj (H.graph D (C.join σ q))) = _
    rw [H.first,C.snd]
  have hm : IsLocalMin (fun t => C.top H D q t - C.score H t x) τ := by
    apply Eventually.of_forall
    intro t
    change C.top H D q τ - C.score H τ x ≤ C.top H D q t - C.score H t x
    rw [show C.score H τ x = _ from (C.transfer H hd hv he).2,sub_self]
    exact sub_nonneg.mpr (C.below H hd hx hq t)
  have hh : HasFDerivAt (fun t => C.score H t x) (innerSL ℝ σ) τ := by
    have hw : C.A.proj (H.F.proj x) = σ := by unfold x;rw [H.first,C.fst]
    simp only [score,hw,real_inner_comm σ]
    exact (innerSL ℝ σ).hasFDerivAt.const_add _
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (ht.hasFDerivAt.sub hh))

end Planes

end Tilted

end Sections
end Paper
end
