module

public import Paper.GraphSlope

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

/-! ## The supporting gradient and the face under one slope -/

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem dot (b w : Y) (t : ℝ) :
    ⟪H.direction w,H.F.join H.e b t⟫ = ⟪w,b⟫ + t := by
  rw [H.dot_join,direction,H.normal.first,real_inner_comm H.e,H.normal.last,mul_one]

theorem tangent (hd : Solid D) (hb : b₀ ∈ H.base D) :
    H.graph D b₀ ∈ face D (H.direction (H.grad D b₀)) := by
  obtain ⟨⟨_,hx⟩,hu⟩ := H.normal_spec hd hb
  rwa [grad,H.direction_slope hu,Face.direction hd (inv_pos.mpr hu)]

theorem gradient_fiber (hd : Rounded D) (w : Y) :
    {b ∈ H.base D | H.grad D b = w} = H.F.proj '' face D (H.direction w) := by
  ext b
  constructor
  · rintro ⟨hb,rfl⟩
    exact ⟨_,H.tangent hd.toSolid hb,H.first _ _⟩
  · rintro ⟨x,hx,rfl⟩
    have hi : 0 < ⟪H.direction w,H.e⟫ := by
      rw [direction,real_inner_comm H.e,H.normal.last]
      exact zero_lt_one
    exact ⟨H.over_interior hd hi hx,(H.grad_eq hd hi hx).trans (H.slope_direction w)⟩

theorem support (hd : Solid D) (hb : b₀ ∈ H.base D) (hc : c₀ ∈ H.F.proj '' D) :
    ⟪H.grad D b₀,c₀-b₀⟫ ≤ H.neg D c₀-H.neg D b₀ := by
  have h₁ := hd.le (H.direction (H.grad D b₀)) (H.graph_mem hd hc)
  rw [← (H.tangent hd hb).2,graph,graph,H.dot,H.dot] at h₁
  rw [inner_sub_right]
  linarith only [h₁]

theorem grad_continuous (hd : Rounded D) : ContinuousOn (H.grad D) (H.base D) := by
  obtain ⟨r,hp⟩ := hd.padded
  have h₀ := (outward_lip hd.toSolid hp).continuousOn.comp (H.continuous hd.toSolid)
    (show MapsTo (H.graph D) (H.base D) (frontier D) from
      fun _ hb => H.edge hd.toSolid (interior_subset hb))
  exact ((h₀.inner continuousOn_const).inv₀ fun b hb => (H.normal_spec hd.toSolid hb).2.ne').smul
    (H.F.proj.continuous_of_finiteDimensional.comp_continuousOn h₀)

theorem derivative (hd : Rounded D) (hb : b₀ ∈ H.base D) :
    HasFDerivAt (H.neg D) (innerSL ℝ (H.grad D b₀)) b₀ := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have h₀ := (H.grad_continuous hd).continuousAt (isOpen_interior.mem_nhds hb)
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp h₀.tendsto
  filter_upwards [ht.eventually (gt_mem_nhds hε),isOpen_interior.mem_nhds hb] with z hz h
  have ha := H.support hd.toSolid hb (interior_subset h)
  have hc := H.support hd.toSolid h (interior_subset hb)
  rw [innerSL_apply_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _))
  apply le_trans _ (real_inner_le_norm _ _)
  rw [inner_sub_left,← neg_sub b₀ z,inner_neg_right,inner_neg_right]
  linarith only [hc]

end Upper

end Sections
end Paper
end
