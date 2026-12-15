module

public import Paper.ZeroSum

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

open WithLp
namespace SectionSpace
variable {N : ℕ} [NeZero N]

/-! ## Splitting off the row N^(-1/2) sum x_i

The orthogonal equivalence proves the section formula with no
indeterminate normalization of Lebesgue measure. -/

section algebra
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

def scaleN (N : ℕ) : ℝ := Real.sqrt (N:ℝ)

theorem scale_pos (N : ℕ) [NeZero N] : 0 < scaleN N := by
  unfold scaleN
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))

theorem scale_sq (N : ℕ) : scaleN N * scaleN N = (N:ℝ) :=
  Real.mul_self_sqrt (Nat.cast_nonneg N)

def normalized (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (N : ℕ) [NeZero N] : Slots X N →ₗ[ℝ] X := (scaleN N)⁻¹ • total X N

def lift (N : ℕ) [NeZero N] (y : X) : Slots X N := diagonal N ((scaleN N)⁻¹ • y)

theorem lift_apply (y : X) (i : ZMod N) : lift N y i = (scaleN N)⁻¹ • y := rfl

theorem lift_zero : lift N (0:X) = 0 := by
  ext i
  rw [lift_apply,smul_zero]
  rfl

theorem lift_add (x y : X) : lift N (x+y) = lift N x + lift N y := by
  ext i
  exact smul_add _ _ _

theorem lift_smul (a : ℝ) (x : X) : lift N (a • x) = a • lift N x := by
  ext i
  exact smul_comm _ _ _

theorem total_lift (y : X) : total X N (lift N y) = scaleN N • y := by
  rw [lift,total_diag,← scale_sq N,mul_smul,smul_inv_smul₀ (scale_pos N).ne']

theorem normalized_apply (x : Slots X N) :
    normalized X N x = (scaleN N)⁻¹ • total X N x := rfl

theorem normalized_lift (y : X) : normalized X N (lift N y) = y := by
  rw [normalized_apply,total_lift,inv_smul_smul₀ (scale_pos N).ne']

theorem normalized_kernel (z : E X N) : normalized X N z.val = 0 := by
  rw [normalized_apply,show total X N z.val = 0 from z.property,smul_zero]

theorem normalized_add (z : E X N) (y : X) : normalized X N (z.val + lift N y) = y := by
  rw [map_add,normalized_kernel,zero_add,normalized_lift]

theorem adjoint (x : Slots X N) (y : X) : ⟪x,lift N y⟫ = ⟪normalized X N x,y⟫ := by
  simp only [PiLp.inner_apply,lift_apply,normalized_apply,total_apply,real_inner_smul_right,
    real_inner_smul_left,sum_inner,Finset.mul_sum]

def residual (x : Slots X N) : E X N :=
  ⟨x-lift N (normalized X N x),by
    rw [LinearMap.mem_ker,map_sub,total_lift,normalized_apply,
      smul_inv_smul₀ (scale_pos N).ne',sub_self]⟩

theorem residual_add (z : E X N) (y : X) : residual (z.val + lift N y) = z := by
  apply Subtype.ext
  change _ - lift N (normalized X N (z.val + lift N y)) = _
  rw [normalized_add,add_sub_cancel_right]

theorem pythagoras (z : E X N) (y : X) :
    ‖z.val + lift N y‖ = ‖toLp 2 (z,y)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_add_right,
    adjoint,normalized_add,inner_add_left,real_inner_comm z.val (lift N y),
    adjoint,normalized_kernel,inner_zero_left,add_zero,WithLp.prod_inner_apply]
  rfl

def split (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (N : ℕ) [NeZero N] : WithLp 2 (E X N × X) ≃ₗᵢ[ℝ] Slots X N where
  toFun p := p.ofLp.1.val + lift N p.ofLp.2
  invFun x := toLp 2 (residual x,normalized X N x)
  left_inv p := by simp only [residual_add,normalized_add]
  right_inv x := sub_add_cancel _ _
  map_add' p q := by
    change (p.ofLp.1.val + q.ofLp.1.val) + lift N (p.ofLp.2+q.ofLp.2) = _
    rw [lift_add]
    abel
  map_smul' a p := by
    change a • p.ofLp.1.val + lift N (a • p.ofLp.2) = a • (p.ofLp.1.val + lift N p.ofLp.2)
    rw [lift_smul,smul_add]
  norm_map' p := pythagoras p.ofLp.1 p.ofLp.2

end algebra

theorem product_preserving (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (N : ℕ) [NeZero N] :
    MeasurePreserving (fun p : E X N × X => p.1.val + lift N p.2) volume volume :=
  (split X N).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

def splitMeasurable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (N : ℕ) [NeZero N] :
    (E X N × X) ≃ᵐ Slots X N :=
  (MeasurableEquiv.toLp 2 _).trans (split X N).toHomeomorph.toMeasurableEquiv

theorem section_formula {f : Slots X N → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = ∫ y : X, (∫ z : E X N, f (z.val + lift N y)) := by
  let e := splitMeasurable X N
  have h : MeasurePreserving e volume volume := product_preserving X N
  rw [← h.integral_comp']
  exact integral_prod_symm (f ∘ e) (h.integrable_comp_emb e.measurableEmbedding |>.mpr hf)

end SectionSpace

end Paper
end
