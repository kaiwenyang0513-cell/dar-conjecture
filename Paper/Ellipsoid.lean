module

public import Paper.Unit
public import Paper.Normalize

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

open Metric
namespace John
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The inscribed ellipsoid used in Proposition 2.1

The objective is the absolute value of the determinant. All affine
images are admitted, including singular ones in the compactness argument.
-/

abbrev Endo (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] := X →ₗ[ℝ] X

def Fits (D : Set X) (c : X) (A : Endo X) : Prop := ∀ x : X, ‖x‖ ≤ 1 → c + A x ∈ D

structure Optimal (D : Set X) (c : X) (A : Endo X) : Prop where
  fits : Fits D c A
  det : LinearMap.det A ≠ 0
  maximal : ∀ (y : X) (T : Endo X), Fits D y T → |LinearMap.det T| ≤ |LinearMap.det A|

structure Position (D : Set X) : Prop where
  convex : Convex ℝ D
  ball : ∀ x : X, ‖x‖ ≤ 1 → x ∈ D
  maximal : ∀ (y : X) (T : Endo X), Fits D y T → |LinearMap.det T| ≤ 1

def feasible (D : Set X) : Set (X × (X →L[ℝ] X)) := {p | Fits D p.1 p.2}

omit [FiniteDimensional ℝ X] in
theorem feasible_closed (hd : IsClosed D) : IsClosed (feasible D) := by
  have he : feasible D = ⋂ x : X, ⋂ (_ : ‖x‖ ≤ 1),
      (fun p : X × (X →L[ℝ] X) => p.1 + p.2 x) ⁻¹' D := by
    ext p
    simp only [feasible,Fits,mem_ofPred_eq,mem_iInter,mem_preimage]
    rfl
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    hd.preimage (continuous_fst.add (continuous_snd.clm_apply continuous_const))

theorem feasible_compact (hd : Window D) : IsCompact (feasible D) := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0:X)).mp hd.compact.isBounded
  have h₀ : 0 ≤ r := (norm_nonneg (0:X)).trans
    (mem_closedBall_zero_iff.mp (hr (interior_subset hd.zero)))
  refine (hd.compact.prod (isCompact_closedBall (0:X →L[ℝ] X) (r+r))).of_isClosed_subset
    (feasible_closed hd.compact.isClosed) ?_
  rintro ⟨c,A⟩ (ha : Fits D c A)
  have hc : c ∈ D := by simpa using ha 0 (by simp)
  refine ⟨hc,mem_closedBall_zero_iff.mpr
    (ContinuousLinearMap.opNorm_le_of_unit_norm (add_nonneg h₀ h₀) ?_)⟩
  intro x hx
  have hb := mem_closedBall_zero_iff.mp (hr (ha x hx.le))
  have he : ‖c + A x - c‖ ≤ r+r := (norm_sub_le _ _).trans
    (add_le_add hb (mem_closedBall_zero_iff.mp (hr hc)))
  simpa using he

theorem exists_optimal (hd : Window D) : ∃ c : X, ∃ A : Endo X, Optimal D c A := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hd.zero)
  let A := r • (ContinuousLinearMap.id ℝ X)
  have ha : ((0:X),A) ∈ feasible D := by
    intro x hx
    change (0:X) + r • x ∈ D
    rw [zero_add]
    apply hsub
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hx
  have hc : Continuous (fun p : X × (X →L[ℝ] X) => |p.2.det|) :=
    (ContinuousLinearMap.continuous_det.comp continuous_snd).abs
  obtain ⟨⟨c,T⟩,hT,hmax⟩ := (feasible_compact hd).exists_isMaxOn ⟨_,ha⟩ hc.continuousOn
  refine ⟨c,T,hT,?_,fun y B hB => hmax (show (y,LinearMap.toContinuousLinearMap B) ∈
    feasible D from hB)⟩
  have ht : |LinearMap.det (r • (LinearMap.id : Endo X))| ≤ |LinearMap.det T.toLinearMap| :=
    hmax ha
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,abs_of_pos (pow_pos hr _)] at ht
  exact abs_pos.mp ((pow_pos hr d).trans_le ht)

def invertible {A : Endo X} (h : LinearMap.det A ≠ 0) : X ≃ₗ[ℝ] X :=
  LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr h)

theorem invertible_apply {A : Endo X} (h : LinearMap.det A ≠ 0) (x : X) :
    invertible h x = A x := LinearMap.equivOfIsUnitDet_apply _ x

theorem invertible_map {A : Endo X} (h : LinearMap.det A ≠ 0) :
    (invertible h).toLinearMap = A := LinearMap.coe_equivOfIsUnitDet _

def pull (D : Set X) (c : X) (A : Endo X) := {x | c + A x ∈ D}

variable {A : Endo X} {c : X}

omit [FiniteDimensional ℝ X] in
theorem Optimal.position (h : Optimal D c A) (hd : Convex ℝ D) : Position (pull D c A) := by
  refine ⟨?_,h.fits,?_⟩
  · intro x hx y hy a b ha hb hab
    change c + A (a • x + b • y) ∈ D
    have he : c + A (a • x + b • y) = a • (c + A x) + b • (c + A y) := by
      rw [map_add,map_smul,map_smul,smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
    rw [he]
    exact hd hx hy ha hb hab
  intro y T hy
  have hfit : Fits D (c + A y) (A.comp T) := by
    intro x hx
    rw [LinearMap.comp_apply,add_assoc,← map_add]
    exact hy x hx
  have he := h.maximal _ _ hfit
  rw [LinearMap.det_comp,abs_mul] at he
  exact le_of_mul_le_mul_left (he.trans_eq (mul_one _).symm) (abs_pos.mpr h.det)

end John

end Paper
end
