module

public import Paper.SmoothPolynomial
public import Mathlib.Topology.Algebra.Star.Unitary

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

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

namespace Rotations
open scoped ContDiff

/-! ## The compact group of orientation-preserving linear isometries -/

abbrev OGroup (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] := unitary (X →L[ℝ] X)

theorem compact_orthogonal : CompactSpace (OGroup X) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : X →L[ℝ] X) 1).of_isClosed_subset isClosed_unitary
  intro g hg
  rw [mem_closedBall_zero_iff]
  apply g.opNorm_le_bound zero_le_one
  intro z
  rw [one_mul]
  exact (Unitary.norm_map (⟨g,hg⟩ : OGroup X) z).le

theorem det_mul (g h : OGroup X) : (g*h).val.det = g.val.det * h.val.det :=
  LinearMap.det_comp g.val.toLinearMap h.val.toLinearMap

def proper (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : Subgroup (OGroup X) where
  carrier := {g | g.val.det = 1}
  one_mem' := LinearMap.det_id
  mul_mem' := by
    intro g h hg hh
    exact (det_mul g h).trans (by rw [show g.val.det = 1 from hg,show h.val.det = 1 from hh,one_mul])
  inv_mem' := by
    intro g hg
    have he := det_mul g⁻¹ g
    rw [inv_mul_cancel,show g.val.det = 1 from hg,mul_one] at he
    exact he.symm.trans LinearMap.det_id

abbrev GroupOf (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] := ↥(proper X)

scoped instance : CompactSpace (GroupOf X) := by
  have := compact_orthogonal (X:=X)
  apply isCompact_iff_compactSpace.mp
  have hc : Continuous (fun g : OGroup X => g.val.det) :=
    ContinuousLinearMap.continuous_det.comp continuous_subtype_val
  exact (isClosed_eq hc continuous_const).isCompact

def act (g : GroupOf X) : X →L[ℝ] X := g.val.val

theorem act_cont : Continuous (act (X:=X)) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem act_one (x : X) : act 1 x = x := rfl

theorem act_mul (g h : GroupOf X) (x : X) :
    act (g*h) x = act g (act h x) := rfl

theorem act_norm (g : GroupOf X) (x : X) : ‖act g x‖ = ‖x‖ := Unitary.norm_map g.val x

theorem act_injective : Function.Injective (act (X:=X)) := by
  intro g h he
  exact Subtype.ext (Subtype.ext he)

def law (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : Measure (GroupOf X) := Measure.haar

scoped instance : (law X).IsHaarMeasure := by unfold law;infer_instance

end Rotations

end Sections
end Paper
end
