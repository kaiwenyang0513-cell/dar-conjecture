module

public import Paper.SphereDifferential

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

open ConvexVol.Radial
variable [Nontrivial X]
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Radial projection has identity derivative along the tangent plane -/

def shape (D : Set X) (u x : X) :=
  (fderiv ℝ (Gauge.normal D) x).comp (tangentProj u)

theorem radial_derivative (hd : Window D) (ha : Padded D a) (hx : x ∈ frontier D) :
    DifferentiableAt ℝ (project D) x ∧
      ∀ v : X, ⟪Gauge.normal D x,v⟫ = 0 → fderiv ℝ (project D) x v = v := by
  have hn : x ≠ 0 := fun he => hx.2 (he.symm ▸ hd.zero)
  have h := (hasDerivAt_inv (rate_pos hd hn).ne').comp_hasFDerivAt _ (Gauge.derivative hd ha hn)
  have hf := h.smul (hasFDerivAt_id x)
  refine ⟨hf.differentiableAt,fun v hv => ?_⟩
  change fderiv ℝ ((((fun y : ℝ => y⁻¹) ∘ rate D) • (id : X → X))) x v = v
  rw [hf.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,Function.comp_apply,
    Gauge.gradient,normalized,real_inner_smul_left,hv,(Gauge.edge hd).mp hx]
  simp

theorem normal_at (hd : Window D) (ha : Padded D a) (hu : ‖u‖ = 1) (hx : x ∈ face D u) :
    Gauge.normal D x = u := by
  have hb := Gauge.boundary hd.toSolid hx (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hn : x ≠ 0 := fun he => hb.2 (he.symm ▸ hd.zero)
  exact ha.unique hd.toSolid (Gauge.unit hd hn) hu (Gauge.normal_face hd hb) hx

end Sections
end Paper
end
