module

public import Paper.AreaOrder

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

namespace Area
open Scalar
variable {m : ℕ} {a b c t s : ℝ}

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P Q R U V W : Measure E} {T : E → F}

/-! ## A single countable family of supporting inequalities suffices -/

abbrev Between := Ioo (0:ℝ) 1

theorem dense_planes [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R]
    {u : ℕ → Between} (hu : DenseRange u) (h : ∀ n, R ≤ plane m (u n) P Q) :
    SubMass m P Q R := by
  intro t ht A
  have hc : Continuous fun t : Between => cost m t.val :=
    continuous_subtype_val.mul ((continuous_subtype_val.inv₀ fun t => t.property.1.ne').pow _)
  have hc' : Continuous fun t : Between => cost m (1-t.val) :=
    (continuous_const.sub continuous_subtype_val).mul (((continuous_const.sub
      continuous_subtype_val).inv₀ fun t => (sub_pos.mpr t.property.2).ne').pow _)
  have ha : Continuous fun t : Between => (plane m t P Q).real A := by
    simp_rw [show ∀ t : Between, (plane m t P Q).real A =
      cost m t * P.real A + cost m (1-t) * Q.real A from fun t => plane_real t.property A]
    exact (hc.mul continuous_const).add (hc'.mul continuous_const)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  exact hu.induction_on (p:=fun t : Between => R.real A ≤ (plane m t P Q).real A)
    ⟨t,ht⟩ (isClosed_le continuous_const ha)
      fun n => (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (h n A)

end Area

end Paper
end
