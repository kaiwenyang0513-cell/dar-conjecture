module

public import Paper.RootSupports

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

/-! ## The common-reference measure formulation of the root inequality

The competitor is bounded above by every supporting plane. Its
largest possible density is precisely the concave root sum. -/

def plane (m : ℕ) (t : ℝ) (P Q : Measure E) :=
  ENNReal.ofReal (cost m t) • P + ENNReal.ofReal (cost m (1-t)) • Q

def SubMass (m : ℕ) (P Q R : Measure E) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, R ≤ plane m t P Q

def RootOrder (m : ℕ) (P Q W : Measure E) : Prop :=
  ∀ R, ∀ [IsFiniteMeasure R], SubMass m P Q R → R ≤ W

instance finite_plane [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsFiniteMeasure (plane m t P Q) := by
  unfold plane
  have : IsFiniteMeasure (ENNReal.ofReal (cost m t) • P) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (cost m (1-t)) • Q) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem plane_real [IsFiniteMeasure P] [IsFiniteMeasure Q] (ht : t ∈ Ioo (0:ℝ) 1)
    (A : Set E) :
    (plane m t P Q).real A = cost m t * P.real A + cost m (1-t) * Q.real A := by
  unfold plane
  rw [measureReal_add_apply ?_ ?_,measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (cost_nonneg m ht.1.le),
    ENNReal.toReal_ofReal (cost_nonneg m (sub_nonneg.mpr ht.2.le))]
  all_goals simp only [Measure.smul_apply,smul_eq_mul];finiteness

theorem SubMass.cell [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (h : SubMass m P Q R) (hm : 0 < m) (A : Set E) :
    R.real A ≤ joinMass m (P.real A) (Q.real A) := by
  apply join_lower hm measureReal_nonneg measureReal_nonneg
  intro t ht
  rw [← plane_real ht]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (h t ht A)

theorem SubMass.map (h : SubMass m P Q R) (hf : Measurable T) :
    SubMass m (P.map T) (Q.map T) (R.map T) := by
  intro t ht
  have hh := Measure.map_mono (h t ht) hf
  rwa [plane,Measure.map_add _ _ hf,Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable] at hh

theorem SubMass.enlarge (h : SubMass m P Q R) (hp : P ≤ U) (hq : Q ≤ V) :
    SubMass m U V R := by
  intro t ht
  apply (h t ht).trans
  apply Measure.le_iff.mpr
  intro A _
  simp only [plane,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp A) bot_le) (mul_le_mul_of_nonneg_left (hq A) bot_le)

end Area

end Paper
end
