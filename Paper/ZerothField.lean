module

public import Paper.SectionReference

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

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Change of reference measure by the zeroth coefficient -/

variable {ν : Measure Y} {A : Y → Matrix (Idx I 0) (Idx I 0) ℝ}

theorem change_weight (hd : Rounded D) (ho : MeasurableSet O)
    (h : Field ν O (H.sectionMatrix b D 0) A) (i : Idx I 0) :
    (H.measure D).restrict O = (ν.restrict O).withDensity (fun z => ENNReal.ofReal (A z i i)) := by
  let : IsFiniteMeasure (H.measure D) := H.finite hd.toSolid
  have hn : 0 ≤ᵐ[ν.restrict O] fun z => A z i i := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (h.entries i i).integrableOn
    intro T ht _
    rw [Measure.restrict_restrict ht,← h.eq _ inter_subset_right (ht.inter ho),
      H.zero b hd (ht.inter ho)]
    exact ENNReal.toReal_nonneg
  ext T ht
  rw [Measure.restrict_apply ht,withDensity_apply _ ht,
    ← ofReal_integral_eq_lintegral_ofReal ((h.entries i i).integrableOn.integrableOn)
      (ae_restrict_of_ae hn),Measure.restrict_restrict ht,
    ← h.eq _ inter_subset_right (ht.inter ho),H.zero b hd (ht.inter ho),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem base_map (hd : Rounded D) (ho : MeasurableSet O) :
    (H.measure D).restrict O = (volume.restrict (H.pull D O)).map (H.globalGrad D) := by
  have he : H.grad D =ᵐ[volume.restrict (H.base D)] H.globalGrad D := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (H.base D) from
      isOpen_interior.measurableSet)] with x hx
    exact (indicator_of_mem hx _).symm
  have hs : H.globalGrad D ⁻¹' O ∩ H.base D = H.pull D O := by
    ext x
    by_cases hx : x ∈ H.base D <;> simp [globalGrad,pull,hx]
  rw [measure,Measure.map_congr he,Measure.restrict_map (H.global_measurable hd) ho,
    Measure.restrict_restrict (H.global_measurable hd ho),hs]

theorem inverse_map (hd : Rounded D) (ho : MeasurableSet O)
    {f : Y → Y} (hf : Measurable f)
    (he : ∀ w ∈ O, H.F.proj '' face D (H.direction w) = {f w}) :
    ((H.measure D).restrict O).map f = volume.restrict (H.pull D O) := by
  rw [H.base_map hd ho,Measure.map_map hf (H.global_measurable hd)]
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem (H.pull_measurable hd ho)] with x hx
  have hh := H.gradient_fiber hd (H.grad D x)
  rw [he _ hx.2] at hh
  have hm : x ∈ ({f (H.grad D x)} : Set Y) :=
    hh ▸ (show x ∈ {y ∈ H.base D | H.grad D y = H.grad D x} from ⟨hx.1,rfl⟩)
  rw [Function.comp_apply,globalGrad,indicator_of_mem hx.1]
  exact (mem_singleton_iff.mp hm).symm

end Upper

end Sections
end Paper
end
