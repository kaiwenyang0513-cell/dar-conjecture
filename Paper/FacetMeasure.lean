module

public import Paper.SectionReference
public import Paper.EndpointArea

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

variable {O : Set Y}

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The zero-dimensional slope space and facet masses -/

variable [Subsingleton Y]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem facet_base (hd : D.Nonempty) : H.base D = univ := by
  obtain ⟨x,hx⟩ := hd
  have he : H.F.proj '' D = univ := eq_univ_of_forall
    fun _ => ⟨x,hx,Subsingleton.elim _ _⟩
  rw [base,he,interior_univ]

theorem facet_mass (hd : Rounded D) (ho : O.Nonempty) : H.measure D O = 1 := by
  have he : O = univ := eq_univ_of_forall fun y => (Subsingleton.elim ho.choose y) ▸ ho.choose_spec
  have hV : volume (univ : Set Y) = 1 := by
    have hh := Growth.zero_volume (X:=Y)
    rw [measureReal_def] at hh
    have ht : volume (univ : Set Y) ≠ ∞ := fun ht => by
      rw [ht,ENNReal.toReal_top] at hh; exact zero_ne_one hh
    rw [← ENNReal.ofReal_toReal ht,hh,ENNReal.ofReal_one]
  rw [he,H.apply hd MeasurableSet.univ,pull,H.facet_base hd.ne,preimage_univ,inter_univ,hV]

end Upper

end Sections
end Paper
end
