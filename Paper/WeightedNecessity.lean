module

public import Paper.PencilProduct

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

/-! ## Necessity in the weighted classification -/

theorem factor_trivial {E : Submodule ℝ X} (hu : Factor false E D) (he : E = ⊥) : D = 0 := by
  ext x
  constructor
  · intro hx
    have h : x ∈ E := hu.2.2.1 hx
    rw [he] at h
    exact (show x = 0 from h)
  intro hx
  rw [show x = 0 from hx]
  exact (show (0:E) ∈ E.subtype ⁻¹' D from interior_subset hu.2.2.2.1)

variable [Nontrivial X]

theorem Pair.model (h : Pair s K L) (H : TheoremB) : Model false K L := by
  obtain ⟨A,_,ha,hb,hk,hl⟩ := h.pencil H
  let r := s-1
  have hr : r ∈ Ioo (0:ℝ) 1 := h.parameter
  have hp : Pair (1+r) (A.body r) (r • A.body r⁻¹) := by
    rw [← hk,← hl,show 1+r=s by unfold r;ring]
    exact h
  obtain ⟨_,hw⟩ := Pencil.full_power H hr ha hb hp
  have hc := Pencil.complementary hw
  have hh := Pencil.around ha hb hr.2
  have hu : Factor false A.E₀ A.U := Pencil.section_factor A.base _
  have hv : Factor false A.E₁ A.W := Pencil.section_factor A.base _
  have he : K = A.U + r • A.W := hk.trans (Pencil.product_body hh hc hr.1)
  have he' : L = r • A.U + A.W := by
    rw [hl,Pencil.product_body hh hc (inv_pos.mpr hr.1),smul_add_sets,smul_inv_smul₀ hr.1.ne']
  by_cases h₀ : A.E₀ = ⊥
  · exact .inl ⟨r⁻¹,inv_pos.mpr hr.1,by simp [he,he',factor_trivial hu h₀,inv_smul_smul₀ hr.1.ne']⟩
  by_cases h₁ : A.E₁ = ⊥
  · exact .inl ⟨r,hr.1,by simp [he,he',factor_trivial hv h₁]⟩
  exact .inr ⟨_,_,_,_,r,hc,h₀,h₁,hr.1,hr.2,hu,hv,he,he'⟩

theorem weighted_necessary (H : TheoremB) (hk : Window K) (hl : Window L)
    (he : root d (psi volume (K+L)) =
      rhs d (psi volume K) (psi volume L) (psi volume (K ∩ L))) : Model false K L := by
  rcases dichotomy Module.finrank_pos.ne' hk hl he with rfl|⟨s,h⟩
  · exact .inl ⟨1,zero_lt_one,(one_smul _ _).symm⟩
  exact h.model H

end Equality

end Paper
end
