module

public import Paper.Complementary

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

open ConvexVol.Pencil
namespace Pencil
variable {A : Pencil X} {a b z q : ℝ} {x u : X}

/-! ## Separating the two sets of constraints -/

def U (A : Pencil X) := A.ref ∩ (A.E₀ : Set X)
def W (A : Pencil X) := A.ref ∩ (A.E₁ : Set X)

omit [MeasurableSpace X] [BorelSpace X] in
theorem in_factor (h : 1 ∈ interior A.domain) (ht : 0 < t)
    {y z : X} (hy : y ∈ A.E₀) (hz : z ∈ A.E₁) (he : y+z ∈ A.body t) :
    y ∈ A.U ∧ t⁻¹ • z ∈ A.W := by
  have hh := (body_iff h t _).mp he
  refine ⟨⟨A.determines _ ?_,hy⟩,⟨A.determines _ ?_,A.E₁.smul_mem _ hz⟩⟩
  · rintro u hu (hu'|hu')
    · have hm := hh u (.inl ⟨hu,hu'⟩)
      rw [inner_add_right,vanish₁ hz ⟨hu,hu'⟩,add_zero,line,hu',mul_zero,add_zero] at hm
      rwa [A.height,hu',add_zero]
    rw [vanish₀ hy ⟨hu,hu'⟩]
    exact ht_nonneg A.base _
  rintro u hu (hu'|hu')
  · rw [real_inner_smul_right,vanish₁ hz ⟨hu,hu'⟩,mul_zero]
    exact ht_nonneg A.base _
  have hm := hh u (.inr ⟨hu,hu'⟩)
  rw [inner_add_right,vanish₀ hy ⟨hu,hu'⟩,zero_add,line,hu',zero_add] at hm
  rwa [real_inner_smul_right,inv_mul_le_iff₀ ht,A.height,hu',zero_add]

omit [MeasurableSpace X] [BorelSpace X] in
theorem product_body (h : 1 ∈ interior A.domain) (hc : IsCompl A.E₀ A.E₁) (ht : 0 < t) :
    A.body t = A.U + t • A.W := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ A.E₀ ⊔ A.E₁ by rw [hc.sup_eq_top];exact Submodule.mem_top)
    have h₀ := in_factor h ht hy hz hx
    exact add_mem_add h₀.1 ((mem_smul_set_iff_inv_smul_mem₀ ht.ne' _ _).mpr h₀.2)
  rintro _ ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩
  apply (body_iff h t _).mpr
  rintro u (hu|hu)
  · rw [inner_add_right,real_inner_smul_right,vanish₁ hz.2 hu,mul_zero,add_zero]
    exact (A.base.le u hy.1).trans_eq (by rw [A.height,line,hu.2,mul_zero])
  rw [inner_add_right,vanish₀ hy.2 hu,zero_add,real_inner_smul_right]
  exact (mul_le_mul_of_nonneg_left (A.base.le u hz.1) ht.le).trans_eq
    (by rw [A.height,line,hu.2,zero_add,zero_add])

theorem section_factor (hd : Window D) (E : Submodule ℝ X) : Factor false E (D ∩ E) := by
  refine ⟨hd.compact.inter_right E.closed_of_finiteDimensional,hd.convex.inter E.convex,
    inter_subset_right,?_,by simp⟩
  have h : E.subtype ⁻¹' (D ∩ (E : Set X)) = E.subtype ⁻¹' D :=
    Set.ext fun x => ⟨fun hx => hx.1,fun hx => ⟨hx,x.property⟩⟩
  rw [h,mem_interior_iff_mem_nhds]
  exact (show Continuous E.subtype from continuous_subtype_val).continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp hd.zero)

end Pencil

end Equality

end Paper
end
