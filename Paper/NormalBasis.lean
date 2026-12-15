module

public import Paper.CountNormals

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

/-! ## Extend a basis from either set of normals -/

open Module Submodule
open scoped Classical
omit [MeasurableSpace X] [BorelSpace X]

theorem normals_span (A : Pencil X) : span ℝ (A.Γ₀ ∪ A.Γ₁) = ⊤ := by
  rw [← orthogonal_eq_bot_iff,Submodule.eq_bot_iff]
  intro v hv
  by_contra hn
  let r := (ht A.ref v + 1) / ‖v‖^2
  have hh : r • v ∈ A.ref := by
    apply A.determines
    intro u hu h
    have hu' : u ∈ A.Γ₀ ∪ A.Γ₁ :=
      h.elim (fun h' => .inl ⟨hu,h'⟩) (fun h' => .inr ⟨hu,h'⟩)
    have he := (mem_orthogonal _ _).mp hv u (subset_span hu')
    rw [real_inner_smul_right,he,mul_zero]
    exact ht_nonneg A.base u
  have hh' := A.base.le v hh
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,show r*‖v‖^2 = ht A.ref v + 1 from
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))] at hh'
  linarith

theorem extend_normals {S T : Set X} (hs : S ⊆ T) (ht : span ℝ T = ⊤) :
    ∃ B : Set X, ∃ (_ : Fintype B) (u : Basis B ℝ X), (∀ i, u i ∈ T) ∧
      (chosen u S).card = finrank ℝ (span ℝ S) := by
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℝ S
  have h : LinearIndepOn ℝ id b := hi
  let B := h.extend (hb.trans hs)
  have hB : B ⊆ T := h.extend_subset _
  have hbB : b ⊆ B := h.subset_extend _
  have hI : LinearIndependent ℝ (fun x : B => (x:X)) := h.linearIndepOn_extend _
  have htop : ⊤ ≤ span ℝ (range (fun x : B => (x:X))) := by
    rw [Subtype.range_coe]
    exact (show span ℝ B = ⊤ from (h.span_extend_eq_span _).trans ht).ge
  let : Finite B := hI.finite
  let : Fintype B := Fintype.ofFinite _
  let u := Basis.mk hI htop
  have hu (i : B) : u i = (i:X) := Basis.mk_apply _ _ _
  refine ⟨B,inferInstance,u,fun i => by rw [hu]; exact hB i.property,?_⟩
  let v : ↥(chosen u S) → X := fun i => u i.val
  have hi' : LinearIndependent ℝ v := u.linearIndependent.comp _ Subtype.val_injective
  have hv : span ℝ (range v) = span ℝ S := by
    apply le_antisymm
    · apply span_mono
      rintro _ ⟨i,rfl⟩
      exact (Finset.mem_filter.mp i.property).2
    rw [← he]
    apply span_mono
    intro x hx
    let i : B := ⟨x,hbB hx⟩
    have hu' : u i = x := hu i
    have hi'' : i ∈ chosen u S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu'.symm ▸ hb hx⟩
    exact ⟨⟨i,hi''⟩,hu'⟩
  rw [← hv,finrank_span_eq_card hi',Fintype.card_coe]

omit [FiniteDimensional ℝ X] in
theorem count_total {ι : Type*} [Fintype ι] (u : Basis ι ℝ X)
    (hu : ∀ i, u i ∈ A.Γ₀ ∪ A.Γ₁) :
    (chosen u A.Γ₀).card + (chosen u A.Γ₁).card = d := by
  have he : chosen u A.Γ₁ = Finset.univ.filter (fun i => u i ∉ A.Γ₀) := by
    ext i
    simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h h₀ => Set.disjoint_left.mp A.disjoint h₀ h,fun h => (hu i).resolve_left h⟩
  rw [he,chosen,Finset.card_filter_add_card_filter_not,Finset.card_univ,finrank_eq_card_basis u]

end Pencil

end Equality

end Paper
end
