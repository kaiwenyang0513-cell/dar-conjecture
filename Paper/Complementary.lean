module

public import Paper.NormalBasis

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

/-! ## Dimensions of the two normal spans and the complementary factor spaces -/

open Module Submodule
variable {k : ℝ}

def V₀ (A : Pencil X) := span ℝ A.Γ₀
def V₁ (A : Pencil X) := span ℝ A.Γ₁
def E₀ (A : Pencil X) := A.V₁ᗮ
def E₁ (A : Pencil X) := A.V₀ᗮ

theorem dimensions (h : ∀ t : ℝ, 0 < t → A.Good t ∧ A.mass t = A.mass 1*t^k) :
    (finrank ℝ A.V₁ : ℝ) = k ∧ finrank ℝ A.V₀ + finrank ℝ A.V₁ = d := by
  obtain ⟨B,_,u,hu,he⟩ := extend_normals (subset_union_left : A.Γ₀ ⊆ _) A.normals_span
  obtain ⟨C,_,v,hv,hf⟩ := extend_normals (subset_union_right : A.Γ₁ ⊆ _) A.normals_span
  have hi := normal_count h u hu
  have hj := normal_count h v hv
  have hc := Nat.cast_injective (R:=ℝ) (hi.symm.trans hj)
  rw [hf] at hj
  refine ⟨hj.symm,?_⟩
  rw [V₀,V₁,← he,← hf,← hc]
  exact count_total u hu

section
omit [MeasurableSpace X] [BorelSpace X]

theorem orthogonal_complements {U V : Submodule ℝ X} (hs : U ⊔ V = ⊤)
    (hd : finrank ℝ U + finrank ℝ V = d) : IsCompl Vᗮ Uᗮ := by
  have hi : Disjoint Vᗮ Uᗮ := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨u,hu,v,hv,he⟩ := mem_sup.mp (show x ∈ U ⊔ V by rw [hs];exact mem_top)
    apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
    conv_lhs => lhs; rw [← he]
    rw [inner_add_left,(mem_orthogonal U _).mp hy _ hu,(mem_orthogonal V _).mp hx _ hv,add_zero]
  refine ⟨hi,codisjoint_iff.mpr (eq_top_of_finrank_eq ?_)⟩
  have h₀ := finrank_add_finrank_orthogonal U
  have h₁ := finrank_add_finrank_orthogonal V
  have h₂ := finrank_sup_add_finrank_inf_eq Vᗮ Uᗮ
  have h₃ := finrank_eq_zero.mpr hi.eq_bot
  omega

omit [FiniteDimensional ℝ X] in
theorem vanish₀ (hx : x ∈ A.E₀) (hu : u ∈ A.Γ₁) : ⟪u,x⟫ = 0 :=
  (mem_orthogonal A.V₁ x).mp hx u (subset_span hu)

omit [FiniteDimensional ℝ X] in
theorem vanish₁ (hx : x ∈ A.E₁) (hu : u ∈ A.Γ₀) : ⟪u,x⟫ = 0 :=
  (mem_orthogonal A.V₀ x).mp hx u (subset_span hu)

end

theorem complementary (h : ∀ t : ℝ, 0 < t → A.Good t ∧ A.mass t = A.mass 1*t^k) :
    IsCompl A.E₀ A.E₁ := by
  refine orthogonal_complements ?_ (dimensions h).2
  rw [V₀,V₁,← span_union,A.normals_span]

end Pencil

end Equality

end Paper
end
