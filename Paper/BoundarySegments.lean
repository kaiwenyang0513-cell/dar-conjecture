module

public import Paper.ProductBoundary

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

open Oblique
variable {E F : Submodule ℝ X} {U W : Set X} {b : Bool} {r : ℝ}

/-! ## A nontrivial product has a boundary segment -/

theorem product_not_strict (hc : IsCompl E F) (hE : E ≠ ⊥) (hF : F ≠ ⊥)
    (hu : Factor b E U) (hw : Factor b F W) : ¬ StrictConvex ℝ (U+W) := by
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
  have : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr hF
  obtain ⟨y,hy⟩ := hu.window.compact.extremePoints_nonempty hu.window.ne
  obtain ⟨z,hz⟩ := hw.window.compact.extremePoints_nonempty hw.window.ne
  have hne : z ≠ 0 := fun he => (extreme_frontier hz).2 (he.symm ▸ hw.window.zero)
  let A := E.subtype ⁻¹' U
  let B := F.subtype ⁻¹' W
  let e := join hc
  have h₁ : e (y,0) ∈ e '' (A ×ˢ B) :=
    mem_image_of_mem _ (mem_prod.mpr ⟨hy.1,interior_subset hw.window.zero⟩)
  have h₂ : e (y,z) ∈ e '' (A ×ˢ B) := mem_image_of_mem _ (mem_prod.mpr ⟨hy.1,hz.1⟩)
  have h₃ : e (y,0) ≠ e (y,z) := fun he => hne (congrArg Prod.snd (e.injective he.symm))
  rw [← join_image hc hu.2.2.1 hw.2.2.1]
  intro hs
  have hm := hs h₁ h₂ h₃ (show (0:ℝ) < 2⁻¹ by norm_num)
    (show (0:ℝ) < 2⁻¹ by norm_num) (by norm_num)
  rw [← map_smul,← map_smul,← map_add] at hm
  have he : (2:ℝ)⁻¹ • (y,(0:F)) + (2:ℝ)⁻¹ • (y,z) = (y,(2:ℝ)⁻¹ • z) := by
    ext <;> simp; module
  rw [he] at hm
  have hf : (y,(2:ℝ)⁻¹ • z) ∈ frontier (A ×ˢ B) := by
    rw [frontier_prod_eq]
    exact .inr ⟨extreme_frontier hy,subset_closure
      (hw.window.convex.smul_mem_of_zero_mem (interior_subset hw.window.zero) hz.1
        (show (2:ℝ)⁻¹ ∈ Icc 0 1 from ⟨by norm_num,by norm_num⟩))⟩
  exact (boundary_image hc hf).2 hm

theorem Model.strict_dilation (h : Model b K L)
    (hs : StrictConvex ℝ K ∨ StrictConvex ℝ L) : ∃ a : ℝ, 0 < a ∧ L = a • K := by
  rcases h with hd|⟨E,F,U,W,r,hc,hE,hF,hr,_,hu,hw,rfl,rfl⟩
  · exact hd
  exact (hs.elim (product_not_strict hc hE hF hu (hw.scale hr))
    (product_not_strict hc hE hF (hu.scale hr) hw)).elim

end Paper
end
