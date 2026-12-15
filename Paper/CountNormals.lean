module

public import Paper.ExtendPencil
public import Paper.Orthant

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

/-! ## Counting the normals of the second type in any basis -/

open Module
open scoped Classical
variable {k : ℝ} {ι : Type*} [Fintype ι]

theorem power_compare {a C l : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → a*t^k ≤ C*t^l) : k = l := by
  have he (t : ℝ) (ht : 0 < t) : t^(k-l) ≤ C/a := by
    rw [rpow_sub ht,(div_le_div_iff₀ (rpow_pos_of_pos ht _) ha),mul_comm]
    exact h t ht
  rcases lt_trichotomy k l with h₁|h₁|h₁
  · obtain ⟨t,ht,ht'⟩ := ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h₁)).eventually
      (eventually_gt_atTop (C/a)) |>.and self_mem_nhdsWithin).exists
    exact (not_lt_of_ge (he t ht') ht).elim
  · exact h₁
  obtain ⟨t,ht,ht'⟩ := ((tendsto_rpow_atTop (sub_pos.mpr h₁)).eventually
    (eventually_gt_atTop (C/a)) |>.and (eventually_gt_atTop 0)).exists
  exact (not_lt_of_ge (he t ht') ht).elim

def chosen (u : Basis ι ℝ X) (S : Set X) := Finset.univ.filter (fun i => u i ∈ S)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem height_product (u : Basis ι ℝ X) (hu : ∀ i, u i ∈ A.Γ₀ ∪ A.Γ₁) (t : ℝ) :
    (∏ i, A.line t (u i)) = (∏ i, ht A.ref (u i)) * t^(chosen u A.Γ₁).card := by
  have he (i : ι) :
      A.line t (u i) = ht A.ref (u i)*(if u i ∈ A.Γ₁ then t else 1) := by
    rw [A.height,line]
    by_cases h : u i ∈ A.Γ₁
    · rw [ite_eq_left h,h.2,zero_add,zero_add,mul_comm]
    have hh : u i ∈ A.Γ₀ := (hu i).resolve_right h
    rw [ite_eq_right h,hh.2,mul_zero,add_zero,mul_one]
  simp only [he,Finset.prod_mul_distrib]
  rw [← Finset.prod_filter,Finset.prod_const,chosen]

theorem normal_count (h : ∀ t : ℝ, 0 < t → A.Good t ∧ A.mass t = A.mass 1*t^k)
    (u : Basis ι ℝ X) (hu : ∀ i, u i ∈ A.Γ₀ ∪ A.Γ₁) :
    k = ((chosen u A.Γ₁).card:ℝ) := by
  obtain ⟨C,_,hC⟩ := Coordinates.basis_test volume u
  apply power_compare (C:=C*(∏ i, ht A.ref (u i))) A.at_one.pos
  intro t ht'
  obtain ⟨hg,he⟩ := h t ht'
  rw [← he,rpow_natCast,mul_assoc,← height_product u hu]
  exact hC _ hg.window _ (fun i => A.line_pos ht' (u.ne_zero i)) (fun i => hg.rep.upper (u i))

end Pencil

end Equality

end Paper
end
