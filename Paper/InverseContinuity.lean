module

public import Paper.AreaScaling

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

open TopologicalSpace
variable {A B : ℕ → NonemptyCompacts X} {P Q : NonemptyCompacts X}
    {νs τs : ℕ → Measure X} [∀ n, IsFiniteMeasure (νs n)]

/-! ## Inverse continuity up to translation for the chosen Minkowski solutions -/

namespace Realizes
variable {m : ℕ} (h : Realizes D νs A)
include h

omit [∀ n, IsFiniteMeasure (νs n)] in
theorem factor_pos (n : ℕ) : 0 < factor D νs A n :=
  div_pos (mul_pos (Nat.cast_pos.mpr Module.finrank_pos) ((h.bodies n).pos volume)) (h.positive n)

theorem exact_sequence (hm : 0 < m) (hr : m+1 = d) (ha : Tendsto A atTop (𝓝 P)) :
    (∃ x : X, D = x +ᵥ (P : Set X)) ∧
    ∃ B : ℕ → NonemptyCompacts X, Tendsto B atTop (𝓝 P) ∧
      (∀ n, Window (B n : Set X)) ∧ ∀ n, marginal (B n : Set X) = νs n := by
  obtain ⟨hx,ht⟩ := h.inverse ha
  let r (n) := root m (factor D νs A n)⁻¹
  have hpos (n) : 0 < r n := root_pos _ (inv_pos.mpr (h.factor_pos n))
  have hh : Tendsto r atTop (𝓝 1) := by
    have hc := (ht.inv₀ one_ne_zero).rpow_const (p:=(m:ℝ)⁻¹) (Or.inr (by positivity))
    rw [inv_one,Real.one_rpow] at hc
    exact hc
  refine ⟨hx,_,scale_limit ha hh,fun n => ?_,fun n => ?_⟩
  · rw [scale_coe]
    exact (h.bodies n).smul (hpos n)
  rw [scale_coe,marginal_scale (h.bodies n) (hpos n) hr,h.measure n,smul_smul,
    ← ENNReal.ofReal_mul (pow_nonneg (hpos n).le _)]
  have he : r n ^ m = (factor D νs A n)⁻¹ := root_pow hm.ne' (inv_pos.mpr (h.factor_pos n)).le
  rw [he,inv_mul_cancel₀ (h.factor_pos n).ne',ENNReal.ofReal_one,one_smul]

end Realizes

variable [∀ n, IsFiniteMeasure (τs n)] {m : ℕ}

theorem joint_inverse (hm : 0 < m) (hr : m+1 = d)
    (h : Realizes K νs A) (g : Realizes L τs B)
    (ha : Tendsto A atTop (𝓝 P)) (hb : Tendsto B atTop (𝓝 Q)) :
    ∃ U V : ℕ → Set X, (∀ n, Window (U n)) ∧ (∀ n, Window (V n)) ∧
      (∀ n, marginal (U n) = νs n) ∧ (∀ n, marginal (V n) = τs n) ∧
      Weak (fun n => marginal (U n + V n)) (marginal (K+L)) := by
  obtain ⟨⟨x,hx⟩,U,hu,hU,he⟩ := h.exact_sequence hm hr ha
  obtain ⟨⟨y,hy⟩,V,hv,hV,hf⟩ := g.exact_sequence hm hr hb
  have he' : K+L = (x+y) +ᵥ (Selection.sum P Q : Set X) := by
    rw [hx,hy,translate_sum,Selection.sum_coe]
  have hw (n) : Window (Selection.sum (U n) (V n) : Set X) := by
    rw [Selection.sum_coe]
    exact (hU n).add (hV n)
  have hh := weak_translate (Selection.sum_limit hu hv) hw (h.body.add g.body) he'
  simp_rw [Selection.sum_coe] at hh
  exact ⟨fun n => U n,fun n => V n,hU,hV,he,hf,hh⟩

end Area

end Paper
end
