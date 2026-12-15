module

public import Paper.Body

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

/-! ## The minimizer, its tilted first moment, and uniqueness -/

structure Best (μ : Measure X) (K : Set X) (a : X) : Prop where
  body : Window K
  best : Tilt.mass μ K a = psi μ K

def weight (a x : X) : ℝ := Real.exp ⟪a,x⟫
def wtIntegral (μ : Measure X) (K : Set X) (a : X) (f : X → ℝ) :=
  ∫ x in K, weight a x * f x ∂μ

variable {a b v : X} {f : X → ℝ}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem weight_cont (a : X) : Continuous (weight a) :=
  (continuous_const.inner continuous_id).rexp

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem weight_pos (a x : X) : 0 < weight a x := Real.exp_pos _

omit [FiniteDimensional ℝ X] in
theorem wt_int (μ : Measure X) [μ.IsAddHaarMeasure] (hk : IsCompact K) (a : X)
    (hf : Continuous f) : Integrable (fun x => weight a x * f x) (μ.restrict K) :=
  ((weight_cont a).mul hf).continuousOn.integrableOn_compact hk

omit [FiniteDimensional ℝ X] in
theorem exp_deriv (μ : Measure X) [μ.IsAddHaarMeasure] (hk : IsCompact K)
    (a : X) (hf : Continuous f) :
    HasDerivAt (fun r : ℝ => ∫ x in K, Real.exp (⟪a,x⟫ + r*f x) ∂μ)
      (wtIntegral μ K a f) 0 := by
  let F := fun (r : ℝ) (x : X) => Real.exp (⟪a,x⟫ + r*f x)
  let G := fun (r : ℝ) (x : X) => F r x * f x
  let B := fun x : X => Real.exp (⟪a,x⟫ + |f x|) * |f x|
  have hF : ∀ r, Continuous (F r) := by intro; unfold F; fun_prop
  have hG : Continuous (G 0) := (hF 0).mul hf
  have hB : Continuous B := by unfold B; fun_prop
  have hd : HasDerivAt (fun r => ∫ x in K, F r x ∂μ) (∫ x in K, G 0 x ∂μ) 0 := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
      (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)
      (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
      ((hF 0).continuousOn.integrableOn_compact hk) hG.aestronglyMeasurable _
      (hB.continuousOn.integrableOn_compact hk) _).2
    · refine Eventually.of_forall (fun x r hr => ?_)
      unfold G F B
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      have hr' : |r| ≤ 1 := abs_le.mpr ⟨hr.1.le,hr.2.le⟩
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (abs_nonneg _)
      apply add_le_add le_rfl
      exact (le_abs_self _).trans (by
        rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) hr')
    · exact Eventually.of_forall (fun x r _ =>
        by simpa only [F,G,one_mul] using
          (((hasDerivAt_id' r).mul_const (f x)).const_add ⟪a,x⟫).exp)
  simpa only [F,G,zero_mul,add_zero,wtIntegral,weight] using hd

omit [FiniteDimensional ℝ X] in
theorem Best.zero (h : Best μ K a) (v : X) :
    wtIntegral μ K a (fun x => ⟪v,x⟫) = 0 := by
  have hd := exp_deriv μ h.body.compact a
    (show Continuous (fun x => ⟪v,x⟫) from continuous_const.inner continuous_id)
  have hm : IsLocalMin (fun r : ℝ => ∫ x in K, Real.exp (⟪a,x⟫ + r*⟪v,x⟫) ∂μ) 0 := by
    apply Eventually.of_forall
    intro r
    have he := le_tilt μ K (a + r • v)
    rw [← h.best] at he
    simpa only [Tilt.mass,zero_mul,add_zero,inner_add_left,real_inner_smul_left] using he
  exact hm.hasDerivAt_eq_zero hd

end Paper
end
