module

public import Paper.Tangent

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

/-! ## Section 1. Existence from the lower quadratic tangent at zero

The coercivity proof does not start at a putative minimizer.
We minimize on a compact sublevel set only after proving coercivity. -/

namespace Laplace

theorem coercive [Nontrivial X] (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D) :
    Tendsto (Tilt.mass μ D) (cocompact X) atTop := by
  obtain ⟨κ,hκ,h⟩ := uniform_strong μ hd
  have hn := tendsto_norm_cocompact_atTop (E:=X)
  let G := grad μ D 0
  have ht := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn).const_mul_atTop
    (show 0 < κ / 4 by positivity)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [hn.eventually (eventually_ge_atTop (4*‖G‖/κ))] with x hx
  have ht' := tangent hd.compact (h _ hd.compact Subset.rfl) 0 x
  rw [zero_add] at ht'
  have he := (div_le_iff₀ hκ).mp hx
  have hi := (abs_le.mp (abs_real_inner_le_norm G x)).1
  have hh := (Tilt.nonneg μ D).trans (Tilt.le_tilt μ D 0)
  change 0 ≤ Tilt.mass μ D 0 at hh
  change κ/4 * ‖x‖^2 ≤ Tilt.mass μ D x
  change Tilt.mass μ D 0 + ⟪G,x⟫ + _ ≤ _ at ht'
  linarith only [hh,ht',hi,mul_le_mul_of_nonneg_right he (norm_nonneg x)]

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem global_min {f : X → ℝ} (hf : Continuous f)
    (h : Tendsto f (cocompact X) atTop) : ∃ a, ∀ x, f a ≤ f x := by
  obtain ⟨S,hS,hc⟩ := mem_cocompact.mp (h.eventually (eventually_ge_atTop (f 0)))
  obtain ⟨a,_,ha⟩ := (hS.insert (0:X)).exists_isMinOn (insert_nonempty 0 S) hf.continuousOn
  refine ⟨a,fun x => ?_⟩
  by_cases hx : x ∈ S
  · exact ha (mem_insert_of_mem _ hx)
  exact (ha (mem_insert _ _)).trans (hc hx)

end Laplace

theorem attained (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K) :
    ∃ a : X, Tilt.mass μ K a = psi μ K := by
  have h : ∃ a : X, ∀ x, Tilt.mass μ K a ≤ Tilt.mass μ K x := by
    rcases subsingleton_or_nontrivial X with hs | hn
    · exact ⟨0,fun x => (congrArg _ (Subsingleton.elim _ _)).le⟩
    exact Laplace.global_min (continuous_iff_continuousAt.mpr fun x =>
      (Laplace.gradient μ hk.compact x).continuousAt) (Laplace.coercive μ hk)
  obtain ⟨a,ha⟩ := h
  exact ⟨a,(le_ciInf ha).antisymm (le_tilt μ K a)⟩

theorem psi_pos (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K) : 0 < psi μ K := by
  obtain ⟨a,ha⟩ := attained μ hk
  rw [← ha,Tilt.mass]
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (mass_int μ hk.compact a)).mpr
  rw [show Function.support (fun x : X => Real.exp ⟪a,x⟫) = univ from
    Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne'), Measure.restrict_apply_univ]
  exact (isOpen_interior.measure_pos μ hk.full).trans_le (measure_mono interior_subset)

variable {a b : X}

theorem Best.unique (h : Best μ K a) (g : Best μ K b) : a = b := by
  rcases subsingleton_or_nontrivial X with hs | hn
  · exact Subsingleton.elim _ _
  exact (Laplace.strict_convex μ h.body).eq_of_isMinOn
    (fun {_} _ => h.best.trans_le (le_tilt μ K _))
    (fun {_} _ => g.best.trans_le (le_tilt μ K _)) (mem_univ _) (mem_univ _)

theorem psi_minimum (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Based K) :
    0 < Ψ μ K ∧ IsLeast (range (laplace μ K)) (Ψ μ K) := by
  obtain ⟨w,hw⟩ := attained μ hk.window
  exact ⟨psi_pos μ hk.window,⟨w,hw⟩,forall_mem_range.mpr (le_tilt μ K)⟩

theorem psi_strict (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K)
    (hl : Window L) (h : K ⊆ L) (hne : K ≠ L) :
    psi μ K < psi μ L := by
  obtain ⟨a,ha⟩ := attained μ hl
  have hpos : 0 < μ (L \ K) := by
    have hnot : ¬ interior L ⊆ K := by
      intro hs
      have he := closure_minimal hs hk.compact.isClosed
      rw [hl.convex.closure_interior_eq_closure_of_nonempty_interior hl.full,
        hl.compact.isClosed.closure_eq] at he
      exact hne (Subset.antisymm h he)
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hnot
    exact ((isOpen_interior.sdiff hk.compact.isClosed).measure_pos μ
      (show (interior L \ K).Nonempty from ⟨x,hx,hx'⟩)).trans_le
      (measure_mono (sdiff_subset_sdiff_left interior_subset))
  have hi : 0 < ∫ x in L \ K, Real.exp ⟪a,x⟫ ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
      ((mass_int μ hl.compact a).mono_set sdiff_subset)).mpr
    rw [show Function.support (fun x : X => Real.exp ⟪a,x⟫) = univ from
      Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne'), Measure.restrict_apply_univ]
    exact hpos
  rw [setIntegral_sdiff hk.compact.measurableSet (mass_int μ hl.compact a) h] at hi
  exact (le_tilt μ K a).trans_lt ((sub_pos.mp hi).trans_eq ha)

theorem psi_rigid (hk : Window K) (hl : Window L) (h : K ⊆ L)
    (he : psi μ K = psi μ L) : K = L :=
  by_contradiction fun hn => (psi_strict μ hk hl h hn).ne he

def tilt (μ : Measure X) (K : Set X) : X := by
  classical
  exact if h : ∃ a : X, Tilt.mass μ K a = psi μ K then h.choose else 0

theorem best_tilt (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K) :
    Best μ K (tilt μ K) := by
  refine ⟨hk,?_⟩
  rw [tilt,dite_eq_left (attained μ hk)]
  exact (attained μ hk).choose_spec

theorem unique_minimum (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Based K) :
    ∃! a : X, laplace μ K a = Ψ μ K :=
  ⟨tilt μ K,(best_tilt μ hk.window).best,
    fun _ h => Best.unique ⟨hk.window,h⟩ (best_tilt μ hk.window)⟩

omit [FiniteDimensional ℝ X] in
theorem best_of_zero (hk : Window K) (h : ∀ v, wtIntegral μ K a (fun x => ⟪v,x⟫) = 0) :
    Best μ K a := by
  refine ⟨hk,le_antisymm ?_ (le_tilt _ _ _)⟩
  apply le_ciInf
  intro b
  have hi := wt_int μ hk.compact a
    (show Continuous (fun x => ⟪b-a,x⟫) from continuous_const.inner continuous_id)
  have ha : Integrable (weight a) (μ.restrict K) := mass_int μ hk.compact _
  have hb : Integrable (weight b) (μ.restrict K) := mass_int μ hk.compact _
  have he := integral_mono (hi.add ha) hb (fun x => by
    change weight a x * ⟪b-a,x⟫ + weight a x ≤ weight b x
    rw [← mul_add_one]
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (weight_pos _ _).le).trans_eq
    unfold weight
    rw [← Real.exp_add,inner_sub_left,add_sub_cancel])
  simp only [Pi.add_apply] at he
  rw [integral_add hi ha] at he
  change wtIntegral μ K a (fun x => ⟪b-a,x⟫) + _ ≤ _ at he
  rw [h,zero_add] at he
  exact he

theorem mass_scale (μ : Measure X) [μ.IsAddHaarMeasure] (K : Set X)
    (a : X) {s : ℝ} (hs : 0 < s) :
    Tilt.mass μ (s • K) a = s^d * Tilt.mass μ K (s • a) := by
  unfold Tilt.mass
  simp only [real_inner_smul_left,← real_inner_smul_right]
  rw [μ.setIntegral_comp_smul_of_pos (fun v => Real.exp ⟪a,v⟫) K hs,smul_eq_mul,
     mul_inv_cancel_left₀ (pow_pos hs d).ne']

theorem tilt_scale (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K)
    {s : ℝ} (hs : 0 < s) : tilt μ (s • K) = s⁻¹ • tilt μ K := by
  apply (best_tilt μ (hk.smul hs)).unique
  refine ⟨hk.smul hs,?_⟩
  rw [mass_scale μ K _ hs,smul_inv_smul₀ hs.ne',Tilt.scale μ K hs,(best_tilt μ hk).best]

end Paper
end
