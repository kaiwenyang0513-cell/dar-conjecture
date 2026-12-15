module

public import Paper.CancelMoments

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

namespace Correction
variable {I : Type*} [Fintype I] [Nonempty I] (b : OrthonormalBasis I ℝ X)
omit [Nontrivial X]

variable {νs : ℕ → Measure X} [∀ n, IsFiniteMeasure (νs n)]

/-! ## The added masses vanish and improve the directional bounds -/

omit [Nonempty I] [FiniteDimensional ℝ X] [IsFiniteMeasure σ] [BorelSpace X]
    [∀ n, IsFiniteMeasure (νs n)] in
theorem moment_limit (ht : Weak νs σ) (hb : Balanced σ) (i : I) :
    Tendsto (fun n => moment b (νs n) i) atTop (𝓝 0) := by
  have hh := ht _ (show Continuous (fun u => ⟪u,b i⟫) from continuous_id.inner continuous_const)
  rwa [hb] at hh

omit [Nonempty I] [FiniteDimensional ℝ X] [IsFiniteMeasure σ] [BorelSpace X]
    [∀ n, IsFiniteMeasure (νs n)] in
theorem excess_limit (ht : Weak νs σ) (hb : Balanced σ) :
    Tendsto (fun n => excess b (νs n) n) atTop (𝓝 0) := by
  have hh : Tendsto meshSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [excess,abs_zero,Finset.sum_const_zero,add_zero] using
    hh.add (tendsto_finsetSum Finset.univ fun i _ => (moment_limit b ht hb i).abs)

omit [IsFiniteMeasure σ] in
theorem weak (hs : ∀ n, OnSphere (νs n)) (ht : Weak νs σ) (hb : Balanced σ) :
    Weak (fun n => fix b (νs n) n) σ := by
  intro φ hc
  have he := excess_limit b ht hb
  have ha (i) : Tendsto (fun n => amount b (νs n) n i) atTop (𝓝 0) := by
    simpa only [amount,sub_zero] using he.sub (moment_limit b ht hb i)
  have h₁ := tendsto_finsetSum Finset.univ fun i _ => (ha i).mul_const (φ (b i))
  have h₂ := (he.mul_const ‖total b‖).mul_const (φ (last b))
  simp_rw [fix_int b (hs _) _ hc]
  simpa only [zero_mul,Finset.sum_const_zero,add_zero] using ((ht φ hc).add h₁).add h₂

theorem width (h : OnSphere σ) (hw : Width σ c) (n : ℕ) : Width (fix b σ n) c := by
  intro e he
  apply (hw e he).trans
  exact integral_mono_measure (le_fix b σ n)
    (Eventually.of_forall fun _ => le_max_left _ _) ((on b h n).int
      (show Continuous (Frame.cosine e) from continuous_const.max (continuous_id.inner continuous_const)))

omit [IsFiniteMeasure σ] [FiniteDimensional ℝ X] [Nonempty I] in
theorem finite {A : Set X} (ha : A.Finite) (hs : ∀ᵐ x ∂σ, x ∈ A) (n : ℕ) :
    ∃ S : Set X, S.Finite ∧ ∀ᵐ x ∂fix b σ n, x ∈ S := by
  let S := insert (last b) (A ∪ range b)
  have hf : S.Finite := (ha.union (finite_range b)).insert _
  have ha' {x : X} (hx : x ∈ S) (r : ℝ) : ∀ᵐ y ∂massAt r x, y ∈ S :=
    Measure.ae_smul_measure ((ae_dirac_iff (p:=fun y => y ∈ S) hf.measurableSet).mpr hx) _
  refine ⟨S,hf,?_⟩
  rw [fix,simplex,ae_add_measure_iff,ae_add_measure_iff,ae_finsetSum_measure_iff]
  exact ⟨hs.mono fun _ hx => mem_insert_of_mem _ (Or.inl hx),
    fun i _ => ha' (mem_insert_of_mem _ (Or.inr (mem_range_self i))) _,ha' (mem_insert _ _) _⟩

end Correction

end Area

end Paper
end
