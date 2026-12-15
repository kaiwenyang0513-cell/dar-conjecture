module

public import Paper.CoefficientFields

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

open Homogeneous
variable {J R S Z : Type*} [Fintype J] [DecidableEq J] [Fintype R]
    [MeasurableSpace Z] {ν : Measure Z} {V W : Set Z}
    {A B : Z → Matrix R R ℝ} {F G : Set Z → Matrix R R ℝ} {q : ℕ}

/-! ## Positive parameter tests on a common set of full measure -/

def strictly (J : Type*) := {a : J → ℝ | ∀ j, 0 < a j}

omit [Fintype J] [DecidableEq J] [Fintype R] in
theorem positive_extension {A B : (J → ℝ) → Matrix R R ℝ}
    (ha : Continuous A) (hb : Continuous B) (he : EqOn A B (strictly J)) :
    EqOn A B (Ici 0) := by
  intro a h
  have ht : Tendsto (fun t : ℝ => a + t • (1:J → ℝ)) (𝓝[>] 0) (𝓝 a) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun t : ℝ => a + t • (1:J → ℝ)) by fun_prop).continuousWithinAt
        (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
  apply tendsto_nhds_unique ((ha.tendsto a).comp ht) ((hb.tendsto a).comp ht |>.congr' _)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  apply Eq.symm
  apply he
  intro j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact add_pos_of_nonneg_of_pos (h j) ht'

omit [Fintype R] in
theorem value_cont (C : Exponent J q → Matrix R R ℝ) : Continuous (value C) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [value_apply]
  exact (smooth (n:=1) (a:=id) (fun i => contDiff_apply ℝ (fun _ : J => ℝ) i) _).continuous

theorem simultaneous {D : (J → ℝ) → Set Z → Matrix R R ℝ}
    {P : Z → (J → ℝ) → Matrix R R ℝ} (hv : MeasurableSet V)
    (hp : ∀ T ⊆ V, MeasurableSet T → HasPositive q (strictly J) (fun a => D a T))
    (hf : ∀ a : Positive J, Field ν V (D a.val) (fun z => P z a.val))
    (hc : ∀ z, Continuous (P z)) :
    ∀ᵐ z ∂ν.restrict V, HasPositive q (Ici 0) (P z) := by
  obtain ⟨C⟩ := Coefficients.extract (U:=strictly J) (D:=D) (fun a => a.property) hp (fun a => ⟨_,hf a⟩)
  have he (a : Positive J) : (fun z => C.atLabel z a.val) =ᵐ[ν.restrict V]
      fun z => P z a.val :=
    ((C.all a.val).restrict (Subset.refl V)
      (fun T ht hm => (C.eq T ht hm _ a.property).symm)).unique (hf a) hv
  let : Nonempty (Positive J) := ⟨⟨1,fun _ => zero_lt_one⟩⟩
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq (Positive J)
  filter_upwards [C.psd hv,ae_all_iff.mpr fun n => he (s n)] with z hz hz'
  refine ⟨fun r => C.A r z,hz,positive_extension (value_cont _) (hc z) ?_⟩
  intro a ha
  exact hs.induction_on (p:=fun w => C.atLabel z w.val = P z w.val)
    ⟨a,ha⟩ (isClosed_eq ((value_cont _).comp continuous_subtype_val)
      ((hc z).comp continuous_subtype_val)) hz'

end Sections
end Paper
end
