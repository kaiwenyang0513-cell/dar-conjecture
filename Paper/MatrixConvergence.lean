module

public import Paper.UniformGradients
public import Paper.DifferentialCoordinates
public import Paper.SectionHypotheses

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

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T : Set Y}
    {f : Y → ℝ}

/-! ## Local weak convergence of every matrix measure in the slope chart -/

def tested (D : Set X) (p : ℕ) (f : Y → ℝ) : Matrix (Idx I p) (Idx I p) ℝ :=
  Matrix.of fun i j => ∫ x in H.base D, f (H.grad D x) * H.density b D p x i j

theorem tested_on (ht : T ⊆ H.base D) (hf : Function.support f ⊆ O)
    (hi : H.pull D O ⊆ T) (i j : Idx I p) :
    H.tested b D p f i j = ∫ x in T, f (H.grad D x) * H.density b D p x i j := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_interior.measurableSet ht
  intro x hx
  have hz : f (H.grad D x) = 0 := by_contra fun h => hx.2 (hi ⟨hx.1,hf h⟩)
  rw [hz,zero_mul]

theorem tested_limit (ha : Tendsto A atTop (𝓝 U₀)) (hd : Rounded (U₀ : Set X))
    (hA : ∀ k, Rounded (A k : Set X)) (hp : Padded (U₀ : Set X) a)
    (hq : ∀ k, Padded (A k : Set X) a) (hf : Continuous f) (hc : HasCompactSupport f)
    (p : ℕ) :
    Tendsto (fun k => H.tested b (A k) p f) atTop (𝓝 (H.tested b U₀ p f)) := by
  obtain ⟨S,T,hs,ht,hT,hi,hO,he⟩ := H.common_compact ha hd hA hc.isCompact
  obtain ⟨C,hl,hL⟩ := H.uniform_lip ha hd hA hp hq hs hi
  have hg := H.grad_limit ha hd hA hs hi
  have hu := (hc.uniformContinuous_of_continuous hf).comp_tendstoUniformlyOn hg
  have hsub := hT.trans interior_subset
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [H.tested_on b (hsub.trans hi) (subset_tsupport f) hO]
  have hh := Coef.weak_lift b i j hs hT ht.measurableSet hL hl hg
    (hf.comp_continuousOn hl.continuousOn)
    (hL.mono fun _ hk => hf.comp_continuousOn hk.continuousOn) (hu.mono hsub)
  apply hh.congr'
  filter_upwards [he] with k hk
  exact (H.tested_on b (hsub.trans hk.1) (subset_tsupport f) hk.2 i j).symm

end Upper

end Sections
end Paper
end
