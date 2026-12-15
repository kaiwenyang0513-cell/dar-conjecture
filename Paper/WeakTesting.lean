module

public import Paper.TestContraction

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Field
open Jet
variable {F : Field X I} {a b : X → Total I} {α β : Total I}

open MeasureTheory
variable [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {S U : Set X} {d : X → ℝ}

open Quadratic

/-! ## Weak equations and their compact tests -/

omit [Nonempty I] [FiniteDimensional ℝ X] in
theorem closed_iff (ha : ∀ K : Set X, IsCompact K → K ⊆ U → MemLp a 2 (μ.restrict K)) :
    F.Closed μ U a ↔ ∀ c : X → ℝ, ContDiff ℝ ∞ c → HasCompactSupport c → tsupport c ⊆ U →
      ∀ α, (∫ x in tsupport c, probe F.e iot c α x ⬝ᵥ a x ∂μ) = 0 := by
  rw [Closed,weak_test _ _ (fun K hk hi i => eps_mem (ha K hk hi) i)]
  have he (b : Total I) (i : I) (x : X) : b ⬝ᵥ eps i (a x) = iot i b ⬝ᵥ a x := by
    rw [dotProduct_comm,eps_dot,dotProduct_comm]
  simp only [he,probe,sum_dotProduct,smul_dotProduct,smul_eq_mul]

omit [FiniteDimensional ℝ X] in
theorem coclosed_iff (h : ∀ x ∈ U, F.Valid x)
    (ha : ∀ K : Set X, IsCompact K → K ⊆ U → MemLp a 2 (μ.restrict K)) :
    F.CoClosed μ U a ↔ ∀ c : X → ℝ, ContDiff ℝ ∞ c → HasCompactSupport c → tsupport c ⊆ U →
      ∀ α, (∫ x in tsupport c, probe F.e eps c α x ⬝ᵥ F.dual x (a x) ∂μ) = 0 := by
  have hg (K : Set X) (hk : IsCompact K) (hi : K ⊆ U) (i : I) :
      MemLp (fun x => F.coefficient i x (a x)) 2 (μ.restrict K) := by
    have hc : ContinuousOn (F.coefficient i) K :=
      fun x hx => ((h x (hi hx)).coefficient_smooth i).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
    exact multiply (ha K hk hi) (hc.aestronglyMeasurable hk.measurableSet)
      ((ae_restrict_mem hk.measurableSet).mono hC)
  rw [CoClosed,weak_test _ _ hg]
  simp only [coefficient,mul_apply_eq_comp,probe,sum_dotProduct,smul_dotProduct,smul_eq_mul,eps_dot]

omit [Nonempty I] [FiniteDimensional ℝ X] in
theorem closed_limit (ha : ∀ K : Set X, IsCompact K → K ⊆ U → MemLp a 2 (μ.restrict K))
    {z : ℕ → X → Total I}
    (hz : ∀ K : Set X, IsCompact K → K ⊆ U →
      Small (μ.restrict K) (fun n => a - z n))
    (hf : ∀ n K, IsCompact K → K ⊆ U → MemLp (z n) 2 (μ.restrict K))
    (hc : ∀ n, F.Closed μ U (z n)) : F.Closed μ U a := by
  apply (closed_iff ha).mpr
  intro φ hφ hk hi α
  let L := probe F.e iot φ α
  have hb : MemLp L 2 (μ.restrict (tsupport φ)) :=
    square_on_compact hk (probe_smooth _ _ hφ _).continuous.continuousOn
  have he : Small (μ.restrict (tsupport φ)) (fun _ : ℕ => L-L) := by
    simp [Quadratic.Small,Quadratic.size,MemLp.zero]
  have ht := dot_limit (z:=fun _ => L) hb (ha _ hk hi) he (hz _ hk hi)
  have h₁ (n : ℕ) := (closed_iff (hf n)).mp (hc n) φ hφ hk hi α
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h₁ n).symm))

omit [Nonempty I] in
theorem smooth_closed (F : Field X I) (ha : ∀ x ∈ U, ContDiffAt ℝ ∞ a x)
    (hd : ∀ x ∈ U, F.ext a x = 0) : F.Closed μ U a := by
  have hm (K : Set X) (hk : IsCompact K) (hi : K ⊆ U) : MemLp a 2 (μ.restrict K) :=
    square_on_compact hk (fun x hx => (ha x (hi hx)).continuousAt.continuousWithinAt)
  rw [Closed,weak_test _ _ (fun K hk hi i => eps_mem (hm K hk hi) i)]
  intro φ hφ hk hi α
  let L : Total I →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun z => α ⬝ᵥ z
    map_add' := dotProduct_add α
    map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  let q := fun x i => φ x * L (eps i (a x))
  have hs (i) : tsupport (fun x => q x i) ⊆ tsupport φ := tsupport_mul_subset_left
  have hq (i) : ContDiff ℝ ∞ (fun x => q x i) :=
    localize _ (fun x hx => hφ.contDiffAt.mul
      ((((rate (ha x (hi hx)) (F.e i)).linear (eps i)).linear L).smooth)) (hs i)
  refine (integral_congr_ae ?_).trans (F.divergence_zero (μ:=μ) hk hq hs).2
  filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
  have hh (i : I) : part (F.e i) (fun y => q y i) x =
      part (F.e i) φ x * (α ⬝ᵥ eps i (a x)) + φ x * L (eps i (part (F.e i) a x)) :=
    ((rate hφ.contDiffAt _).mul (((rate (ha x (hi hx)) _).linear _).linear L)).eq
  rw [divergence]
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum,← map_sum]
  rw [show ∑ i, eps i (part (F.e i) a x) = 0 from hd x (hi hx),map_zero,mul_zero,add_zero]

end Field

end Bochner
end Paper
end
