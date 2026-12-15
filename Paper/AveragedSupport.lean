module

public import Paper.RotationLimit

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

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

namespace Rotations
open scoped ContDiff

variable {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ X)
    {g h : GroupOf X} {f : GroupOf X → ℝ}

/-! ## Rotational averages are support functions -/

def sample (D : Set X) (x : X) (g : GroupOf X) := ht D (act g⁻¹ x)

theorem sample_cont (hd : Solid D) (x : X) : Continuous (sample D x) :=
  hd.continuous.comp ((act_cont.comp continuous_inv).clm_apply continuous_const)

theorem avg_hom (hd : Solid D) (n : ℕ) : Hom (avg b n (ht D)) := by
  intro a ha x
  unfold avg
  simp_rw [map_smul,hd.hom ha,mul_left_comm (weight b _ ^ n) a]
  rw [integral_const_mul,mul_left_comm]

theorem avg_subadd (hd : Solid D) (n : ℕ) : Pencil.subadd (avg b n (ht D)) := by
  intro x y
  change mean b n (sample D (x+y)) ≤ mean b n (sample D x) + mean b n (sample D y)
  rw [← mean_add b n (sample_cont hd x) (sample_cont hd y)]
  refine mean_mono b n (sample_cont hd _) ((sample_cont hd _).add (sample_cont hd _)) ?_
  intro g
  change ht D (act g⁻¹ (x+y)) ≤ ht D (act g⁻¹ x) + ht D (act g⁻¹ y)
  rw [map_add]
  exact hd.subadd _ _

omit [FiniteDimensional ℝ X] in
theorem support_lip (hd : Solid D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v, |ht D u-ht D v| ≤ ‖u-v‖*M := by
  obtain ⟨M,hM⟩ := hd.compact.exists_bound_of_continuousOn (continuous_id (X:=X)).continuousOn
  obtain ⟨x,hx⟩ := hd.ne
  have aux (u v : X) : ht D u-ht D v ≤ ‖u-v‖*M := by
    obtain ⟨y,hy,he⟩ := hd.attains u
    have h := (real_inner_le_norm (u-v) y).trans
      (mul_le_mul_of_nonneg_left (hM _ hy) (norm_nonneg _))
    rw [inner_sub_left,he] at h
    exact (sub_le_sub_left (hd.le _ hy) _).trans h
  refine ⟨M,(norm_nonneg _).trans (hM x hx),fun u v => abs_le.mpr ⟨?_,aux u v⟩⟩
  rw [neg_le,neg_sub,norm_sub_rev u]
  exact aux v u

theorem avg_cont (hd : Solid D) (n : ℕ) : Continuous (avg b n (ht D)) := by
  obtain ⟨M,hm,hM⟩ := support_lip hd
  apply (LipschitzWith.of_dist_le_mul (K:=⟨M,hm⟩) _).continuous
  intro x y
  rw [Real.dist_eq,dist_eq_norm,mul_comm]
  change |mean b n (sample D x) - mean b n (sample D y)| ≤ ‖x-y‖ * M
  rw [← mean_const b n (‖x-y‖ * M)]
  apply mean_abs b n (sample_cont hd x) (sample_cont hd y) continuous_const
  intro g
  exact (hM _ _).trans_eq (by rw [← map_sub,act_norm])

theorem avg_rep (hd : Solid D) (n : ℕ) :
    Represents (window (avg b n (ht D))) (avg b n (ht D)) :=
  represent (avg_cont b hd n) (avg_hom b hd n) (avg_subadd b hd n)

end Rotations

end Sections
end Paper
end
