module

public import Paper.SlopeBounds
public import Mathlib.Analysis.Calculus.Rademacher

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

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ## A quantitative local Lipschitz estimate and almost everywhere differentiability -/

def patch (D : Set X) (M : ℝ) := {b ∈ H.base D | ‖H.grad D b‖ < M}

variable {M : ℝ}

theorem open_patch (hd : Rounded D) (M : ℝ) : IsOpen (H.patch D M) := by
  rw [isOpen_iff_mem_nhds]
  rintro b ⟨hb,hm⟩
  have ho : H.base D ∈ 𝓝 b := isOpen_interior.mem_nhds hb
  exact inter_mem ho (((H.grad_continuous hd).continuousAt ho).norm.tendsto.eventually
    (gt_mem_nhds hm))

open scoped NNReal

def lip (M a : ℝ) : ℝ≥0 := (Real.toNNReal ((M+1)*(M+2)*((M+1)/a)))

theorem lipschitz (hd : Solid D) (ha : Padded D a) (hM : 0 ≤ M) :
    LipschitzOnWith (lip M a) (H.grad D) (H.patch D M) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro b ⟨hb,hb'⟩ c ⟨hc,hc'⟩
  obtain ⟨⟨hu,hx⟩,hn⟩ := H.normal_spec hd hb
  obtain ⟨⟨hv,hy⟩,hm⟩ := H.normal_spec hd hc
  have h := (ha.lipschitz hd hu hv hx hy).trans
    (div_le_div_of_nonneg_right (H.graph_bound hd hb hc hb'.le hc'.le) ha.1.le)
  have hp := ha.1
  rw [dist_eq_norm,dist_eq_norm,lip,Real.coe_toNNReal _ (by positivity)]
  refine (H.slope_estimate hn hm hu hb'.le hc'.le).trans ?_
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (M+1)*(M+2))).trans_eq (by ring)

theorem local_lipschitz (hd : Rounded D) (hb : b₀ ∈ H.base D) :
    ∃ K : ℝ≥0, ∃ S ∈ 𝓝 b₀, LipschitzOnWith K (H.grad D) S := by
  obtain ⟨a,ha⟩ := hd.padded
  let M := ‖H.grad D b₀‖ + 1
  have hM : 0 ≤ M := by unfold M; positivity
  exact ⟨_,_,(H.open_patch hd M).mem_nhds (show b₀ ∈ H.patch D M from
    ⟨hb,lt_add_one _⟩),H.lipschitz hd.toSolid ha hM⟩

end Upper
namespace Upper

variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X]

theorem ae_twice (hd : Rounded D) :
    ∀ᵐ b ∂(volume : Measure Y), b ∈ H.base D → DifferentiableAt ℝ (H.grad D) b := by
  obtain ⟨a,ha⟩ := hd.padded
  have he (n : ℕ) := (H.lipschitz hd.toSolid ha (Nat.cast_nonneg n)).ae_differentiableWithinAt_of_mem
    (μ:=volume)
  filter_upwards [ae_all_iff.mpr he] with b hb
  intro hm
  obtain ⟨n,hn⟩ := exists_nat_gt ‖H.grad D b‖
  exact (hb n ⟨hm,hn⟩).differentiableAt ((H.open_patch hd _).mem_nhds ⟨hm,hn⟩)

end Upper

end Sections
end Paper
end
