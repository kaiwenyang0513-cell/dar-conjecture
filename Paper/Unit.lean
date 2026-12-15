module

public import Paper.Radial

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

open ConvexVol.Radial Metric
variable {C : Set X} {t : ℝ}

def ballRef (X : Type*) [NormedAddCommGroup X] := closedBall (0:X) 1

omit [MeasurableSpace X] [BorelSpace X] in
theorem ball_window : Window (ballRef X) := by
  have hz : (0:X) ∈ interior (ballRef X) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)
  exact ⟨⟨isCompact_closedBall _ _,convex_closedBall _ _,0,hz⟩,hz⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem ball_height (u : X) : ht (ballRef X) u = ‖u‖ := by
  have h : Window (ballRef X) := ball_window
  obtain ⟨x,hx,he⟩ := h.attains u
  have hx' : ‖x‖ ≤ 1 := by simpa [ballRef] using hx
  apply le_antisymm (he.ge.trans ((real_inner_le_norm u x).trans
    (mul_le_of_le_one_right (norm_nonneg u) hx')))
  by_cases hu : u = 0
  · simp [hu,ht_nonneg h]
  have hn := norm_pos_iff.mpr hu
  have hm : ‖u‖⁻¹ • u ∈ ballRef X := by
    rw [ballRef,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hl := h.le u hm
  rwa [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,inv_mul_cancel_left₀ hn.ne'] at hl

variable [Nontrivial X]

noncomputable def unitNormals (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D) :
    Normals μ D (ballRef X) := Classical.choice (exists_normals μ hd ball_window)

end Paper
end
