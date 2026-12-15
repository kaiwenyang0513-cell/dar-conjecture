module

public import Paper.InitialClass

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
open TopologicalSpace RegularGauge
namespace Windows
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

variable {A B₀ : ℕ → Set X} {w : ℕ → X} {k : ℕ → ℕ}

/-! ## Hausdorff convergence of convex bodies with a common interior origin -/

open Label.Approximation

structure Limit (A : ℕ → Set X) (D : Set X) : Prop where
  each : ∀ i, Window (A i)
  target : Window D
  near : Tendsto (fun i => packed (each i).toSolid) atTop (𝓝 (packed target.toSolid))

omit [FiniteDimensional ℝ X] in
theorem Limit.subseq (h : Limit A D) (hk : Tendsto k atTop atTop) : Limit (A ∘ k) D :=
  ⟨fun i => h.each (k i),h.target,h.near.comp hk⟩

omit [FiniteDimensional ℝ X] in
theorem constant (hd : Window D) : Limit (fun _ => D) D :=
  ⟨fun _ => hd,hd,tendsto_const_nhds⟩

omit [FiniteDimensional ℝ X] in
theorem Limit.bounded (h : Limit A D) : ∃ S, IsCompact S ∧ ∀ i, A i ⊆ S :=
  Selection.bounded h.near

omit [FiniteDimensional ℝ X] in
theorem Limit.height (h : Limit A D) (hw : ∀ i, ‖w i‖ = 1)
    (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun i => ht (A i) (w i)) atTop (𝓝 (ht D v)) := by
  have h₀ := h.target.continuous.continuousAt.tendsto.comp hv
  have hd := tendsto_iff_dist_tendsto_zero.mp h.near
  have he : Tendsto (fun i => ht (A i) (w i) - ht D (w i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun i => norm_nonneg _) (fun i => Area.support_dist (P:=packed (h.each i).toSolid)
        (Q:=packed h.target.toSolid) (h.each i).toSolid h.target.toSolid (hw i))
  simpa only [Function.comp_apply,zero_add,sub_add_cancel] using he.add h₀

theorem of_uniform (ha : ∀ i, Window (A i)) (hd : Window D)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ u : X, ‖u‖ = 1 →
      |ht (A i) u - ht D u| ≤ ε) : Limit A D := by
  refine ⟨ha,hd,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [h _ (half_pos he)] with i hi
  have hu (x : X) : |ht (A i) x - ht D x| ≤ (ε/2)*‖x‖ := by
    by_cases hx : x = 0
    · rw [hx,ht_zero hd.toSolid,ht_zero (ha i).toSolid,sub_zero,abs_zero,norm_zero,mul_zero]
    have hh := hi (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜:=ℝ) hx)
    have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
    rw [(ha i).hom hp.le,hd.hom hp.le,← mul_sub,abs_mul,abs_of_pos hp,
      inv_mul_le_iff₀ (norm_pos_iff.mpr hx),mul_comm] at hh
    exact hh
  have h₁ := represents_solid (ha i).toSolid
  have h₂ := represents_solid hd.toSolid
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  exact hausdorffDist_le_of_mem_dist (half_pos he).le
    (Zonoid.near h₁ h₂ (half_pos he).le (fun x => by linarith [(abs_le.mp (hu x)).2]))
    (Zonoid.near h₂ h₁ (half_pos he).le (fun x => by linarith [(abs_le.mp (hu x)).1]))

end Windows
end Sections
end Paper
end
