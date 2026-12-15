module

public import Paper.SphereMesh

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

namespace Mesh
variable (T : Mesh X)

/-! ## Weak convergence and a uniform lower bound on directional widths -/

omit [Nontrivial X] [IsFiniteMeasure σ] [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem image_sphere (σ : Measure X) (n : ℕ) : OnSphere (σ.map (T.send n)) := by
  rw [OnSphere,ae_map_iff (p:=fun u => ‖u‖ = 1) (T.meas n).aemeasurable
    (isClosed_eq continuous_id.norm continuous_const).measurableSet]
  exact Eventually.of_forall (T.unit n)

omit [Nontrivial X] in
theorem move_weak (hs : OnSphere σ) : Weak (fun n => σ.map (T.send n)) σ := by
  intro φ hφ
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:X) 1).exists_bound_of_continuousOn hφ.continuousOn
  simp_rw [integral_map (T.meas _).aemeasurable hφ.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hφ.measurable.comp (T.meas n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => hM _ (mem_sphere_zero_iff_norm.mpr (T.unit n x)))
    (hs.mono fun x hx => (hφ.tendsto x).comp (T.limit hx))

omit [Nontrivial X] in
theorem move_width (hs : OnSphere σ) (hw : Width σ c) (n : ℕ) :
    Width (σ.map (T.send n)) (c - σ.real univ * meshSize n) := by
  intro e he
  have hc : Continuous (Frame.cosine e) := continuous_const.max (continuous_id.inner continuous_const)
  have hi : Integrable (fun u => Frame.cosine e (T.send n u)) σ :=
    (integrable_map_measure hc.aestronglyMeasurable (T.meas n).aemeasurable).mp
    ((T.image_sphere σ n).int hc)
  have hu : (∫ u, Frame.cosine e u ∂σ) ≤ ∫ u, Frame.cosine e (T.send n u) + meshSize n ∂σ := by
    apply integral_mono_ae (hs.int hc) (hi.add (integrable_const _))
    filter_upwards [hs] with u hu
    change Frame.cosine e u ≤ Frame.cosine e (T.send n u) + meshSize n
    have hh := (abs_max_sub_max_le_abs ⟪u,e⟫ ⟪T.send n u,e⟫ 0)
    rw [max_comm _ 0,max_comm _ 0,← inner_sub_left] at hh
    have hb := hh.trans (abs_real_inner_le_norm _ _)
    rw [he,mul_one,← dist_eq_norm] at hb
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hb.trans (T.close n u hu)))
  rw [integral_add hi (integrable_const _),integral_const,smul_eq_mul] at hu
  rw [brightness,integral_map (T.meas n).aemeasurable hc.aestronglyMeasurable]
  exact sub_le_iff_le_add.mpr ((hw e he).trans hu)

omit [Nontrivial X] in
theorem eventual_width (hs : OnSphere σ) (hc : 0 < c) (hw : Width σ c) :
    ∀ᶠ n in atTop, Width (σ.map (T.send n)) (c/2) := by
  have ht : Tendsto meshSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := ht.const_mul (σ.real univ)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos hc))] with n hn
  intro e he
  exact le_trans (by linarith only [hn]) (T.move_width hs hw n e he)

end Mesh

end Area

end Paper
end
