module

public import Paper.ExpandedUpper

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
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

variable {s t r σ : ℝ} {A : Set ℝ}

open Shift
namespace Family
variable {G : Family X I} {V : X → X} {E : X ≃ₜ X} {l : Basis I ℝ X}
    [FiniteDimensional ℝ X]
variable {δ : ℝ}
variable {P : Periods X p} {b₀ : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-! ## The weighted cost tends to the unweighted energy -/

omit [LinearOrder I] in
theorem dot_continuous : Continuous (fun z : Total I × Total I => z.1 ⬝ᵥ z.2) :=
  continuous_fst.dotProduct continuous_snd

theorem density_edge :
    Tendsto (fun s : ℝ => Paper.Barrier.density (s^2) s) (𝓝[>] 0) (𝓝 1) := by
  have hl : Tendsto (fun s : ℝ => Real.exp (-s)^2) (𝓝[>] 0) (𝓝 1) := by
    have hh : ContinuousAt (fun s : ℝ => Real.exp (-s)^2) 0 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) hh.tendsto
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : 0 < s := hs
  rw [Paper.Barrier.density,formula (sq_pos_of_pos h) h,neg_div,sq s,mul_div_cancel_right₀ _ h.ne']

theorem density_inner {w : ℝ → ℝ} (hh : ContinuousAt w 0) (hw : 0 < w 0) :
    Tendsto (fun s : ℝ => Paper.Barrier.density (s^2) (w s)) (𝓝[>] 0) (𝓝 1) := by
  have hf : ContinuousAt (fun s : ℝ => Real.exp (-(s^2)/w s)^2) 0 :=
    (Real.continuous_exp.continuousAt.comp (f:=fun s : ℝ => -(s^2)/w s)
      ((continuousAt_id.pow 2).neg.div hh hw.ne')).pow 2
  have hl : Tendsto (fun s : ℝ => Real.exp (-(s^2)/w s)^2) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) hf.tendsto
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin,(hh.eventually (lt_mem_nhds hw)).filter_mono
    nhdsWithin_le_nhds] with s hs hh'
  rw [Paper.Barrier.density,formula (sq_pos_of_pos hs) hh']

omit [MeasurableSpace X] [BorelSpace X] in
theorem raised_limit_at (H : G.SmoothNear 0 K) (hv : ContDiff ℝ ∞ V)
    (l : Basis I ℝ X) (a : X → Total I) (hx : x ∈ K) (hh : x ∈ G.domain 0) :
    Tendsto (fun s => G.raisedCost l V a s x) (𝓝[>] 0)
      (𝓝 (base (fun y => G.matrix (0,y)) a x)) := by
  have hd : ContinuousAt (fun s => G.pushed 0 1 V (s,x)) 0 :=
    (level_smooth (H.depth x hx) hv 1).continuousAt.comp (f:=fun s => (s,x)) (x:=0)
      (continuousAt_id.prodMk continuousAt_const)
  have h₀ : 0 < G.pushed 0 1 V (0,x) := by
    simpa only [pushed,push,mul_zero,add_zero,zero_smul] using (show 0 < G.depth (0,x) from hh)
  have hm : ContinuousAt (fun s => G.transported l 0 1 V (s,x)) 0 :=
    (transported_smooth (H.metric x hx) hv l 1).continuousAt.comp (f:=fun s => (s,x)) (x:=0)
      (continuousAt_id.prodMk continuousAt_const)
  have ht := (density_inner hd h₀).mul
    (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (show ContinuousAt
      (fun s => a x ⬝ᵥ G.transported l 0 1 V (s,x) (a x)) 0 from
      dot_continuous.continuousAt.comp (f:=fun s => (a x,G.transported l 0 1 V (s,x) (a x))) (x:=0)
        (continuousAt_const.prodMk
        (hm.clm_apply continuousAt_const))).tendsto)
  simpa only [one_mul,transported,shifted_zero,factor_zero] using! ht

theorem raised_limit (H : G.Corridor A 0 K) (hv : ContDiff ℝ ∞ V)
    (l : Basis I ℝ X) (ha : Continuous a) (μ : Measure X) [μ.IsAddHaarMeasure] :
    Tendsto (fun s => ∫ x in G.domain 0, G.raisedCost l V a s x ∂μ) (𝓝[>] 0)
      (𝓝 (value (μ.restrict (G.domain 0)) (fun y => G.matrix (0,y)) a)) := by
  let Q := G.transported l 0 1 V
  let w := G.pushed 0 1 V
  have hc := H.regular.compact
  have ho := H.defining.opened
  have hi := subset_closure.trans H.covers
  obtain ⟨C,hC,hm⟩ := cylinder_bound (f:=Q) hc fun x hx =>
    (transported_smooth (H.regular.metric x hx) hv l 1).of_le (by simp)
  obtain ⟨_,_,hw⟩ := cylinder_bound (f:=w) hc fun x hx =>
    (level_smooth (H.regular.depth x hx) hv 1).of_le (by simp)
  have hj : MemLp a 2 (μ.restrict (G.domain 0)) :=
    (square_on_compact H.defining.compact ha.continuousOn).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((Quadratic.integrable hj).const_mul ((Fintype.card (Finset I):ℝ)*C)) ?_
  · filter_upwards [hm,hw] with s hs ht
    have hf : ContinuousOn (fun x => Q (s,x)) (G.domain 0) := fun x hx =>
      ((hs.1 x (hi hx)).continuousAt.comp (continuousAt_const.prodMk
        continuousAt_id)).continuousWithinAt
    have hg : ContinuousOn (fun x => w (s,x)) (G.domain 0) := fun x hx =>
      ((ht.1 x (hi hx)).continuousAt.comp (continuousAt_const.prodMk
        continuousAt_id)).continuousWithinAt
    have hb : ContinuousOn (G.raisedCost l V a s) (G.domain 0) :=
      ((density_smooth _).continuous.comp_continuousOn hg).mul
        (dot_continuous.comp_continuousOn (ha.continuousOn.prodMk
          (hf.clm_apply ha.continuousOn)))
    exact hb.aestronglyMeasurable ho.measurableSet
  · filter_upwards [hm] with s hs
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have h₁ : ‖Paper.Barrier.density (s^2) (w (s,x))‖ ≤ 1 := by
      rw [Paper.Barrier.density,norm_pow,Real.norm_eq_abs,abs_of_nonneg (Paper.Barrier.bounded _ _).1]
      exact pow_le_one₀ (Paper.Barrier.bounded _ _).1 (Paper.Barrier.bounded _ _).2
    rw [raisedCost,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans ((base_bound _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs.2.1 _ (hi hx))
        (Nat.cast_nonneg _)) (sq_nonneg _)))
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact raised_limit_at H.regular hv l a (hi hx) hx

end Family

end Minimum

end Bochner
end Paper
end
