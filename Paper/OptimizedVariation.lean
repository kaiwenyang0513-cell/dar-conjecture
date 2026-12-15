module

public import Paper.ShapeVariation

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
namespace CutFamily
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]

/-! ## Right derivatives of the optimized integral and its logarithm -/

variable {A : CutFamily X ι}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem perturb_iff (A : CutFamily X ι) (t : ℝ) (x : X) :
    x ∈ A.perturb t ↔ ∀ i, ⟪A.u i,x⟫ + t*A.F i x ≤ A.b i := by
  let f := fun i => ⟪A.u i,x⟫ - A.b i + t*A.F i x
  have hc : Continuous f := ((A.normal_cont.inner continuous_const).sub A.height_cont).add
    (continuous_const.mul (A.test_at x))
  change sSup (f '' univ) ≤ 0 ↔ _
  rw [csSup_le_iff (isCompact_univ.bddAbove_image hc.continuousOn)
    (univ_nonempty.image f),forall_mem_image]
  simp only [mem_univ,true_implies,f]
  exact forall_congr' fun _ => by constructor <;> intro <;> linarith

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem perturb_zero (A : CutFamily X ι) : A.perturb 0 = A.body := by
  ext x
  simp [A.perturb_iff,body]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem perturb_shell (hd : Window A.body) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      Window (A.perturb t) ∧ Laplace.Shell A.body (A.perturb t) (C*t) ∧ C*t ≤ 1/2 := by
  obtain ⟨M,C,R,h⟩ := envelope hd
  refine ⟨C,h.multiple,?_⟩
  have ht : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (tendsto_id (x:=𝓝 (0:ℝ)))).const_mul C
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop C),
    ht.eventually (ge_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with t hp ht
  have he := A.perturb_eq (h.multiple.trans hp)
  rw [inv_inv] at he
  rw [he]
  exact ⟨h.window_region hp,by simpa only [div_inv_eq_mul] using h.shell hp.le,ht⟩

variable [Nontrivial X]

theorem shell_error (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D)
    {B : ℝ → Set X} {C : ℝ} (hC : 0 < C)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Window (B t) ∧ Laplace.Shell D (B t) (C*t) ∧ C*t ≤ 1/2) :
    Tendsto (fun t : ℝ => (Tilt.mass μ (B t) (tilt μ D) - psi μ (B t))/t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,κ,_,_,he⟩ := Laplace.tilt_error μ hd
  have ht : Tendsto (fun t : ℝ => M^2/(2*κ)*C^2*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (tendsto_id (x:=𝓝 (0:ℝ)))).const_mul (M^2/(2*κ)*C^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hs,self_mem_nhdsWithin] with t h ht
    have hp : 0 < t := ht
    have h₁ := he (C*t) (by positivity) h.2.2 _ h.1.compact h.2.1
    exact div_nonneg h₁.2.1 hp.le
  filter_upwards [hs,self_mem_nhdsWithin] with t h ht
  have hp : 0 < t := ht
  have h₁ := he (C*t) (by positivity) h.2.2 _ h.1.compact h.2.1
  exact (div_le_iff₀ hp).mpr ((h₁.2.2.1.trans h₁.2.2.2).trans_eq (by ring))

theorem optimized_error (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window A.body) :
    Tendsto (fun t : ℝ =>
      (Tilt.mass μ (A.perturb t) (tilt μ A.body) - psi μ (A.perturb t))/t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,hs⟩ := perturb_shell hd
  exact shell_error μ hd hC hs

theorem variation_psi (N : Normals μ A.body (ballRef X)) :
    Tendsto (fun t : ℝ => (psi μ A.body - psi μ (A.perturb t))/t)
      (𝓝[>] 0) (𝓝 (boundary N (fun _ x => Paper.weight (tilt μ A.body) x*A.speed x))) := by
  have h := (variation N (weight_cont (tilt μ A.body))).add (optimized_error μ N.base)
  rw [add_zero] at h
  refine h.congr (fun t => ?_)
  rw [← (best_tilt μ N.base).best,← add_div]
  unfold Tilt.mass Paper.weight
  rw [sub_add_sub_cancel]

theorem right_deriv {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun t : ℝ => (f 0-f t)/t) (𝓝[>] 0) (𝓝 a)) :
    HasDerivWithinAt f (-a) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
  exact h.neg.congr (fun t => by rw [slope_def_field,sub_zero,← neg_div,neg_sub])

theorem psi_deriv (N : Normals μ A.body (ballRef X)) :
    HasDerivWithinAt (fun t => psi μ (A.perturb t))
      (-boundary N (fun _ x => Paper.weight (tilt μ A.body) x*A.speed x)) (Ici 0) 0 := by
  apply right_deriv
  rw [perturb_zero]
  exact variation_psi N

theorem log_deriv (N : Normals μ A.body (ballRef X)) :
    HasDerivWithinAt (fun t => Real.log (psi μ (A.perturb t)))
      (-boundary N (fun _ x => Paper.weight (tilt μ A.body) x*A.speed x) / psi μ A.body)
      (Ici 0) 0 := by
  have h := (psi_deriv N).log (by rw [perturb_zero];exact (psi_pos μ N.base).ne')
  rwa [perturb_zero] at h

end CutFamily

end Paper
end
