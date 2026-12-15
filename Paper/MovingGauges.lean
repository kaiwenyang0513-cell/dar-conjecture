module

public import Paper.WindowLimits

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

/-! ## Uniformity on compact sets and convergence on moving rays -/

theorem compact_test {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    {S : Set Z} {P : ℕ → Z → Prop} (hs : IsCompact S)
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ w : ℕ → Z, (∀ i, w i ∈ S) → ∀ y ∈ S, Tendsto w atTop (𝓝 y) →
        ∀ᶠ i in atTop, P (k i) (w i)) :
    ∀ᶠ i in atTop, ∀ z ∈ S, P i z := by
  by_contra he
  obtain ⟨u,hu,hh⟩ := exists_seq_forall_of_frequently (not_eventually.mp he)
  push Not at hh
  choose w hw hp using hh
  obtain ⟨y,hy,φ,hφ,ht⟩ := hs.tendsto_subseq hw
  obtain ⟨i,hi⟩ := (h (u ∘ φ) (hu.comp hφ.tendsto_atTop) (w ∘ φ) (fun i => hw _) y hy ht).exists
  exact hp (φ i) hi

theorem of_heights (ha : ∀ i, Window (A i)) (hd : Window D)
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ w : ℕ → X, (∀ i, ‖w i‖ = 1) → ∀ y : X, ‖y‖ = 1 → Tendsto w atTop (𝓝 y) →
        Tendsto (fun i => ht (A (k i)) (w i)) atTop (𝓝 (ht D y))) : Limit A D := by
  apply of_uniform ha hd
  intro ε he
  have hu : ∀ᶠ i in atTop, ∀ z ∈ sphere (0:X) 1, |ht (A i) z-ht D z| ≤ ε := by
    apply compact_test (isCompact_sphere _ _)
    intro k hk w hw y hy ht'
    have hh := ((h k hk w (fun i => mem_sphere_zero_iff_norm.mp (hw i)) y
      (mem_sphere_zero_iff_norm.mp hy) ht').sub ((hd.continuous.tendsto _).comp ht')).abs
    rw [sub_self,abs_zero] at hh
    exact (hh.eventually (gt_mem_nhds he)).mono fun _ hx => le_of_lt hx
  exact hu.mono fun _ hi u hu => hi u (mem_sphere_zero_iff_norm.mpr hu)

omit [FiniteDimensional ℝ X] in
theorem Limit.inner (h : Limit A D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ u : X, ‖u‖ = 1 → c ≤ ht (A i) u := by
  obtain ⟨r,hr,hg⟩ := ht_lower h.target
  refine ⟨r/2,half_pos hr,?_⟩
  have hs := tendsto_iff_dist_tendsto_zero.mp h.near
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hr))] with i hi
  intro u hu
  have he : ‖ht (A i) u - ht D u‖ < r/2 :=
    (Area.support_dist (P:=Label.Approximation.packed (h.each i).toSolid)
      (Q:=Label.Approximation.packed h.target.toSolid) (h.each i).toSolid h.target.toSolid hu).trans_lt hi
  rw [Real.norm_eq_abs,abs_lt] at he
  linarith [show r ≤ ht D u from by simpa [hu] using hg u]

variable [Nontrivial X]

theorem rate_control (hd : Window D) (hc : 0 < c)
    (h : ∀ u, ‖u‖ = 1 → c ≤ ht D u) (x y : X) :
    ‖rate D x - rate D y‖ ≤ c⁻¹ * ‖x-y‖ := by
  have aux (x y : X) : rate D x - rate D y ≤ c⁻¹ * ‖x-y‖ := by
    by_cases hx : x = 0
    · rw [hx,rate_zero hd,zero_sub]
      exact (neg_nonpos.mpr (rate_nonneg hd y)).trans (by positivity)
    have hl : ‖Gauge.gradient D x‖ ≤ c⁻¹ := by
      rw [NormalChart.gradient_norm hd hx]
      exact (inv_anti₀ hc (h _ (Gauge.unit hd hx)))
    have hu := (real_inner_le_norm (Gauge.gradient D x) (x-y)).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    rw [inner_sub_right,Gauge.pairing hd hx] at hu
    exact (sub_le_sub_left (Gauge.grad_upper hd hx _) _).trans hu
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by rw [neg_le,neg_sub,norm_sub_rev]; exact aux y x,aux x y⟩

theorem Limit.gauge (h : Limit A D) (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun i => rate (A i) (w i)) atTop (𝓝 (rate D v)) := by
  obtain ⟨c,hc,hl⟩ := h.inner
  have hp : Tendsto (fun i => rate (A i) v) atTop (𝓝 (rate D v)) := by
    by_cases hn : v = 0
    · simp_rw [hn,rate_zero h.target,rate_zero (h.each _)]
      exact tendsto_const_nhds
    have hq := Selection.rate_limit (A:=fun i => Label.Approximation.packed (h.each i).toSolid)
      (P:=Label.Approximation.packed h.target.toSolid) h.near (fun i => h.each i) h.target hn
    exact hq
  have hb := (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul c⁻¹
  rw [mul_zero] at hb
  have he : Tendsto (fun i => rate (A i) (w i) - rate (A i) v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => norm_nonneg _)
      (hl.mono fun i hi => rate_control (h.each i) hc hi _ _)
  simpa only [sub_add_cancel,zero_add] using he.add hp

theorem Limit.polar (h : Limit A D) : Limit (polarBody ∘ A) (polarBody D) := by
  apply of_heights (fun i => polar_window (h.each _)) (polar_window h.target)
  intro k hk w _ y _ hy
  simp only [height_polar (h.each _),height_polar h.target]
  exact (h.subseq hk).gauge hy

end Windows
end Sections
end Paper
end
