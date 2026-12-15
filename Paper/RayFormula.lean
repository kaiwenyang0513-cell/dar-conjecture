module

public import Paper.Active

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

/-! ## The radial expansion, uniformly on compact intervals of velocities -/

variable {A : CutFamily X ι} {x w : X}

section basic
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

omit [CompactSpace ι] [Nonempty ι] in
theorem expansion (A : CutFamily X ι) (x : X) {T : ℝ} (ht : 0 < T) (z : ℝ) (i : ι) :
    A.F i ((1-z/T) • x)-T*A.slack ((1-z/T) • x) i =
      A.F i ((1-z/T) • x)-z*⟪A.u i,x⟫-T*A.slack x i := by
  unfold slack
  rw [real_inner_smul_right]
  field_simp
  ring

theorem Regular.ray_limit (h : A.Regular x w) (hd : Window A.body)
    {Y : Type*} {l : Filter Y} {T Z : Y → ℝ} {z : ℝ}
    (ht : Tendsto T l atTop) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun y => A.gap (T y) ((1-Z y/T y) • x)) l
      (𝓝 (A.speed x - z*Caps.ht A.body w)) := by
  let g := fun y => (1-Z y/T y) • x
  have hg : Tendsto g l (𝓝 x) := by
    simpa only [g,sub_zero,one_smul] using ((hz.div_atTop ht).const_sub (1:ℝ)).smul_const x
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨i,hi,he⟩ := h.maximizer hd
    have h₀ := (((A.test_of i).tendsto _).comp hg).sub (hz.mul_const ⟪A.u i,x⟫)
    rw [← he,(h.common hd hi).1,h.2.2.1] at h₀
    have hh := h₀.eventually (lt_mem_nhds ha)
    filter_upwards [hh,ht.eventually (eventually_gt_atTop 0)] with y hy hy'
    apply lt_of_lt_of_le _ (A.below (T y) (g y) i)
    unfold g
    rw [expansion _ _ hy',show A.slack x i=0 from hi,mul_zero,sub_zero]
    rwa [(h.common hd hi).1,h.2.2.1]
  intro a ha
  have hall : ∀ᶠ p : Y × ι in l ×ˢ 𝓝ˢ (univ : Set ι),
      A.F p.2 (g p.1)-Z p.1*⟪A.u p.2,x⟫-T p.1*A.slack x p.2 < a := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro i _
    let L : Filter (Y × ι) := l ×ˢ 𝓝 i
    have h₁ : Tendsto Prod.fst L l := tendsto_fst
    have h₂ : Tendsto Prod.snd L (𝓝 i) := tendsto_snd
    have h₃ : Tendsto (fun p : Y × ι => A.F p.2 (g p.1)-Z p.1*⟪A.u p.2,x⟫)
        L (𝓝 (A.F i x-z*⟪A.u i,x⟫)) :=
      ((A.test_cont.tendsto (i,x)).comp (h₂.prodMk_nhds (hg.comp h₁))).sub
        ((hz.comp h₁).mul (((A.normal_cont.inner continuous_const).tendsto i).comp h₂))
    have htt := ht.comp h₁
    rcases (slack_nn h.1 i).eq_or_lt with he|he
    · have hi : i ∈ A.tight x := he.symm
      have hlt : A.F i x-z*⟪A.u i,x⟫ < a := by
        rw [(h.common hd hi).1,h.2.2.1]
        exact (sub_le_sub_right (le_speed hi) _).trans_lt ha
      filter_upwards [h₃.eventually (gt_mem_nhds hlt),htt.eventually (eventually_ge_atTop 0)]
        with p hp hp'
      exact (sub_le_self _ (mul_nonneg hp' (slack_nn h.1 p.2))).trans_lt hp
    have h₄ := htt.atTop_mul_pos he (((A.slack_cont x).tendsto i).comp h₂)
    filter_upwards [h₃.eventually (gt_mem_nhds (lt_add_one _)),
      h₄.eventually (eventually_ge_atTop (A.F i x-z*⟪A.u i,x⟫+1-a))] with p hp hp'
    simp only [Function.comp_apply] at hp'
    exact sub_lt_iff_lt_add.mpr (hp.trans_le (by linarith only [hp']))
  filter_upwards [hall.curry,ht.eventually (eventually_gt_atTop 0)] with y hy hy'
  obtain ⟨i,hi⟩ := A.hit (T y) ((1-Z y/T y) • x)
  rw [hi,expansion _ _ hy']
  exact hy.self_of_nhdsSet i (mem_univ _)

theorem Regular.uniform_ray (h : A.Regular x w) (hd : Window A.body)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ Icc (-M) M,
      |A.residual t ((1-t*z) • x)/t - (A.speed x-z*Caps.ht A.body w)| < ε := by
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0:ℝ) ×ˢ 𝓝ˢ (Icc (-M) M),
      |A.gap p.1⁻¹ ((1-p.2/p.1⁻¹) • x) - (A.speed x-p.2*Caps.ht A.body w)| < ε := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro z _
    let L := 𝓝[>] (0:ℝ) ×ˢ 𝓝 z
    have h₁ : Tendsto Prod.fst L (𝓝[>] (0:ℝ)) := tendsto_fst
    have h₂ : Tendsto Prod.snd L (𝓝 z) := tendsto_snd
    have h₃ := ((h.ray_limit hd (tendsto_inv_nhdsGT_zero.comp h₁) h₂).sub
      ((h₂.mul_const (Caps.ht A.body w)).const_sub (A.speed x))).abs
    rw [sub_self,abs_zero] at h₃
    exact h₃.eventually (gt_mem_nhds hε)
  filter_upwards [hh.curry,self_mem_nhdsWithin] with t ht ht'
  intro z hz
  have hi := ht.self_of_nhdsSet z hz
  rw [A.gap_eq (inv_pos.mpr ht'),inv_inv,div_inv_eq_mul,mul_comm z] at hi
  rw [div_eq_inv_mul]
  exact hi

end basic

omit [MeasurableSpace X] [BorelSpace X] in
theorem Regular.inward_limit [Nontrivial X] (h : A.Regular x w) (hd : Window A.body) (s : ℝ) :
    Tendsto (fun T => A.gap T (inward d T s • x)) atTop
      (𝓝 (A.speed x-Caps.ht A.body w/d*s)) := by
  have hi := h.ray_limit hd (show Tendsto (fun r:ℝ => r) atTop atTop from tendsto_id) (drop_tendsto (n:=d) Module.finrank_pos.ne' s)
  rw [show s/d*Caps.ht A.body w = Caps.ht A.body w/d*s by ring] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [drop,mul_div_cancel_left₀ _ hT.ne',sub_sub_cancel]

end CutFamily

end Paper
end
