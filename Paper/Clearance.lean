module

public import Paper.Contact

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Contact
variable {P Q R : Set X} {γ r ε s δ C : ℝ}

/-! ## Choosing the dilation first, then the perturbation size -/

omit [MeasurableSpace X] [BorelSpace X]

theorem separate (hk : Solid K) (hl : Solid L) (h : ¬K ⊆ L) :
    ∃ u : X, ht L u < ht K u := by
  by_contra! hh
  apply h
  intro x hx
  rw [(represents_solid hl).eq_window]
  exact fun u => (hk.le u hx).trans (hh u)

omit [FiniteDimensional ℝ X] in
theorem choose_gamma (A : ℝ) {p q : ℝ} (h : p < q) (hr : r < 1) (hd : 0 < δ) :
    ∃ γ : ℝ, 1 < γ ∧ γ*r < 1 ∧ A*(γ-1) < δ ∧ γ*p < q := by
  have h₁ : ∀ᶠ γ : ℝ in 𝓝 1, γ*r < 1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simpa using hr :
      (1:ℝ)*r < 1))
  have h₂ : ∀ᶠ γ : ℝ in 𝓝 1, A*(γ-1) < δ :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa using hd : A*((1:ℝ)-1) < δ))
  have h₃ : ∀ᶠ γ : ℝ in 𝓝 1, γ*p < q :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using h : (1:ℝ)*p < q))
  exact ((show ∀ᶠ γ : ℝ in 𝓝[>] 1, 1 < γ from self_mem_nhdsWithin).and
    ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists

omit [FiniteDimensional ℝ X] in
theorem marked (hq : Window Q) (hg : 1 < γ) (hr : 0 < r) (he : 0 < ε)
    {ρ : ℝ} (hb : ball (0:X) ρ ⊆ Q) (hc : R ⊆ closedBall (0:X) C)
    (h : ε*(1+γ*r)*C < (γ-1)*ρ) {x z : X} (hz : z ∈ R)
    (hx : γ • (x+(r*ε) • z) ∈ Q+ε • R) : x ∈ interior Q := by
  obtain ⟨y,hy,_,⟨w,hw,rfl⟩,hxy⟩ := hx
  have hγ := zero_lt_one.trans hg
  have ha := sub_pos.mpr hg
  let v := (γ-1)⁻¹ • (ε • w - (γ*r*ε) • z)
  have hv : v ∈ interior Q := by
    apply interior_mono hb
    rw [isOpen_ball.interior_eq,mem_ball_zero_iff]
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha,inv_mul_eq_div,div_lt_iff₀ ha]
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he,
      abs_of_pos (mul_pos (mul_pos hγ hr) he)]
    have h₁ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hc hw)) he.le
    have h₂ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hc hz))
      (mul_pos (mul_pos hγ hr) he).le
    linarith
  have heq : γ⁻¹ • y + (γ⁻¹*(γ-1)) • v = x := by
    apply (smul_right_injective X hγ.ne')
    dsimp only at hxy ⊢
    rw [smul_add,smul_inv_smul₀ hγ.ne',smul_smul,mul_inv_cancel_left₀ hγ.ne',
      show (γ-1) • v = _ from smul_inv_smul₀ ha.ne' _,← add_sub_assoc,hxy,
      smul_add,smul_smul,mul_assoc,add_sub_cancel_right]
  rw [← heq]
  exact hq.convex.combo_self_interior_mem_interior hy hv (inv_pos.mpr hγ).le
    (mul_pos (inv_pos.mpr hγ) ha) (by field_simp;ring)

omit [FiniteDimensional ℝ X] in
theorem height_bound (hR : Window R) (hc : R ⊆ closedBall (0:X) C) (u : X) :
    ht R u ≤ ‖u‖ * C := by
  obtain ⟨x,hx,he⟩ := hR.attains u
  exact he.ge.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hc hx)) (norm_nonneg _)))

omit [FiniteDimensional ℝ X] in
theorem choose_size (hp : Window P) (hq : Window Q) (hr : 0 < r) (hg : 1 < γ)
    {u v : X} (hu : ht Q u < ht P u) (hv : γ * ht P v < ht Q v) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ R : Set X, Window R → R ⊆ closedBall (0:X) C →
    (¬γ • (P+(r*ε) • R) ⊆ Q+ε • R) ∧ (¬Q+ε • R ⊆ γ • (P+(r*ε) • R)) ∧
    ∀ x z : X, z ∈ R → γ • (x+(r*ε) • z) ∈ Q+ε • R → x ∈ interior Q := by
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq.zero)
  have hγ := zero_lt_one.trans hg
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, ht Q u + t*(‖u‖*C) < ht P u :=
    (show Continuous (fun t : ℝ => ht Q u + t*(‖u‖*C)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hu : ht Q u + 0*(‖u‖*C) < ht P u))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, γ*(ht P v + r*t*(‖v‖*C)) < ht Q v :=
    (show Continuous (fun t : ℝ => γ*(ht P v + r*t*(‖v‖*C))) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hv : γ*(ht P v + r*0*(‖v‖*C)) < ht Q v))
  have h₃ : ∀ᶠ t : ℝ in 𝓝 0, t*(1+γ*r)*C < (γ-1)*ρ :=
    (show Continuous (fun t : ℝ => t*(1+γ*r)*C) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using mul_pos (sub_pos.mpr hg) hρ : 0*(1+γ*r)*C < (γ-1)*ρ))
  filter_upwards [self_mem_nhdsWithin,
    (h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds] with t ht₀ hh
  intro R hR hc
  have he : 0 < t := ht₀
  have ha := mul_pos hr he
  have hk := (hp.add (hR.smul ha)).smul hγ
  have hl := hq.add (hR.smul he)
  have hK (w : X) : ht (γ • (P+(r*t) • R)) w = γ * (ht P w + r*t*ht R w) := by
    rw [Face.height_scale (hp.add (hR.smul ha)).toSolid hγ.le,
      height_sum hp.toSolid (hR.smul ha).toSolid,Face.height_scale hR.toSolid ha.le]
  have hL (w : X) : ht (Q+t • R) w = ht Q w + t*ht R w := by
    rw [height_sum hq.toSolid (hR.smul he).toSolid,Face.height_scale hR.toSolid he.le]
  refine ⟨fun h => ?_,fun h => ?_,fun _ _ hz hx => marked hq hg hr he hb hc hh.2.2 hz hx⟩
  · have hi := ht_mono hk.toSolid hl.toSolid h u
    rw [hK,hL] at hi
    have hm := mul_le_mul_of_nonneg_left (height_bound hR hc u) he.le
    have hn : ht P u ≤ γ * (ht P u + r*t*ht R u) := by
      have hh := le_add_of_nonneg_right (a:=ht P u) (mul_nonneg ha.le (ht_nonneg hR u))
      exact hh.trans (le_mul_of_one_le_left ((ht_nonneg hp u).trans hh) hg.le)
    linarith [hh.1]
  have hi := ht_mono hl.toSolid hk.toSolid h v
  rw [hL,hK] at hi
  have hm := mul_le_mul_of_nonneg_left (height_bound hR hc v) ha.le
  have hn := mul_le_mul_of_nonneg_left hm hγ.le
  linarith [hh.2.1,mul_nonneg he.le (ht_nonneg hR v)]

end Contact

end Paper
end
