module

public import Paper.RayFormula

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

/-! ## Uniform inner and outer bounds for all the moving constraints -/

variable {A : CutFamily X ι} {M C R T : ℝ}

structure Envelope (A : CutFamily X ι) (M C R : ℝ) : Prop where
  base : Window A.body
  positive : 0 < M
  multiple : 0 < C
  length : 0 < R
  lower : ∀ i x, -M ≤ A.F i x
  upper : ∀ i, ∀ x ∈ A.body, A.F i x ≤ M
  width : ∀ i, M ≤ C*A.b i
  thick : 2*(d:ℝ)*2^d*C ≤ R
  radial : (d:ℝ)*C ≤ R

omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
theorem envelope (hd : Window A.body) :
    ∃ M C R : ℝ, Envelope A M C R := by
  obtain ⟨B,hB⟩ := (isCompact_univ.prod hd.compact).exists_bound_of_continuousOn A.test_cont.continuousOn
  let M := |B|+1
  have hM : 0 < M := by unfold M;positivity
  obtain ⟨i,_,hi⟩ := isCompact_univ.exists_isMinOn univ_nonempty A.height_cont.continuousOn
  let C := M/A.b i
  have hc : 0 < C := div_pos hM (A.pos i)
  have hb (j : ι) (x : X) (hx : x ∈ A.body) : |A.F j x| ≤ M := by
    have hh : ‖A.F j x‖ ≤ B := hB (j,x) ⟨mem_univ _,hx⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨M,C,1+2*(d:ℝ)*2^d*C+d*C,hd,hM,hc,by positivity,?_,
    fun j x hx => (le_abs_self _).trans (hb j x hx),?_,?_,?_⟩
  · intro j x
    rcases A.sign j with h|h
    · exact (neg_nonpos.mpr hM.le).trans (h x)
    rw [h]
    exact (abs_le.mp (hb j 0 (interior_subset hd.zero))).1
  · intro j
    exact (div_mul_cancel₀ M (A.pos i).ne').ge.trans
      (mul_le_mul_of_nonneg_left (hi (mem_univ j)) hc.le)
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  exact le_add_of_nonneg_left (by positivity)

namespace Envelope

variable (h : Envelope A M C R)
include h

theorem speed_bound {x w : X} (hr : A.Regular x w) :
    |A.speed x| ≤ ht A.body w/d * R := by
  obtain ⟨i,hi,he⟩ := hr.maximizer h.base
  have hn : (0:ℝ) < d := by
    have : Nontrivial X := ⟨w,0,norm_pos_iff.mp (zero_lt_one.trans_eq hr.2.1.symm)⟩
    exact Nat.cast_pos.mpr Module.finrank_pos
  have hp := h.width i
  rw [(hr.common h.base hi).2] at hp
  rw [he]
  refine (abs_le.mpr ⟨h.lower i x,h.upper i x hr.1⟩).trans (hp.trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ hn]
  exact (show C*ht A.body w*d = ht A.body w*(d*C) by ring).trans_le
    (mul_le_mul_of_nonneg_left h.radial (ht_nonneg h.base _))

omit [FiniteDimensional ℝ X]

theorem shell (hT : C ≤ T) : Laplace.Shell A.body (A.region T) (C/T) := by
  have h0 := h.multiple.trans_le hT
  have ha := div_nonneg h.multiple.le h0.le
  have hb := (div_le_one h0).mpr hT
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_iff]
    intro i
    have h₁ := h.base.convex.smul_mem_of_zero_mem (interior_subset h.base.zero) hx
      (show 1-C/T ∈ Icc 0 1 from ⟨sub_nonneg.mpr hb,sub_le_self 1 ha⟩)
    refine (h.upper _ _ h₁).trans ((h.width i).trans ?_)
    rw [slack,real_inner_smul_right,mul_sub,mul_left_comm T (1-C/T),← mul_assoc,
      show (1-C/T)*T=T-C by field_simp]
    linarith only [mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr hT)]
  intro x hx
  rw [mem_smul_set_iff_inv_smul_mem₀ (show 1+C/T ≠ 0 by positivity)]
  intro i
  rw [real_inner_smul_right,inv_mul_le_iff₀ (by positivity : 0 < 1+C/T)]
  have h₁ := (h.lower i x).trans ((A.mem_iff T x).mp hx i)
  unfold slack at h₁
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ h0]
  linarith only [h₁,h.width i]

theorem compact_region (hT : C ≤ T) : IsCompact (A.region T) :=
  (h.base.compact.smul _).of_isClosed_subset (A.closed T) (h.shell hT).2

theorem window_region (hT : C < T) : Window (A.region T) := by
  have h₀ := h.multiple.trans hT
  have hp := sub_pos.mpr ((div_lt_one h₀).mpr hT)
  have hz := interior_mono (h.shell hT.le).1 (h.base.smul hp).zero
  exact ⟨⟨h.compact_region hT.le,A.convex_region _,0,hz⟩,hz⟩

theorem in_double (hT : C ≤ T) : A.region T ⊆ (2:ℝ) • A.body := by
  have ht := h.multiple.trans_le hT
  have ha := div_nonneg h.multiple.le ht.le
  exact (h.shell hT).2.trans (Laplace.nested h.base (by positivity)
    (by linarith only [(div_le_one ht).mpr hT]))

omit [CompactSpace ι] [Nonempty ι] in
theorem bounds (hT : C ≤ T) :
    1-R/T ≤ (1-C/T)^d ∧ (1+C/T)^d ≤ 1+R/T := by
  have ht := h.multiple.trans_le hT
  have ha := div_nonneg h.multiple.le ht.le
  have hb := (div_le_one ht).mpr hT
  have h₁ := Laplace.powers d ha hb
  rw [← mul_div_assoc] at h₁
  have h₂ := h₁.trans (div_le_div_of_nonneg_right h.thick ht.le)
  have h₃ := one_le_pow₀ (n:=d) (le_add_of_nonneg_right ha)
  have h₄ := pow_le_one₀ (sub_nonneg.mpr hb) (sub_le_self 1 ha) (n:=d)
  constructor <;> linarith only [h₂,h₃,h₄]

theorem gap_bounded (hT : 0 ≤ T) {x : X} (hx : x ∈ A.body) : A.gap T x ≤ M := by
  obtain ⟨i,hi⟩ := A.hit T x
  rw [hi]
  exact (sub_le_self _ (mul_nonneg hT (slack_nn hx i))).trans (h.upper _ _ hx)

end Envelope

end CutFamily

end Paper
end
