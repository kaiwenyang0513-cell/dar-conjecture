module

public import Paper.OuterLimit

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

namespace Exterior
variable {x y u v : X} {t T : ℝ}

/-! ## Nearest points in an outer parallel set -/

omit [MeasurableSpace X] [BorelSpace X]

def foot (hd : Solid D) (x : X) :=
  (exists_norm_eq_iInf_of_complete_convex hd.ne hd.compact.isComplete hd.convex x).choose

def outward (hd : Solid D) (x : X) := ‖x-foot hd x‖⁻¹ • (x-foot hd x)

section
omit [FiniteDimensional ℝ X]

theorem minimal (hd : Solid D) (x : X) :
    foot hd x ∈ D ∧ ‖x - foot hd x‖ = ⨅ y : D, ‖x-y.val‖ :=
  (exists_norm_eq_iInf_of_complete_convex hd.ne hd.compact.isComplete hd.convex x).choose_spec

theorem foot_mem (hd : Solid D) (x : X) : foot hd x ∈ D := (minimal hd x).1

theorem variational (hd : Solid D) (x : X) (hy : y ∈ D) :
    ⟪x-foot hd x,y-foot hd x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hd.convex (foot_mem hd x)).mp (minimal hd x).2 y hy

theorem nearest (hd : Solid D) (x : X) (hy : y ∈ D) : ‖x-foot hd x‖ ≤ ‖x-y‖ := by
  rw [(minimal hd x).2]
  exact ciInf_le (show BddBelow (range fun w : D => ‖x-w.val‖) from
    ⟨0,forall_mem_range.mpr (fun _ => norm_nonneg _)⟩) (⟨y,hy⟩ : D)

theorem inside (hd : Solid D) (hx : x ∈ D) : foot hd x = x := by
  have hi := nearest hd x hx
  rw [sub_self,norm_zero] at hi
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hi (norm_nonneg _)))).symm

theorem nonexpansive (hd : Solid D) (x y : X) : ‖foot hd x-foot hd y‖ ≤ ‖x-y‖ := by
  rcases eq_or_ne (foot hd x) (foot hd y) with he|he
  · rw [he,sub_self,norm_zero]
    exact norm_nonneg _
  have h₁ := variational hd x (foot_mem hd y)
  have h₂ := variational hd y (foot_mem hd x)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  apply le_trans _ (real_inner_le_norm _ _)
  rw [← sq,← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right] at *
  linarith

theorem foot_continuous (hd : Solid D) : Continuous (foot hd) := by
  apply LipschitzWith.continuous (K:=1)
  intro x y
  rw [ENNReal.coe_one,one_mul,edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (nonexpansive hd _ _)

theorem outward_unit (hd : Solid D) (hx : x ∉ D) : ‖outward hd x‖ = 1 :=
  norm_smul_inv_norm (𝕜:=ℝ) (sub_ne_zero.mpr (fun he => hx (he.symm ▸ foot_mem hd x)))

theorem foot_face (hd : Solid D) (x : X) : foot hd x ∈ face D (outward hd x) := by
  refine ⟨foot_mem hd x,le_antisymm (hd.le _ (foot_mem hd x)) ?_⟩
  obtain ⟨y,hy,hh⟩ := hd.attains (outward hd x)
  rw [← hh,outward,real_inner_smul_left,real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left
    (sub_nonpos.mp (by rw [← inner_sub_right];exact variational hd x hy))
    (inv_nonneg.mpr (norm_nonneg _))

theorem foot_boundary (hd : Solid D) (hx : x ∉ D) : foot hd x ∈ frontier D :=
  Gauge.boundary hd (foot_face hd x) (norm_ne_zero_iff.mp ((outward_unit hd hx).trans_ne one_ne_zero))

theorem mem_expand (hd : Solid D) (ht : 0 < t) :
    x ∈ expand D t ↔ ‖x - foot hd x‖ ≤ t := by
  constructor
  · rintro ⟨w,hw,_,⟨z,hz,rfl⟩,rfl⟩
    apply (nearest hd _ hw).trans
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp hz)
  intro hh
  refine mem_add.mpr ⟨foot hd x,foot_mem hd x,x-foot hd x,?_,add_sub_cancel _ _⟩
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne',ballRef,mem_closedBall_zero_iff,
    norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht,inv_mul_eq_div,div_le_one ht]
  exact hh

end

theorem Regular.stable {ι : Type*} {l : Filter ι} {p n : ι → X}
    (hd : Solid D) (h : Regular D x u) (hp : Tendsto p l (𝓝 x))
    (hn : ∀ᶠ i in l, ‖n i‖ = 1 ∧ p i ∈ face D (n i)) : Tendsto n l (𝓝 u) := by
  intro S hs
  change ∀ᶠ i in l, n i ∈ S
  obtain ⟨V,hv,ho,hu⟩ := _root_.mem_nhds_iff.mp hs
  let K := ((sphere (0:X) 1 ∩ Vᶜ) ×ˢ D) ∩ {z : X × X | z.2 ∈ face D z.1}
  have hc : IsCompact K := (((isCompact_sphere _ _).inter_right ho.isClosed_compl).prod
    hd.compact).inter_right (Face.closed_graph hd)
  have hh : x ∉ Prod.snd '' K := by
    rintro ⟨⟨v,y⟩,⟨⟨⟨he,ht⟩,_⟩,hy⟩,rfl⟩
    have heq := h.2.2 v (mem_sphere_zero_iff_norm.mp he) hy
    exact ht (heq.symm ▸ hu)
  filter_upwards [hn,hp.eventually ((hc.image continuous_snd).isClosed.isOpen_compl.mem_nhds hh)]
    with i hi he
  apply hv
  by_contra hv'
  exact he ⟨(n i,p i),⟨⟨⟨mem_sphere_zero_iff_norm.mpr hi.1,hv'⟩,hi.2.1⟩,hi.2⟩,rfl⟩

theorem Regular.outer_tendsto (hd : Solid D) (h : Regular D x u) :
    Tendsto (outward hd) (𝓝[Dᶜ] x) (𝓝 u) := by
  have hp := (foot_continuous hd).continuousWithinAt (x:=x) (s:=Dᶜ)
  rw [ContinuousWithinAt,inside hd h.1.1] at hp
  apply h.stable hd hp
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ⟨outward_unit hd hy,foot_face hd y⟩

end Exterior

end Paper
end
