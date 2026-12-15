module

public import Paper.GaugeDiff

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

/-! ## Regularity of the contact domain -/

def Transverse (K L : Set X) := ∀ u : X, ‖u‖ = 1 → Disjoint (face K u) (face L u)
def Contact (K L : Set X) := frontier K ∩ interior L
def gap (K L : Set X) (u : X) := ht L u - ht K u
def radialDomain (K L : Set X) := {x : X | ‖x‖ = 1 ∧ rate L x < rate K x}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Transverse.positive (h : Transverse K L) (hl : Solid L)
    {u x : X} (hu : ‖u‖ = 1) (hx : x ∈ face K u) (hy : x ∈ L) : 0 < gap K L u := by
  rw [gap,sub_pos,← hx.2]
  exact (hl.le u hy).lt_of_ne fun he => disjoint_left.mp (h u hu) hx ⟨hy,he⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem opposite (hk : Window K) (hl : Window L) {u : X} (hu : u ≠ 0) :
    Disjoint (face K u) (face L (-u)) := by
  rw [disjoint_left]
  intro x hx hy
  have ht := ht_pos hl (neg_ne_zero.mpr hu)
  rw [← hy.2,inner_neg_left,hx.2] at ht
  exact (neg_neg_of_pos (ht_pos hk hu)).not_ge ht.le

namespace Gauge

omit [MeasurableSpace X] [BorelSpace X]
variable [Nontrivial X] {a b : ℝ} {x : X}

theorem closure_contact (hk : Window K) (hl : Window L) (h : Transverse K L)
    (hx : x ∈ closure (Contact K L)) : 0 < gap K L (normal K x) := by
  have hs : closure (Contact K L) ⊆ frontier K ∩ L :=
    closure_minimal (inter_subset_inter_right _ interior_subset)
      (isClosed_frontier.inter hl.compact.isClosed)
  obtain ⟨he,hx'⟩ := hs hx
  have hn : x ≠ 0 := fun ha => he.2 (ha.symm ▸ hk.zero)
  exact h.positive hl.toSolid (unit hk hn) (normal_face hk he) hx'

theorem in_domain (hk : Window K) (hl : Window L) (hx : ‖x‖ = 1) :
    x ∈ radialDomain K L ↔ project K x ∈ Contact K L := by
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hp := rate_pos hk hn
  rw [radialDomain,mem_ofPred_eq,and_iff_right hx,Contact,mem_inter_iff,
    and_iff_right (projected hk hn),inside hl,project,rate_hom hl (inv_pos.mpr hp).le,
    inv_mul_eq_div,div_lt_one hp]

theorem sign (hk : Window K) (hl : Window L) (h : ¬L ⊆ K) :
    (radialDomain K L).Nonempty := by
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  have hn : v ≠ 0 := fun he => hv' (he.symm ▸ interior_subset hk.zero)
  have hp := norm_pos_iff.mpr hn
  have ht := ((rate_iff hl).mpr hv).trans_lt (lt_of_not_ge (mt (rate_iff hk).mp hv'))
  refine ⟨‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hp.ne'],?_⟩
  rw [rate_hom hk (inv_pos.mpr hp).le,rate_hom hl (inv_pos.mpr hp).le]
  exact mul_lt_mul_of_pos_left ht (inv_pos.mpr hp)

def covector (D : Set X) (x : X) := ⟪normal D x,x⟫⁻¹ • normal D x

theorem normal_dot (hd : Window D) (hx : x ≠ 0) : 0 < ⟪normal D x,x⟫ := by
  have he := (normal_spec hd hx).2.2
  rw [project,real_inner_smul_right,inv_mul_eq_div,div_eq_iff (rate_pos hd hx).ne'] at he
  exact he.symm ▸ mul_pos (ht_pos hd (normal_ne hd hx)) (rate_pos hd hx)

theorem covector_one (hd : Window D) (hx : x ≠ 0) : ⟪covector D x,x⟫ = 1 := by
  rw [covector,real_inner_smul_left,inv_mul_cancel₀ (normal_dot hd hx).ne']

theorem covector_norm (hd : Window D) (hx : x ≠ 0) :
    ‖covector D x‖ = ⟪normal D x,x⟫⁻¹ := by
  rw [covector,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (normal_dot hd hx)),unit hd hx,
    mul_one]

theorem unit_of_covector (hd : Window D) (hx : x ≠ 0) :
    ‖covector D x‖⁻¹ • covector D x = normal D x := by
  rw [covector_norm hd hx,covector,inv_inv,smul_inv_smul₀ (normal_dot hd hx).ne']

theorem regular (hk : Window K) (hl : Window L) (h : Transverse K L)
    (hx : x ≠ 0) (he : rate K x = rate L x) : covector L x - covector K x ≠ 0 := by
  intro hh
  have hn : normal L x = normal K x := by
    rw [← unit_of_covector hl hx,← unit_of_covector hk hx,sub_eq_zero.mp hh]
  have hp : project L x = project K x := by rw [project,project,he]
  have hh' := (normal_spec hl hx).2
  rw [hp,hn] at hh'
  exact disjoint_left.mp (h _ (unit hk hx)) (normal_spec hk hx).2 hh'

theorem regular_value (hk : Window K) (hl : Window L) (ha : Padded K a) (hb : Padded L b)
    (h : Transverse K L) (hx : ‖x‖ = 1) (he : rate K x = rate L x) :
    ∃ V : X, ⟪V,x⟫ = 0 ∧ 0 < ⟪V,V⟫ ∧
      HasFDerivAt (fun z => Real.log (rate L z) - Real.log (rate K z)) (innerSL ℝ V) x := by
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  refine ⟨covector L x - covector K x,?_,real_inner_self_pos.mpr (regular hk hl h hn he),?_⟩
  · rw [inner_sub_left,covector_one hl hn,covector_one hk hn,sub_self]
  rw [map_sub]
  exact (log_rate hl hb hn).sub (log_rate hk ha hn)

end Gauge

end Paper
end
