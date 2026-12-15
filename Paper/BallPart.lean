module

public import Paper.Faces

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

/-! ## Ball summands and the Lipschitz estimate for the outer normal -/

def Padded (D : Set X) (a : ℝ) : Prop := 0 < a ∧ Summand D (a • ballRef X)

namespace Padded

variable {x y u v : X} {a b : ℝ}
omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
theorem smul (h : Padded D a) (hb : 0 < b) : Padded (b • D) (b*a) := by
  obtain ⟨ha,C,hc,hv,hn,rfl⟩ := h
  exact ⟨mul_pos hb ha,b • C,hc.smul _,hv.smul _,hn.smul_set,
    by rw [smul_add_sets,smul_smul]⟩

omit [FiniteDimensional ℝ X] in
theorem add (h : Padded D a) (hk : Solid K) : Padded (K+D) a := by
  obtain ⟨ha,C,hc,hv,hn,rfl⟩ := h
  exact ⟨ha,K+C,hk.compact.add hc,hk.convex.add hv,hk.ne.add hn,
    by rw [add_left_comm]⟩

omit [FiniteDimensional ℝ X] in
theorem add_padded (h : Padded D a) (h' : Padded K b) : Padded (D+K) (a+b) := by
  obtain ⟨ha,C,hc,hv,hn,rfl⟩ := h
  obtain ⟨hb,H,hh,hw,hm,rfl⟩ := h'
  refine ⟨add_pos ha hb,C+H,hc.add hh,hv.add hw,hn.add hm,?_⟩
  rw [add_add_add_comm]
  exact congrArg (· + (C+H)) ((convex_closedBall (0:X) (1:ℝ)).add_smul ha.le hb.le).symm

omit [FiniteDimensional ℝ X] in
theorem equals_unit (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (hh : 1 ≤ ⟪u,v⟫) : v = u := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← sq_eq_zero_iff,norm_sub_sq_real,real_inner_comm u v,hu]
  nlinarith [norm_nonneg v,sq_nonneg ‖v-u‖,norm_sub_sq_real v u,real_inner_comm v u]

omit [FiniteDimensional ℝ X] in
theorem center_support (hd : Solid D) (ha : 0 < a) {C : Set X} (he : D = a • ballRef X + C)
    (hu : ‖u‖ = 1) (hx : x ∈ face D u) :
    x - a • u ∈ C ∧ ∀ z ∈ C, ⟪u,z⟫ ≤ ⟪u,x - a • u⟫ := by
  have hz (z : X) (h : z ∈ C) : ⟪u,z⟫ ≤ ⟪u,x - a • u⟫ := by
    have h₁ : a • u + z ∈ D := by
      rw [he]
      exact add_mem_add (mem_smul_set.mpr ⟨u,mem_closedBall_zero_iff.mpr hu.le,rfl⟩) h
    have hi := hd.le u h₁
    rw [← hx.2,inner_add_right] at hi
    rw [inner_sub_right]
    linarith
  refine ⟨?_,hz⟩
  obtain ⟨_,⟨v,hv,rfl⟩,y,hy,rfl⟩ := (show x ∈ a • ballRef X + C from he ▸ hx.1)
  have hh := hz y hy
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu] at hh
  have hv' : v = u := equals_unit hu (mem_closedBall_zero_iff.mp hv)
    (le_of_mul_le_mul_left (by linarith) ha)
  rwa [hv',add_sub_cancel_left]

omit [FiniteDimensional ℝ X] in
theorem nearest (hd : Solid D) (ha : 0 < a) {C : Set X} (he : D = a • ballRef X + C)
    (hu : ‖u‖ = 1) (hx : x ∈ face D u) :
    x - a • u ∈ C ∧ ‖x - (x - a • u)‖ = a ∧
    ∀ z ∈ C, a ≤ ‖x-z‖ ∧ (‖x-z‖ = a → z = x - a • u) := by
  obtain ⟨hc,hh⟩ := center_support hd ha he hu hx
  refine ⟨hc,by rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ha,hu,mul_one],
    fun z hz => ?_⟩
  have hi : a ≤ ⟪u,x-z⟫ := by
    have h := hh z hz
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at h
    rw [inner_sub_right]
    linarith
  refine ⟨hi.trans ((real_inner_le_norm _ _).trans_eq (by rw [hu,one_mul])),fun h => ?_⟩
  have h₁ : ‖a⁻¹ • (x-z)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha,h,inv_mul_cancel₀ ha.ne']
  have h₂ : a⁻¹ • (x-z) = u := equals_unit hu h₁ (by
    rw [real_inner_smul_right,inv_mul_eq_div]
    exact (one_le_div ha).mpr hi)
  rw [← h₂,smul_inv_smul₀ ha.ne',sub_sub_cancel]

omit [FiniteDimensional ℝ X] in
theorem lipschitz (h : Padded D a) (hd : Solid D)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : x ∈ face D u) (hy : y ∈ face D v) :
    ‖u-v‖ ≤ ‖x-y‖ / a := by
  obtain ⟨ha,C,_,_,_,he⟩ := h
  obtain ⟨hc,hh⟩ := center_support hd ha he hu hx
  obtain ⟨hc',hh'⟩ := center_support hd ha he hv hy
  rcases eq_or_ne u v with rfl|hn
  · rw [sub_self,norm_zero]
    exact div_nonneg (norm_nonneg _) ha.le
  have hi := hh _ hc'
  have hi' := hh' _ hc
  simp only [inner_sub_right,real_inner_smul_right] at hi hi'
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  apply le_trans _ (real_inner_le_norm _ _)
  rw [← mul_assoc,← sq,← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right]
  linarith

omit [FiniteDimensional ℝ X] in
theorem unique (h : Padded D a) (hd : Solid D) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x ∈ face D u) (hy : x ∈ face D v) : u = v := by
  have hh := h.lipschitz hd hu hv hx hy
  rw [sub_self,norm_zero,zero_div] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

end Padded

end Paper
end
