module

public import Paper.Transverse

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

namespace Plane

/-! ## Convexity on all lines by continuity at the exceptional lines -/

variable {H : X → ℝ} {x y : X}

section geometry
omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
theorem scaled_midpoint (hh : Hom H) (hc : ConvexOn ℝ univ (fun t : ℝ => H (x+t • y)))
    (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    H ((r • x + a • y) + (r • x + b • y)) ≤
      H (r • x + a • y) + H (r • x + b • y) := by
  have hm := hc.2 (mem_univ (a/r)) (mem_univ (b/r)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs (t : ℝ) : H (r • x + t • y) = r*H (x+(t/r) • y) := by
    rw [← hh r hr.le,smul_add,smul_smul,mul_div_cancel₀ _ hr.ne']
  have he : (r • x+a • y)+(r • x+b • y) = 2 • (r • x+((a+b)/2) • y) := by
    rw [two_smul]
    module
  rw [he,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_ofNat,hh 2 (by norm_num),hs,hs,hs]
  simp only [smul_eq_mul] at hm
  rw [show (a+b)/2/r = 1/2*(a/r)+1/2*(b/r) by ring]
  linarith only [mul_le_mul_of_nonneg_left hm hr.le]

omit [FiniteDimensional ℝ X] in
theorem continuous_midpoint (hh : Hom H) (hf : Continuous H)
    (hc : ConvexOn ℝ univ (fun t : ℝ => H (x+t • y))) (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    H ((r • x + a • y) + (r • x + b • y)) ≤
      H (r • x + a • y) + H (r • x + b • y) := by
  let f := fun z : ℝ => H ((z • x + a • y) + (z • x + b • y))
  let g := fun z : ℝ => H (z • x + a • y) + H (z • x + b • y)
  have hf' : Continuous f := by unfold f;fun_prop
  have hg' : Continuous g := by unfold g;fun_prop
  apply le_of_tendsto_of_tendsto ((hf'.tendsto r).mono_left (nhdsWithin_le_nhds (s:=Ioi r)))
    ((hg'.tendsto r).mono_left (nhdsWithin_le_nhds (s:=Ioi r)))
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact scaled_midpoint hh hc _ _ (hr.trans_lt hz)

theorem Pair.decompose (hp : Pair x y) (hn : d = 2) (u : X) :
    ⟪x,u⟫ • x + ⟪y,u⟫ • y = u := by
  have h : (axis hp.first).Normal y := ⟨hp.second,hp.orth⟩
  exact h.decompose (by rw [Module.finrank_self,hn]) u

theorem coords (hn : d = 2) {u v : X} (hne : u ≠ v) :
    ∃ x y : X, Pair x y ∧ ∃ r a b : ℝ, 0 ≤ r ∧
      u = r • x + a • y ∧ v = r • x + b • y := by
  let y := ‖v-u‖⁻¹ • (v-u)
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) (sub_ne_zero.mpr hne.symm)
  obtain ⟨w,hw⟩ := (axis hy).normal (by rw [Module.finrank_self,hn];decide)
  have ho : ⟪w,y⟫ = 0 := (real_inner_comm _ _).trans hw.perp
  obtain ⟨x,hx,hxo,hxu⟩ : ∃ x : X, ‖x‖ = 1 ∧ ⟪x,y⟫ = 0 ∧ 0 ≤ ⟪x,u⟫ := by
    rcases le_total 0 ⟪w,u⟫ with h|h
    · exact ⟨w,hw.unit,ho,h⟩
    exact ⟨-w,(norm_neg w).trans hw.unit,by rw [inner_neg_left,ho,neg_zero],
      by rw [inner_neg_left];exact neg_nonneg.mpr h⟩
  have hp : Pair x y := ⟨hx,hy,hxo⟩
  have he : ⟪x,v⟫ = ⟪x,u⟫ := by
    rw [← sub_eq_zero,← inner_sub_right]
    have hv : v-u = ‖v-u‖ • y :=
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)) _).symm
    rw [hv,real_inner_smul_right,hxo,mul_zero]
  exact ⟨x,y,hp,_,_,⟪y,v⟫,hxu,(hp.decompose hn u).symm,
    by rw [← he];exact (hp.decompose hn v).symm⟩

end geometry

theorem subadditive [Nontrivial X] (hn : d = 2) (hk : Window K) (hd : Window D)
    {p : ℝ} (hc : Dominates K D p) : Pencil.subadd (diff K D p) := by
  intro u v
  have hh := diff_hom hk.toSolid hd.toSolid p
  rcases eq_or_ne u v with rfl|hne
  · rw [← two_smul ℝ,hh 2 (by norm_num),two_mul]
  obtain ⟨x,y,hp,r,a,b,hr,hu,hv⟩ := coords hn hne
  rw [hu,hv]
  exact continuous_midpoint hh (diff_cont hk.toSolid hd.toSolid p)
    (hp.line hn hk hd hc) a b hr

end Plane

end Paper
end
