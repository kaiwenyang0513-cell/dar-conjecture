module

public import Paper.LogCone
public import Paper.SimpleReduction

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace SectionData

open scoped MatrixOrder

open Real Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {U V X : E} {f g : E → ℝ} {q r s a b : ℝ} {m p : ℕ}

/-! ## Differentiating along a ray of the cone -/

theorem along {L : E →L[ℝ] ℝ} (h : HasFDerivAt f L X) (V : E) :
    HasDerivAt (fun t : ℝ => f (X + t • V)) (L V) 0 :=
  h.hasLineDerivAt V

theorem tangent (hf : ConcaveOn ℝ S f) (hd : DifferentiableAt ℝ f X)
    (hx : X ∈ S) (hv : V ∈ S) :
    f V - f X ≤ fderiv ℝ f X (V-X) := by
  apply ge_of_tendsto (along hd.hasFDerivAt (V-X)).tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
  have hs : (1-t) • X + t • V = X + t • (V-X) := by
    rw [sub_smul,one_smul,smul_sub]
    abel
  have h := hf.2 hx hv (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [hs,smul_eq_mul,smul_eq_mul] at h
  rw [zero_add,zero_smul,add_zero,smul_eq_mul,inv_mul_eq_div,le_div_iff₀ ht.1]
  linarith

theorem euler (hs : LogScale S q f) (hd : DifferentiableAt ℝ f X)
    (hx : X ∈ S) : fderiv ℝ f X X = q := by
  have h := along hd.hasFDerivAt X
  have h₁ := (hasDerivAt_id' (0:ℝ)).const_add 1
  have h₂ := ((h₁.log (by norm_num)).const_mul q).const_add (f X)
  have h₃ : HasDerivAt (fun t : ℝ => f X + q*log (1+t)) q 0 := by
    simpa only [add_zero,div_one,mul_one] using h₂
  apply h.unique
  apply h₃.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht
  rw [← hs hx (show 0 < 1+t by linarith),add_smul,one_smul]

theorem log_of_root {q : ℝ} (h : 0 < q) (hp : ∀ x ∈ S, 0 < f x)
    (hr : ConcaveOn ℝ S (fun x => (f x)^q⁻¹)) :
    ConcaveOn ℝ S fun x => log (f x) := by
  have h₁ : ConcaveOn ℝ S (fun x => log ((f x)^q⁻¹)) := by
    refine ⟨hr.1,fun {x} hx {y} hy {a b} ha hb hab => ?_⟩
    have hx' : f x ^ q⁻¹ ∈ Ioi (0:ℝ) := rpow_pos_of_pos (hp x hx) _
    have hy' : f y ^ q⁻¹ ∈ Ioi (0:ℝ) := rpow_pos_of_pos (hp y hy) _
    exact (strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab).trans
      (log_le_log ((convex_Ioi (0:ℝ)) hx' hy' ha hb hab) (hr.2 hx hy ha hb hab))
  apply (h₁.smul h.le).congr
  intro x hx
  dsimp only
  rw [smul_eq_mul,log_rpow (hp x hx),mul_inv_cancel_left₀ h.ne']

theorem LogScale.add (hf : LogScale S q f) (hg : LogScale S r g) :
    LogScale S (q+r) (fun x => f x+g x) := by
  intro x hx t ht
  dsimp only
  rw [hf hx ht,hg hx ht]
  ring

theorem LogScale.neg (hf : LogScale S q f) : LogScale S (-q) (fun x => -f x) := by
  intro x hx t ht
  dsimp only
  rw [hf hx ht]
  ring

end SectionData
end Paper
end
