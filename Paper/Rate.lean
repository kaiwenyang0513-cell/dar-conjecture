module

public import Paper.Entropy
public import Paper.Convolution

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

open WithLp
namespace SectionSpace
variable {N : ℕ} [NeZero N]

/-! ## The asymptotic section formula of Proposition 2.1 -/

/-- The value at zero is irrelevant for the limit. -/
def sectionRoot (D : Set X) (n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    let _ : NeZero n := ⟨h⟩
    root n (volume.real (flat n D))

theorem sectionRoot_eq (D : Set X) (N : ℕ) [NeZero N] :
    sectionRoot D N = root N (volume.real (flat N D)) :=
  dite_eq_right (NeZero.ne N)

theorem sectionRoot_factor (N : ℕ) [NeZero N] (hd : Window D) :
    sectionRoot D N = root N (q N D 0) * psi volume D := by
  have hp := psi_pos volume hd
  have h₀ : volume.real (flat N D) = q N D 0 * psi volume D ^ N := by
    rw [q_zero,div_mul_cancel₀ _ (pow_pos hp N).ne']
  rw [sectionRoot_eq,h₀,root_mul N (q_nonneg N D _) (pow_nonneg hp.le _),
    pow_root (NeZero.ne N) hp.le]

theorem constant_root {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => root n a) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  simpa only [root,Real.rpow_zero] using
    (tendsto_const_nhds (x:=a)).rpow h (Or.inl ha.ne')

theorem polynomial_root (m : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => root n (scaleN n ^ m * a)) atTop (𝓝 1) := by
  have hh := (tendsto_rpow_div_mul_add ((m:ℝ)/2) 1 0 zero_ne_one).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := hh.mul (constant_root ha)
  rw [one_mul] at h
  refine h.congr fun n => ?_
  have hs : 0 ≤ scaleN n := Real.sqrt_nonneg _
  rw [Function.comp_apply,one_mul,add_zero,root_mul _ (pow_nonneg hs _) ha.le]
  congr 1
  rw [root,scaleN,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  ring

theorem rate [Nontrivial X] (hd : Window D) :
    Tendsto (sectionRoot D) atTop (𝓝 (psi volume D)) := by
  obtain ⟨M,hM,hm⟩ := p_max hd
  have hl := ((polynomial_root d _ (hd.pos volume)).inv₀ one_ne_zero).mul_const (psi volume D)
  have hu := (polynomial_root d _ hM).mul_const (psi volume D)
  rw [inv_one,one_mul] at hl
  rw [one_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with n hn
    let : NeZero n := ⟨by omega⟩
    rw [sectionRoot_factor n hd]
    apply mul_le_mul_of_nonneg_right _ (Tilt.nonneg _ _)
    have hp := mul_pos (pow_pos (scale_pos n) d) (hd.pos volume)
    have he := root_mono n (inv_pos.mpr hp).le (density_lower hn hd)
    simpa only [root,Real.inv_rpow hp.le] using he
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [sectionRoot_factor n hd]
  exact mul_le_mul_of_nonneg_right
    (root_mono n (q_nonneg n D 0) (density_upper n hd hm 0)) (Tilt.nonneg _ _)

end SectionSpace

end Paper
end
