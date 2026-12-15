module

public import Paper.LogDensity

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

/-! ## The convolution estimate, separating one row

We write the N-fold convolution as a single integral over the other
N-1 rows. Translation inside the zero-sum subspace moves the entire
displacement to row zero. Fubini gives the mass of the remaining
factors, including the exact normalizing determinant. -/

open Finset

def spike (N : ℕ) [NeZero N] (x : X) : Slots X N :=
  toLp 2 (fun i => if i=0 then scaleN N • x else 0)

def rest (D : Set X) (z : E X N) := ∏ i ∈ univ.erase 0, p D (z.val i)

section linear
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem spike_cont : Continuous (spike N : X → Slots X N) := by
  apply (PiLp.continuous_toLp 2 (fun _ : ZMod N => X)).comp
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact continuous_const.smul continuous_id
  simp only [ite_eq_right hi]
  exact continuous_const

theorem total_spike (y : X) : total X N (spike N y) = scaleN N • y := by
  simp [spike,total_apply]

def shift (N : ℕ) [NeZero N] (y : X) : E X N :=
  ⟨spike N y - lift N y, by rw [LinearMap.mem_ker,map_sub,total_spike,total_lift,sub_self]⟩

theorem shift_eq (y : X) (z : E X N) :
    z.val + spike N y = (z + shift N y).val + lift N y := by
  change _ = z.val + (spike N y-lift N y) + lift N y
  abel

end linear

theorem translated (N : ℕ) [NeZero N] (hd : Window D) (y : X) :
    (∫ z : E X N, joint D (z.val+spike N y)) = q N D y := by
  simp_rw [shift_eq]
  rw [integral_add_right_eq_self (fun z : E X N => joint D (z.val+lift N y)),
    density_formula N hd]

theorem factor (D : Set X) (z : E X N) (y : X) :
    joint D (z.val+spike N y) = p D (z.val 0 + scaleN N • y) * rest D z := by
  rw [joint,← Finset.mul_prod_erase _ _ (Finset.mem_univ (0:ZMod N))]
  simp only [PiLp.add_apply,spike,ite_true]
  apply congrArg (p D (z.val 0 + scaleN N • y) * ·)
  exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1,add_zero]

theorem joint_nonneg (D : Set X) (x : Slots X N) : 0 ≤ joint D x :=
  Finset.prod_nonneg fun _ _ => p_nn D _

theorem joint_integrable (N : ℕ) [NeZero N] (hd : Window D) :
    Integrable (joint (N:=N) D) volume := by
  simpa only [mul_one] using (joint_int (N:=N) hd (continuous_const (y:=(1:ℝ))))

theorem joint_measurable (N : ℕ) [NeZero N] (hd : Window D) :
    Measurable (joint (N:=N) D) := by
  rw [joint_formula]
  exact ((((weight_cont _).comp (total X N).continuous_of_finiteDimensional).div_const
    _).measurable.indicator (compact_power N hd.compact).measurableSet)

theorem translated_integrable (N : ℕ) [NeZero N] (hd : Window D) :
    Integrable (fun v : E X N × X => joint D (v.1.val+spike N v.2))
      ((volume : Measure (E X N)).prod volume) := by
  have hm : Measurable (fun v : E X N × X => joint D (v.1.val+spike N v.2)) :=
    (joint_measurable N hd).comp
      (((continuous_subtype_val.comp continuous_fst).add (spike_cont.comp continuous_snd)) :
      Continuous (fun v : E X N × X => v.1.val+spike N v.2)).measurable
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · let e := splitMeasurable X N
    have hp : MeasurePreserving e volume volume := product_preserving X N
    have hg : Integrable (joint D ∘ e) ((volume : Measure (E X N)).prod volume) :=
      (hp.integrable_comp_emb e.measurableEmbedding).mpr (joint_integrable N hd)
    filter_upwards [hg.prod_left_ae] with y hy
    simp_rw [shift_eq]
    exact hy.comp_add_right (shift N y)
  simp only [Real.norm_eq_abs,abs_of_nonneg (joint_nonneg _ _),
    translated N hd]
  exact (probability N hd).1

theorem inner_mass (hd : Window D) (z : E X N) :
    (∫ y : X, joint D (z.val+spike N y)) = (scaleN N ^ d)⁻¹ * rest D z := by
  have h := (volume : Measure X).setIntegral_comp_smul_of_pos
    (fun x => p D (z.val 0 + x)) univ (scale_pos N)
  rw [smul_set_univ₀ (scale_pos N).ne',setIntegral_univ,setIntegral_univ,
    integral_add_left_eq_self,mass_p hd,smul_eq_mul,mul_one] at h
  simp_rw [factor]
  rw [integral_mul_const,h]

theorem rest_mass (N : ℕ) [NeZero N] (hd : Window D) :
    (∫ z : E X N, rest D z) = scaleN N ^ d := by
  have h := integral_integral_swap (f:=fun z : E X N => fun y => joint D (z.val+spike N y))
    (translated_integrable N hd)
  simp_rw [inner_mass hd,translated N hd] at h
  rw [integral_const_mul,(probability N hd).2,inv_mul_eq_div,div_eq_iff (pow_pos (scale_pos N) _).ne',
    one_mul] at h
  exact h

theorem density_upper (N : ℕ) [NeZero N] (hd : Window D) {M : ℝ} (hm : ∀ x, p D x ≤ M)
    (y : X) : q N D y ≤ scaleN N ^ d * M := by
  have hr : Integrable (fun z : E X N => rest D z) volume := by
    by_contra h
    exact (pow_pos (scale_pos N) d).ne' ((rest_mass N hd).symm.trans (integral_undef h))
  rw [← translated N hd,← rest_mass N hd,mul_comm _ M,← integral_const_mul]
  let F := fun z : E X N => joint D (z.val+spike N y)
  have hh : ∀ z, F z ≤ M * rest D z := by
    intro z
    unfold F
    rw [factor]
    exact mul_le_mul_of_nonneg_right (hm _) (Finset.prod_nonneg fun _ _ => p_nn _ _)
  have hf : Measurable F :=
    (joint_measurable N hd).comp (measurable_subtype_coe.add measurable_const)
  have hi : Integrable F volume := (hr.const_mul M).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F z from joint_nonneg _ _)]
      exact hh z)
  exact integral_mono hi (hr.const_mul M) hh

end SectionSpace

end Paper
end
