module

public import Paper.RootChange
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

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

namespace Area
open Scalar
variable {m : ℕ} {a b c t s : ℝ}

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {P Q R U V W : Measure E} {T : E → F}

/-! ## The pointwise inequality against a common dominating measure -/

theorem RootOrder.restrict (h : RootOrder m P Q W) {O : Set E} (ho : MeasurableSet O) :
    RootOrder m (P.restrict O) (Q.restrict O) (W.restrict O) := by
  intro R _ hr
  have hu : R ≤ (plane m (1/2) P Q).restrict O := by
    rw [plane,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_smul]
    exact hr _ (by norm_num)
  have hh : R ≤ W := h R (hr.enlarge Measure.restrict_le_self Measure.restrict_le_self)
  have hs := (ae_restrict_mem (μ:=plane m (1/2) P Q) ho).filter_mono (ae_mono hu)
  exact (Measure.restrict_eq_self_of_ae_mem hs).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) hh)

theorem RootOrder.densities [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : RootOrder m P Q W) (hm : 0 < m) {ν : Measure E} [SigmaFinite ν]
    {f g k : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : 0 ≤ᵐ[ν] f) (hg₀ : 0 ≤ᵐ[ν] g) (hk₀ : 0 ≤ᵐ[ν] k)
    (hp : P = ν.withDensity (fun x => ENNReal.ofReal (f x)))
    (hq : Q = ν.withDensity (fun x => ENNReal.ofReal (g x)))
    (hw : W = ν.withDensity (fun x => ENNReal.ofReal (k x))) :
    ∀ᵐ x ∂ν, root m (f x) + root m (g x) ≤ root m (k x) := by
  let j := fun x => ENNReal.ofReal (joinMass m (f x) (g x))
  have hj : Measurable j := by
    unfold j joinMass root
    fun_prop
  have hr : SubMass m P Q (ν.withDensity j) := by
    intro t ht
    rw [plane,hp,hq,← withDensity_smul _ hf.ennreal_ofReal,
      ← withDensity_smul _ hg.ennreal_ofReal,← withDensity_add_left (f:= ENNReal.ofReal (cost m t) • fun x => ENNReal.ofReal (f x)) (measurable_const.smul hf.ennreal_ofReal)]
    apply withDensity_mono
    filter_upwards [hf₀,hg₀] with x hx hy
    have ha : 0 ≤ f x := hx
    have hb : 0 ≤ g x := hy
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,j]
    rw [← ENNReal.ofReal_mul (cost_nonneg _ ht.1.le),
      ← ENNReal.ofReal_mul (cost_nonneg _ (sub_nonneg.mpr ht.2.le)),
      ← ENNReal.ofReal_add (mul_nonneg (cost_nonneg _ ht.1.le) ha)
        (mul_nonneg (cost_nonneg _ (sub_nonneg.mpr ht.2.le)) hb)]
    exact ENNReal.ofReal_le_ofReal (join_support hm ha hb ht)
  have : IsFiniteMeasure (ν.withDensity j) :=
    isFiniteMeasure_of_le _ (hr (1/2) (by norm_num))
  have hh := h _ hr
  rw [hw] at hh
  have hle : j ≤ᵐ[ν] fun x => ENNReal.ofReal (k x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hj
    intro A ha _
    rw [← withDensity_apply _ ha,← withDensity_apply _ ha]
    exact hh _
  filter_upwards [hle,hf₀,hg₀,hk₀] with x hx hf' hg' hk'
  have hh' := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ k x from hk')).mp hx
  have hh'' := root_mono m (join_nonneg m hf' hg') hh'
  rwa [joinMass,pow_root (x:=root m (f x)+root m (g x)) hm.ne' (add_nonneg (Real.rpow_nonneg hf' _) (Real.rpow_nonneg hg' _))] at hh''

end Area

end Paper
end
