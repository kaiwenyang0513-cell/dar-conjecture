module

public import Paper.FaceBounds

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace FaceGrowth
open Real Scalar Compound SectionData Cells
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G J : Set E} {x y z : E} {a b α β γ δ s t : ℝ} {p : ℕ}
    {I : Type*} [LinearOrder I] [Fintype I]
    {S : Set (ℝ × ℝ × E)} {ρ : (ℝ × ℝ × E) → ℝ} {A : (ℝ × ℝ × E) → Matrix I I ℝ}
    {ω : Idx I p → ℝ}

/-! ## The dilation at time zero and the precise growth factor -/

theorem first_scaled (γ : ℝ) (x : E) :
    point γ 0 (γ • x) = γ • point 1 0 x := by simp [point]

theorem scale_gain {l : ℕ} (hγ : 0 < γ) (hl : 0 < l) (t δ : ℝ) :
    γ^l*Growth.gain l δ γ t = (γ*(1-t))^l + t*(γ*(1-t))^(l-1)*((l:ℝ)+δ) := by
  have he : γ^(l-1) = γ^l/γ := by
    apply (eq_div_iff hγ.ne').mpr
    rw [← pow_succ,Nat.sub_add_cancel hl]
  rw [Growth.gain,mul_pow,mul_pow,he]
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def mass (μ : Measure E) (J : Set E) (q : ℝ × ℝ × E → ℝ) (a b : ℝ) :=
  ∫ z in J, alongFace q a b z ∂μ

theorem initial_scaling (e : Faces S F G) (h : Data S ρ A)
    (hγ : 0 < γ) (hj : J ⊆ F) (ho : MeasurableSet J)
    (hp : p ≤ Fintype.card I) (ω : Idx I p → ℝ) :
    mass μ (γ • J) (weighted ρ A ω) γ 0 =
      γ^(Fintype.card I+Module.finrank ℝ E-p) * mass μ J (weighted ρ A ω) 1 0 := by
  let q := weighted ρ A ω
  have he : ∫ x in J, alongFace q γ 0 (γ • x) ∂μ =
      γ^(Fintype.card I-p)*∫ x in J, alongFace q 1 0 x ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun ho
    intro x hx
    dsimp only [alongFace]
    rw [first_scaled]
    exact h.toRegular.weighted_scale hp ω _ (e.left (hj hx)) _ hγ
  rw [μ.setIntegral_comp_smul_of_pos (alongFace q γ 0) J hγ,smul_eq_mul] at he
  rw [show Fintype.card I+Module.finrank ℝ E-p = Module.finrank ℝ E+(Fintype.card I-p)
    by omega,pow_add,mul_assoc]
  have hu := congrArg (fun x => γ^(Module.finrank ℝ E) * x) he
  rw [mul_inv_cancel_left₀ (pow_pos hγ _).ne'] at hu
  exact hu

variable {μ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem energy_nonneg (h : Data S ρ A) (ω : Idx I p → ℝ) {X : ℝ × ℝ × E} (hx : X ∈ S) :
    0 ≤ weighted ρ A ω X :=
  mul_nonneg (h.positive X hx).le (eval_nonneg (lift_psd _ (h.semidefinite X hx)) _)

theorem growth_time (e : Faces S F G) (h : Data S ρ A) (hγ : 0 < γ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (1:ℝ) 2)
    (hl : p < Fintype.card I + Module.finrank ℝ E) (ω : Idx I p → ℝ)
    (ho : IsOpen J) (hc : Convex ℝ J) (hj : J ⊆ F)
    (hm : J.Nonempty → Margin μ J F G (alongFace ρ 1 0) (alongFace ρ 0 1)
      (alongFace ρ 1 1) s δ (Fintype.card I))
    {D : Set E} (hi : (γ*(1-t)) • J+t • G ⊆ D)
    (he : D ⊆ (γ*(1-t)) • F+t • G) (hd : MeasurableSet D) :
    Growth.gain (Fintype.card I + Module.finrank ℝ E - p) δ γ t *
      mass μ (γ • J) (weighted ρ A ω) γ 0 ≤
      mass μ D (weighted ρ A ω) (γ*(1-t)) t := by
  let a := γ*(1-t)
  have ha := mul_pos hγ (sub_pos.mpr ht.2)
  have ht' := (e.mix h.cone ha ht.1).mono_left he
  have hn : 0 ≤ᵐ[μ.restrict D] alongFace (weighted ρ A ω) a t :=
    (ae_restrict_mem hd).mono fun _ hx => energy_nonneg h _ (ht' hx)
  have h₀ : 0 ≤ mass μ D (weighted ρ A ω) a t := integral_nonneg_of_ae hn
  by_cases hJ : J.Nonempty
  · have hm' := hm hJ
    by_cases hp : p ≤ Fintype.card I
    · rw [initial_scaling μ e h hγ hj ho.measurableSet hp,mul_left_comm,← mul_assoc]
      rcases h.mixing.energy_dichotomy h.cone.isOpen h.cone.convex h.semidefinite ω with hz|⟨hw,_⟩
      · have hzero : mass μ J (weighted ρ A ω) 1 0 = 0 := by
          apply integral_eq_zero_of_ae
          filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
          rw [alongFace,weighted,hz _ (e.left (hj hx)),mul_zero,Pi.zero_apply]
        simp only [hzero,mul_zero]
        exact h₀
      · have hz := (e.output h ha ht.1 hp hw e.open_left e.convex_left
          e.nonempty_left Subset.rfl).integrable μ
        have hle := setIntegral_mono_set (hz.mono_set he) hn (Eventually.of_forall fun _ hx => hi hx)
        refine le_trans ?_ hle
        have hg := e.growth h ha ht.1 hs hp hl hw ho hc hJ hj hm'
        rw [scale_gain hγ (Nat.sub_pos_of_lt hl),mul_comm]
        exact hg
    · have hz : ∀ x, energy (A x) ω = 0 := fun x => above_rank (lt_of_not_ge hp) _ _
      simp only [mass,alongFace,weighted,hz,mul_zero,integral_zero,le_refl]
  · rw [not_nonempty_iff_eq_empty.mp hJ,smul_set_empty,mass,setIntegral_empty,mul_zero]
    exact h₀

end FaceGrowth
end Paper
end
