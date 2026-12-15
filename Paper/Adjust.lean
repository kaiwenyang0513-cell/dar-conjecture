module

public import Paper.Design
public import Paper.Signs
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

namespace Zonoid
open Metric SupportSets
open scoped ContDiff Convolution

variable {N : ℕ} [NeZero N] {U : Rotation X N}
namespace Design
variable (A : Design U) (z : Fin A.n → X)

/-! ## Variation of the support on one patch -/

theorem support_cont : Continuous (fun p : (Fin A.n → X) × X => ht (A.body p.1) p.2) := by
  simp_rw [fun y => (A.rep y).height]
  exact continuous_snd.norm.add A.extra_cont

theorem uniform : ∃ C : ℝ, 0 < C ∧ ∀ z, A.Allowed z → A.body z ⊆ closedBall (0:X) C := by
  let M (i : Fin A.n) (_ : ZMod N) := (‖(A.patch i).v‖ + A.χ.R + A.χ.R)
  have nn : 0 ≤ ∑ i, ∑ k, M i k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => add_nonneg
      (add_nonneg (norm_nonneg _) A.χ.pos.le) A.χ.pos.le
  refine ⟨1+∑ i, ∑ k, M i k,add_pos_of_pos_of_nonneg zero_lt_one nn,?_⟩
  intro z hz x hx
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne x 0 with rfl|hn
  · rw [norm_zero];exact add_nonneg zero_le_one nn
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have he : ‖x‖ = ⟪u,x⟫ := by
    unfold u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hn)]
  apply (he.trans_le ((A.rep z).upper u x hx)).trans
  rw [support,hu,extra]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    (A.χ.bound _ _).trans ?_)
  rw [hu,one_mul,center,(U.move k).norm_map]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (hz i))) le_rfl

theorem cell_nhds {i : Fin A.n} {u : X} (hu : u ∈ (A.patch i).cell) :
    ∀ᶠ w in 𝓝 u, w ∈ closedBall (A.patch i).center (2*(A.patch i).rad) := by
  apply closedBall_mem_nhds_of_mem
  exact mem_ball.mpr ((mem_closedBall.mp hu.2).trans_lt (by linarith [(A.patch i).pos]))

theorem expand (i : Fin A.n) (k : ZMod N) (w : X) :
    A.χ.bar (A.center z i k) w =
      ∫ h, A.χ.ρ h * |⟪w,U.move k ((A.patch i).v + z i + h)⟫| := by
  have he := A.χ.bar_iso ((A.patch i).v + z i) ((U.move k).symm w) (U.move k)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  exact he.trans (A.χ.rotate _ _ _)

theorem term_shift {z' : Fin A.n → X} (hz : A.Allowed z) (hz' : A.Allowed z')
    {i : Fin A.n} {w : X} (hw : w ∈ closedBall (A.patch i).center (2*(A.patch i).rad)) (k : ZMod N) :
    A.χ.bar (A.center z' i k) w = A.χ.bar (A.center z i k) w +
      ((A.patch i).σ k:ℝ) * ⟪w,U.move k (z' i - z i)⟫ := by
  let b := ((A.patch i).σ k:ℝ) * ⟪w,U.move k (z' i - z i)⟫
  have hi : Integrable (fun h => A.χ.ρ h *
      |⟪w,U.move k ((A.patch i).v + z i + h)⟫|) :=
    A.χ.weighted (continuous_const.inner ((U.move k).continuous.comp
      (continuous_const.add continuous_id))).abs
  have hb : ((A.patch i).σ k:ℝ) * ⟪w,U.move k (z' i - z i)⟫ = ∫ h, A.χ.ρ h * b := by
    rw [integral_mul_const,A.χ.mass,one_mul]
  rw [A.expand,A.expand,hb,← integral_add hi (A.χ.integrable.mul_const b)]
  apply integral_congr_ae
  filter_upwards with h
  rcases le_total A.χ.R ‖h‖ with hh|hh
  · simp only [A.χ.vanishes _ hh,zero_mul,add_zero]
  have he (a : Fin A.n → X) (ha : A.Allowed a) : ‖a i + h‖ ≤ 2*(A.patch i).rad :=
    (norm_add_le _ _).trans (by linarith [ha i,A.small i])
  rw [add_assoc,add_assoc (A.patch i).v,(A.patch i).abs_sign hw (he _ hz'),
    (A.patch i).abs_sign hw (he _ hz)]
  simp only [b,map_add,map_sub,inner_add_right,inner_sub_right]
  ring

def jump (i : Fin A.n) (v : X) := U.signed (A.patch i).σ v

theorem support_shift {z' : Fin A.n → X} (hz : A.Allowed z) (hz' : A.Allowed z')
    {i : Fin A.n} (he : ∀ j, j ≠ i → z' j = z j) {u : X} (hu : u ∈ (A.patch i).cell) :
    ∀ᶠ w in 𝓝 u, ht (A.body z') w = ht (A.body z) w + ⟪w,A.jump i (z' i-z i)⟫ := by
  filter_upwards [A.cell_nhds hu] with w hw
  rw [(A.rep z').height,(A.rep z).height,support,support,add_assoc,add_right_inj,
    ← sub_eq_iff_eq_add',extra,extra,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp_rw [A.term_shift z hz hz' hw,Finset.sum_add_distrib,add_sub_cancel_left,
      jump,Rotation.signed_apply,inner_sum,real_inner_smul_right]
  · intro j _ hj
    simp only [center,he j hj,sub_self]
  · simp

theorem face_shift {z' : Fin A.n → X} (hz : A.Allowed z) (hz' : A.Allowed z')
    {i : Fin A.n} (he : ∀ j, j ≠ i → z' j = z j) {u : X} (hu : u ∈ (A.patch i).cell) :
    face (A.body z') u = A.jump i (z' i-z i) +ᵥ face (A.body z) u :=
  Face.shift (A.shape z).toSolid (A.shape z').toSolid (A.support_shift z hz hz' he hu)

end Design

end Zonoid

end Paper
end
