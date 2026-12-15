module

public import Paper.FirstMinkowski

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

/-! ## Moment and width conditions for the Minkowski problem -/

def OnSphere (σ : Measure X) := ∀ᵐ x ∂σ, ‖x‖ = 1
def Balanced (σ : Measure X) := ∀ x : X, (∫ u, ⟪u,x⟫ ∂σ) = 0
def brightness (σ : Measure X) (x : X) := ∫ u, Frame.cosine x u ∂σ
def Width (σ : Measure X) (c : ℝ) := ∀ e : X, ‖e‖ = 1 → c ≤ brightness σ e

omit [Nontrivial X] in
theorem OnSphere.int (h : OnSphere σ) (hf : Continuous φ) : Integrable φ σ := by
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:X) 1).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (h.mono fun _ hu => hM _ (mem_sphere_zero_iff_norm.mpr hu))

omit [Nontrivial X] in
theorem OnSphere.cont (h : OnSphere σ) : Continuous (brightness σ) := by
  have he (x : X) : brightness σ x =
      ∫ u in sphere (0:X) 1, Frame.cosine x u ∂σ := by
    apply (setIntegral_eq_integral_of_ae_compl_eq_zero _).symm
    filter_upwards [h] with u hu hn
    exact (hn (mem_sphere_zero_iff_norm.mpr hu)).elim
  change Continuous fun x => brightness σ x
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous (f:=Frame.cosine)
    (continuous_const.max (continuous_snd.inner continuous_fst)) (isCompact_sphere _ _)

theorem on_sphere (hd : Window D) : OnSphere (marginal D) := unit hd

theorem brightness_pos (hd : Window D) (hu : ‖u‖ = 1) : 0 < brightness (marginal D) u := by
  let Y := (ℝ ∙ u)ᗮ
  let F := Frame.onto Y
  obtain ⟨hr,hn⟩ := Frame.drop u (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hf : F.Normal u := by simpa only [hu,inv_one,one_smul] using hn
  have he := hf.upper hr hd (continuous_const (y:=(1:ℝ)))
  simp only [one_mul,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [brightness,integral_normal hd
    (show Continuous (Frame.cosine u) from continuous_const.max (continuous_id.inner continuous_const)),he]
  exact (F.window hd).pos volume

theorem width (hd : Window D) : ∃ c > 0, Width (marginal D) c := by
  obtain ⟨e,he,hm⟩ := (isCompact_sphere (0:X) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (on_sphere hd).cont.continuousOn
  refine ⟨_,brightness_pos hd (mem_sphere_zero_iff_norm.mp he),fun u hu => ?_⟩
  exact hm (mem_sphere_zero_iff_norm.mpr hu)

end Area

end Paper
end
