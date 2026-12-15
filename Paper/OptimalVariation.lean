module

public import Paper.VolumeMaximizer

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

/-! ## Varying the support heights of a maximizing body -/

theorem positive_work (hs : OnSphere σ) (hc : 0 < c) (hw : Width σ c) (hd : Window D) :
    0 < work σ D := by
  have hh : D ∈ 𝓝[≠] (0:X) := mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hd.zero)
  obtain ⟨x,hx,h₀⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[≠] (0:X), x ∈ D from hh)
    self_mem_nhdsWithin).exists
  exact (mul_pos hc (norm_pos_iff.mpr (show x ≠ 0 from h₀))).trans_le (work_lower hs hw hd hx)

namespace Maximizer

omit [Nontrivial X] [IsFiniteMeasure σ] in
theorem comparison (h : Maximizer σ a D) (hl : Window L) (hs : 0 < s)
    (hb : work σ L ≤ s*a) :
    volume.real L ≤ s^d * volume.real D := by
  have hi := inv_pos.mpr hs
  have hh : work σ (s⁻¹ • L) ≤ a := by
    rw [work_scale σ hl.toSolid hi.le,inv_mul_le_iff₀ hs]
    exact hb
  have hg := h.largest _ (hl.smul hi) hh
  rw [show volume.real (s⁻¹ • L) = _ from Brunn.rescale volume L hi.le,
    inv_pow,inv_mul_le_iff₀ (pow_pos hs _)] at hg
  exact hg

theorem support_estimate (h : Maximizer σ a D) (hs : OnSphere σ) (hc : Continuous φ)
    (hwin : Window (raised h.toWindow hc t)) :
    work σ (raised h.toWindow hc t) ≤ a + t * (∫ u, φ u ∂σ) := by
  have hm := hs.int h.toSolid.continuous
  have hl := (hs.int hc).const_mul t
  refine le_trans ?_ (add_le_add_left h.allowed _)
  unfold work
  rw [← integral_const_mul,← integral_add hm hl]
  apply integral_mono_ae (hs.int hwin.continuous) (hm.add hl)
  filter_upwards [hs] with u hu
  obtain ⟨x,hx,he⟩ := hwin.attains u
  have hh := (Test.cut_iff (Test.direction (-φ) hc.neg) h.toWindow t x).mp hx u hu
  change ⟪u,x⟫ + t * (-φ u) ≤ ht D u at hh
  change ht _ u ≤ ht D u + t * φ u
  rw [← he]
  linarith only [hh]

end Maximizer

end Area

end Paper
end
