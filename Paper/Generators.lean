module

public import Paper.RemoveSmall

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

/-! ## Two padded generators spanning a cone past both input bodies -/

structure Generators (K L : Set X) where
  A : Set X
  B : Set X
  η : ℝ
  range : η ∈ Ioo (0:ℝ) 1
  left : Window A
  right : Window B
  padded_left : ∃ r, Padded A r
  padded_right : ∃ r, Padded B r
  first : K = A + η • B
  second : L = B + η • A

omit [MeasurableSpace X] [BorelSpace X] in
theorem normalize_generators (hk : Window K) (hl : Window L) (hp : Window P) (hq : Window Q)
    (hη : η ∈ Ioo (0:ℝ) 1) (he : K = P + η • L) (hf : L = Q + η • K) :
    K = (1-η^2)⁻¹ • P + η • ((1-η^2)⁻¹ • Q) := by
  have hd : 0 < 1-η^2 := by nlinarith [hη.1,hη.2]
  have ht := inv_pos.mpr hd
  have hw := (hp.smul ht).add ((hq.smul ht).smul hη.1)
  have hh : Caps.ht K = Caps.ht ((1-η^2)⁻¹ • P + η • ((1-η^2)⁻¹ • Q)) := by
    funext u
    have h₁ := congrArg (fun D => Caps.ht D u) he
    have h₂ := congrArg (fun D => Caps.ht D u) hf
    change Caps.ht K u = Caps.ht (P + η • L) u at h₁
    change Caps.ht L u = Caps.ht (Q + η • K) u at h₂
    rw [height_sum hp.toSolid (hl.smul hη.1).toSolid,Face.height_scale hl.toSolid hη.1.le] at h₁
    rw [height_sum hq.toSolid (hk.smul hη.1).toSolid,Face.height_scale hk.toSolid hη.1.le] at h₂
    rw [height_sum (hp.smul ht).toSolid ((hq.smul ht).smul hη.1).toSolid,
      Face.height_scale hp.toSolid ht.le,Face.height_scale (hq.smul ht).toSolid hη.1.le,
      Face.height_scale hq.toSolid ht.le]
    field_simp
    linear_combination h₁ + η * h₂
  exact (represents_solid hk.toSolid).unique (hh.symm ▸ represents_solid hw.toSolid)

theorem generators (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε) :
    Nonempty (Generators (primeLeft P R s ε) (secondBody Q R ε)) := by
  obtain ⟨ha,hb,hk,hl⟩ := corollary_3_2 H
  obtain ⟨hp,hq⟩ := H.windows
  have hα := mul_pos (sub_pos.mpr H.exponent.1) h.small
  have h₁ := remove_padded hp h.shape h.ball ha hα h.small hk
  have h₂ := remove_padded hq h.shape h.ball hb h.small hα hl
  obtain ⟨η,hη,⟨A,hA,⟨a,ha⟩,he⟩,B,hB,⟨b,hb⟩,hf⟩ :=
    ((show ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
      (h₁.and h₂)).exists
  have ht : 0 < (1-η^2)⁻¹ := inv_pos.mpr (by nlinarith [hη.1,hη.2])
  have hK := hp.add (h.shape.smul hα)
  have hL := hq.add (h.shape.smul h.small)
  exact ⟨⟨_,_,η,hη,hA.smul ht,hB.smul ht,⟨_,ha.smul ht⟩,⟨_,hb.smul ht⟩,
    normalize_generators hK hL hA hB hη he hf,
    normalize_generators hL hK hB hA hη hf he⟩⟩

end Sections
end Paper
end
