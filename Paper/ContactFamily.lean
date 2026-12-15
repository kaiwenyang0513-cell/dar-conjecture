module

public import Paper.Clearance
public import Paper.Perturb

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

/-! ## Lemma 4.1 up to the topological argument -/

open Zonoid
open scoped ContDiff
variable {N : ℕ} [NeZero N] {U : Rotation X N} {P Q R : Set X} {γ ε s : ℝ}

def margin (s : ℝ) (P Q : Set X) : ℝ :=
  (2-s)⁻¹ * Real.log ((ratio volume s P Q)⁻¹)

theorem Extremal.margin_pos (H : Extremal U s P Q) : 0 < margin s P Q :=
  mul_pos (inv_pos.mpr (sub_pos.mpr H.exponent.2)) (Real.log_pos
    ((one_lt_inv₀ (ratio_pos volume H.exponent.1 H.windows.1 H.windows.2)).mpr H.below))

def firstBody (P R : Set X) (s γ ε : ℝ) := γ • (P+((s-1)*ε) • R)
def secondBody (Q R : Set X) (ε : ℝ) := Q+ε • R

structure Admissible (U : Rotation X N) (P Q R : Set X) (s γ ε : ℝ) : Prop where
  dilation : 1 < γ
  upper : γ*(s-1) < 1
  slack : ((d-1:ℕ):ℝ)*(γ-1) < margin s P Q
  small : 0 < ε
  shape : Window R
  invariant : U.Invariant R
  ball : Padded R 1
  smooth : ∀ w : X, w ≠ 0 → ContDiffAt ℝ ∞ (ht R) w
  limit : Limit (ht R)
  transverse : Transverse (firstBody P R s γ ε) (secondBody Q R ε)
  neither : (¬firstBody P R s γ ε ⊆ secondBody Q R ε) ∧
    (¬secondBody Q R ε ⊆ firstBody P R s γ ε)
  marked : ∀ x z : X, z ∈ R → γ • (x+((s-1)*ε) • z) ∈ secondBody Q R ε → x ∈ interior Q

theorem Zonoid.Design.ball (A : Design U) (z : Fin A.n → X) : Padded (A.body z) 1 := by
  have he := A.extra_rep z
  exact ⟨zero_lt_one,_,he.compact,he.convex,he.ne,by rw [one_smul];rfl⟩

theorem Extremal.perturbations (H : Extremal U s P Q) :
    ∃ γ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ R, Admissible U P Q R s γ ε := by
  let : Nontrivial X := Module.nontrivial_of_finrank_pos ((by decide : 0 < 3).trans_le H.dim)
  obtain ⟨hp,hq⟩ := H.windows
  obtain ⟨h₁,h₂⟩ := H.no_translate 0
  rw [zero_vadd] at h₁ h₂
  obtain ⟨u,hu⟩ := Contact.separate H.left H.right h₁
  obtain ⟨v,hv⟩ := Contact.separate H.right H.left h₂
  have hr := sub_pos.mpr H.exponent.1
  obtain ⟨γ,hγ,hb,hδ,hv'⟩ := Contact.choose_gamma ((d-1:ℕ):ℝ) hv
    (show s-1 < 1 by linarith [H.exponent.2]) H.margin_pos
  obtain ⟨A⟩ := design U
  obtain ⟨C,_,hC⟩ := A.uniform
  refine ⟨γ,?_⟩
  filter_upwards [self_mem_nhdsWithin,Contact.choose_size hp hq hr hγ hu hv' C] with ε he hh
  obtain ⟨z,hz,ht⟩ := A.exists_transverse hp hq (zero_lt_one.trans hγ) hr he hb
  obtain ⟨hP,hQ,hm⟩ := hh _ (A.shape z) (hC z hz)
  refine ⟨A.body z,hγ,hb,hδ,he,A.shape z,A.invariant z,A.ball z,
    fun _ hw => A.smooth z hw,A.limit z,?_,⟨hP,hQ⟩,hm⟩
  simpa only [Design.modify,one_smul,Transverse,firstBody,secondBody] using ht

namespace Admissible

variable (h : Admissible U P Q R s γ ε) (H : Extremal U s P Q)
include h

theorem approximation :
    ∃ (n : ℕ → ℕ) (v : ∀ i, Fin (n i) → X),
    Tendsto (fun i => hausdorffDist (poly (v i)) R) atTop (𝓝 0) := h.limit.hausdorff h.shape.toSolid

include H

theorem bodies : Candidate U (firstBody P R s γ ε) (secondBody Q R ε) := by
  obtain ⟨hp,hq⟩ := H.windows
  have hr := mul_pos (sub_pos.mpr H.exponent.1) h.small
  exact ⟨((hp.add (h.shape.smul hr)).smul (zero_lt_one.trans h.dilation)).toSolid,
    (hq.add (h.shape.smul h.small)).toSolid,(H.invL.sum (h.invariant.smul _)).smul _,
    H.invR.sum (h.invariant.smul _)⟩

theorem padded : Padded (firstBody P R s γ ε) (γ*((s-1)*ε)) ∧
    Padded (secondBody Q R ε) ε := by
  have hp := (h.ball.smul (mul_pos (sub_pos.mpr H.exponent.1) h.small)).add H.left
  have hq := (h.ball.smul h.small).add H.right
  rw [mul_one] at hp hq
  exact ⟨hp.smul (zero_lt_one.trans h.dilation),hq⟩

theorem signs [Nontrivial X] :
    (radialDomain (firstBody P R s γ ε) (secondBody Q R ε)).Nonempty ∧
    (radialDomain (secondBody Q R ε) (firstBody P R s γ ε)).Nonempty := by
  obtain ⟨hk,hl⟩ := (h.bodies H).windows
  exact ⟨Gauge.sign hk hl h.neither.2,Gauge.sign hl hk h.neither.1⟩

theorem gap_positive [Nontrivial X] {x : X}
    (hx : x ∈ closure (Contact (firstBody P R s γ ε) (secondBody Q R ε))) :
    0 < gap (firstBody P R s γ ε) (secondBody Q R ε) (Gauge.normal (firstBody P R s γ ε) x) :=
  Gauge.closure_contact (h.bodies H).windows.1 (h.bodies H).windows.2 h.transverse hx

end Admissible

end Paper
end
