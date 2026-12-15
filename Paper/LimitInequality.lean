module

public import Paper.OpenMark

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

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

namespace Approximation
open Side TopologicalSpace Zonoid Exterior
open scoped ContDiff
variable {Z O : Set X} {a : ℝ} {x u : X} {w : X → ℝ}

variable [Nontrivial X] (A : Approximation s K L Z)
    {o : Side} {g : X → ℝ} {J : Set X}

/-! ## Passing to a smooth zonoid and localizing again by normal -/

variable {p q l : ℝ}

include A

theorem integrated (hp : ProjectionInequality p q l 0 K L O)
    (hk : Window K) (hl : Window L) (ho : IsOpen O) (hn : 0 ≤ l) (hs : 1 < s)
    (hz : Window Z) (hf : ∀ u : X, u ≠ 0 → DifferentiableAt ℝ (ht Z) u)
    (hj : MeasurableSet J) (hm : ∀ y z, z ∈ Z → y+(s-1) • z ∈ J → y ∈ O)
    (F : Family X m) :
    Integrated s p q l 0 (K+scale s left • Z) (L+scale s right • Z)
      (K+L+scale s total • Z) J (fun u => translate s (Face.point Z u) F) := by
  intro w hw h₀
  have h₁ := A.mass_limit hk hz hs hf hw (o:=left) (fun i => (A.generic i).1) F
  have h₂ := A.mass_limit hl hz hs hf hw (o:=right) (fun i => (A.generic i).2.1) F
  have h₃ := A.mass_limit (hk.add hl) hz hs hf hw (o:=total) (fun i => (A.generic i).2.2) F
  have h₄ := A.part_limit hk hz hs hf hw ho hj (o:=left) hm (fun i => (A.generic i).1) F
  refine le_of_tendsto_of_tendsto' (h₃.add (h₄.const_mul l))
    ((h₁.const_mul (1/p)).add (h₂.const_mul (1/q))) (fun i => ?_)
  have he := A.part_le hk hz hs hw h₀ ho.measurableSet hj (o:=left) F i (A.generic i).1
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hn)).trans
    (by_segments hp hk hl ho hn hs (j:=0) rfl (A.generic i) m F w hw h₀)

open Area

theorem local_limit (hp : ProjectionInequality p q l 0 K L O)
    (hk : Window K) (hl : Window L) (ho : IsOpen O) (hn : 0 ≤ l) (hs : 1 < s)
    (hz : Window Z) (hf : ∀ u : X, u ≠ 0 → ContDiffAt ℝ ∞ (ht Z) u)
    (hj : MeasurableSet J) (hm : ∀ y z, z ∈ Z → y+(s-1) • z ∈ J → y ∈ O)
    {σ : Measure X} [IsFiniteMeasure σ]
    (hK : marginal (K+scale s left • Z) ≪ σ)
    (hL : marginal (L+scale s right • Z) ≪ σ)
    (hS : marginal (K+L+scale s total • Z) ≪ σ) :
    ∀ᵐ u ∂σ, Compare s p q l 0 J (fiber σ (K+scale s left • Z) u)
      (fiber σ (L+scale s right • Z) u) (fiber σ (K+L+scale s total • Z) u) := by
  apply local_all (fun _ u => translate s (Face.point Z u)) _ _ _ _
    (hk.add (hz.smul (scale_pos hs left))) (hl.add (hz.smul (scale_pos hs right)))
    ((hk.add hl).add (hz.smul (scale_pos hs total))) hj hK hL hS
  · exact fun _ F => (translate_param s F).comp (Face.point_cont hz.toSolid hf)
  · exact fun m _ => translate_cont s _ m
  · exact fun m _ => translate_onto s _ m
  exact fun _ F => A.integrated hp hk hl ho hn hs hz
    (fun u hu => (hf u hu).differentiableAt (by simp)) hj hm F

end Approximation

end Label

end Paper
end
