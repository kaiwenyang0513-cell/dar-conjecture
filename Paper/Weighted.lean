module

public import Paper.Score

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

/-! ## Localizing the comparison at almost every normal -/

open Area Side
variable {p q l : ℝ} {O S : Set X} {σ : Measure X} [IsFiniteMeasure σ]
variable [Nontrivial X]

def bulk (s : ℝ) (j : ℕ) (o : Side) (A : X → Family X m) (O D : Set X) (w : X → ℝ) :=
  surface volume D (fun u => O.indicator (fun x => w u * (base s j o * value s o (A u) x)))

def Integrated (s p q l : ℝ) (j : ℕ) (K L S O : Set X) (A : X → Family X m) :=
  ∀ w : X → ℝ, Continuous w → (∀ u, 0 ≤ w u) →
    bulk s j total A univ S w + l * bulk s j left A O K w ≤
    1/p * bulk s j left A univ K w + 1/q * bulk s j right A univ L w

def Weighted (s p q l : ℝ) (j : ℕ) (K L S O : Set X) :=
  ∀ m : ℕ, ∀ F : Family X m, Integrated s p q l j K L S O (fun _ => F)

theorem weighted_of_projection (h : ProjectionInequality p q l j K L O) (hs : 1 < s) :
    Weighted s p q l j K L (K+L) O := by
  intro m F w hc hn
  simpa only [bulk,indicator_univ] using projected h hs F hc hn

omit [Nontrivial X] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
  [IsFiniteMeasure σ] in
theorem combine {f g : X → ℝ} (hf : Integrable f σ) (hg : Integrable g σ)
    {w : X → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    (∫ x, w x * (a*f x + b*g x) ∂σ) =
      a*(∫ x, w x*f x ∂σ) + b*(∫ x, w x*g x ∂σ) := by
  have hn : ∀ᵐ x ∂σ, ‖w x‖ ≤ 1 := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2
  have hh (x) : w x * (a*f x + b*g x) = a*(w x*f x) + b*(w x*g x) := by ring
  simp_rw [hh]
  rw [integral_add ((hf.bdd_mul hw.aestronglyMeasurable hn).const_mul _)
    ((hg.bdd_mul hw.aestronglyMeasurable hn).const_mul _),integral_const_mul,integral_const_mul]

theorem Integrated.single {A : X → Family X m} (h : Integrated s p q l j K L S O A)
    (hk : Window K) (hl : Window L) (hs : Window S) (ho : MeasurableSet O)
    (hK : marginal K ≪ σ) (hL : marginal L ≪ σ) (hS : marginal S ≪ σ) (hA : Continuous A) :
    ∀ᵐ u ∂σ, order s p q l j O (fiber σ K u) (fiber σ L u) (fiber σ S u) (A u) := by
  have h₁ := score_integrable hk hK MeasurableSet.univ s j left hA
  have h₂ := score_integrable hl hL MeasurableSet.univ s j right hA
  have h₃ := score_integrable hs hS MeasurableSet.univ s j total hA
  have h₄ := score_integrable hk hK ho s j left hA
  let f := fun u => 1 * score s j total (A u) univ (fiber σ S u) + l * score s j left (A u) O (fiber σ K u)
  let g := fun u => 1/p * score s j left (A u) univ (fiber σ K u) +
      1/q * score s j right (A u) univ (fiber σ L u)
  have hi : f ≤ᵐ[σ] g := by
    apply Area.localize ((h₃.const_mul _).add (h₄.const_mul _)) ((h₁.const_mul _).add (h₂.const_mul _))
    intro w hw hb
    simp only [Pi.add_apply]
    rw [combine h₃ h₄ hw.measurable hb,combine h₁ h₂ hw.measurable hb,one_mul,
      score_surface hs hS MeasurableSet.univ _ _ _ hA hw,
      score_surface hk hK ho _ _ _ hA hw,score_surface hk hK MeasurableSet.univ _ _ _ hA hw,
      score_surface hl hL MeasurableSet.univ _ _ _ hA hw]
    exact h w hw (fun u => (hb u).1)
  filter_upwards [hi] with u hu
  simpa only [f,g,one_mul,order] using hu

open TopologicalSpace

theorem local_all (R : ∀ m : ℕ, X → Family X m → Family X m)
    (h₀ : ∀ m F, Continuous (fun u => R m u F))
    (hc : ∀ m u, Continuous (R m u)) (hr : ∀ m u, Function.Surjective (R m u))
    (h : ∀ m F, Integrated s p q l j K L S O (fun u => R m u F))
    (hk : Window K) (hl : Window L) (hs : Window S) (ho : MeasurableSet O)
    (hK : marginal K ≪ σ) (hL : marginal L ≪ σ) (hS : marginal S ≪ σ) :
    ∀ᵐ u ∂σ, Compare s p q l j O (fiber σ K u) (fiber σ L u) (fiber σ S u) := by
  have hh : ∀ᵐ u ∂σ, ∀ (m n : ℕ), order s p q l j O (fiber σ K u) (fiber σ L u)
      (fiber σ S u) (R m u (denseSeq (Family X m) n)) :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun n =>
      (h m (denseSeq (Family X m) n)).single hk hl hs ho hK hL hS (h₀ _ _)
  filter_upwards [hh,on_face hk hK,on_face hl hL,on_face hs hS] with u hu hp hq ht
  intro m F
  have h₁ := score_cont hk.compact (hp.mono fun _ hx => hx.1) s j left m
  have h₂ := score_cont hl.compact (hq.mono fun _ hx => hx.1) s j right m
  have h₃ := score_cont hs.compact (ht.mono fun _ hx => hx.1) s j total m
  obtain ⟨G,rfl⟩ := hr m u F
  refine (denseRange_denseSeq (Family X m)).induction_on
    (p:=fun A => order s p q l j O (fiber σ K u) (fiber σ L u) (fiber σ S u) (R m u A)) G ?_ (hu m)
  exact isClosed_le (((h₃ univ).add (continuous_const.mul (h₁ O))).comp (hc m u))
    (((continuous_const.mul (h₁ univ)).add (continuous_const.mul (h₂ univ))).comp (hc m u))

theorem Weighted.local (h : Weighted s p q l j K L S O)
    (hk : Window K) (hl : Window L) (hs : Window S) (ho : MeasurableSet O)
    (hK : marginal K ≪ σ) (hL : marginal L ≪ σ) (hS : marginal S ≪ σ) :
    ∀ᵐ u ∂σ, Compare s p q l j O (fiber σ K u) (fiber σ L u) (fiber σ S u) := by
  exact local_all (fun _ _ => id) (fun _ _ => continuous_const) (fun _ _ => continuous_id)
    (fun _ _ => Function.surjective_id) h hk hl hs ho hK hL hS

end Label

end Paper
end
