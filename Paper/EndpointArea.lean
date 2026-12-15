module

public import Paper.StrictMargin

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

namespace Growth
open Scalar Real
variable {s a b c p q L₁ A B C J δ γ t : ℝ} {n l : ℕ}

/-! ## A constant test at the positive endpoint of a line projection -/

open Area CutFamily Paper.Frame

theorem zero_volume [Subsingleton X] :
    volume.real (univ : Set X) = 1 := by
  let b := stdOrthonormalBasis ℝ X
  have h := (PiLp.volume_preserving_ofLp _).comp b.measurePreserving_repr
  have he := h.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  have ht' : (univ : Set (Fin d → ℝ)) = univ.pi (fun _ => univ) := by ext; simp
  rw [preimage_univ,ht',volume_pi_pi] at he
  have ht : IsEmpty (Fin d) := by rw [Module.finrank_zero_of_subsingleton];infer_instance
  rw [measureReal_def,he,Finset.univ_eq_empty,Finset.prod_empty,ENNReal.toReal_one]

def topWeight (u : ℝ) := cosine 1 u

theorem top_cont : Continuous topWeight := continuous_const.max (continuous_id.inner continuous_const)

variable {S O : Set ℝ}

theorem one_endpoint (hs : Window S) (a : ℝ) :
    surface volume S (fun u _ => topWeight u*a) = a := by
  let F := Frame.onto (⊥ : Submodule ℝ ℝ)
  have h : F.Normal 1 := ⟨norm_one,Subsingleton.elim _ _⟩
  have hr : Module.finrank ℝ (⊥ : Submodule ℝ ℝ)+1 = Module.finrank ℝ ℝ := by
    rw [Module.finrank_zero_of_subsingleton,Module.finrank_self]
  have hi : F.proj '' S = univ := Subsingleton.eq_univ_of_nonempty (hs.ne.image _)
  have he := h.upper hr hs (continuous_const (y:=a))
  rw [hi,setIntegral_const,zero_volume,one_smul] at he
  simpa only [topWeight,mul_comm a] using he

theorem marked_endpoint (hs : Window S) (ho : MeasurableSet O) (hm : face S 1 ⊆ O) (a : ℝ) :
    surface volume S (fun u => O.indicator (fun _ => topWeight u*a)) = a := by
  have h₁ : Measurable (Function.uncurry (fun u : ℝ => fun _ : ℝ => topWeight u*a)) :=
    (top_cont.measurable.comp measurable_fst).mul_const a
  have h₂ : Measurable (Function.uncurry (fun u : ℝ => O.indicator (fun _ => topWeight u*a))) := by
    have he : Function.uncurry (fun u : ℝ => O.indicator (fun _ => topWeight u*a)) =
        (Prod.snd ⁻¹' O).indicator (Function.uncurry (fun u : ℝ => fun _ : ℝ => topWeight u*a)) := by
      ext p
      by_cases h : p.2 ∈ O <;> simp [Function.uncurry,h]
    rw [he]
    exact h₁.indicator (measurable_snd ho)
  refine Eq.trans ?_ (one_endpoint hs a)
  rw [← Area.integral hs h₁,← Area.integral hs h₂]
  apply integral_congr_ae
  filter_upwards [supported hs] with p hp
  rcases p with ⟨u,x⟩
  change ‖u‖ = 1 ∧ x ∈ face S u at hp
  rw [Real.norm_eq_abs,abs_eq zero_le_one] at hp
  change O.indicator (fun _ => topWeight u*a) x = topWeight u*a
  rcases hp with ⟨rfl|rfl,hx⟩
  · rw [indicator_of_mem (hm hx)]
  by_cases hx' : x ∈ O
  · rw [indicator_of_mem hx']
  simp [hx',topWeight,cosine]

end Growth

end Paper
end
