module

public import Paper.Readings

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

open Area Side
variable {E : Frame X Y} {Z O : Set X} {p q l : ℝ} {w : X → ℝ}

/-! ## The projected records before adding any segments -/

variable [Nontrivial Y] {σ : Measure Y} [IsFiniteMeasure σ] {u : Y}

def conditional (σ : Measure Y) (E : Frame X Y) (D : Set X) (w g : X → ℝ) (u : Y) :=
  ∫ y, observe E D 0 w g (u,y) ∂fiber σ (E.proj '' D) u

theorem zero_integrable (hd : Window D) (h : E.Lifts D) (hw : Continuous w) (ho : MeasurableSet O)
    (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) :
    Integrable (observe E D 0 w (charge s j o F O)) (law (E.proj '' D)) := by
  have he : Window (E.observed D 0) := by rw [E.observed_zero];exact E.window hd
  have hi := charge_integrable hd (show IsCompact (0:Set X) from isCompact_singleton)
    he (h.identifies hd) hw ho s j o F
  rwa [E.observed_zero] at hi

theorem reading_zero (hd : Window D) (h : E.Lifts D) (hw : Continuous w) (ho : MeasurableSet O)
    (hσ : marginal (E.proj '' D) ≪ σ) (s : ℝ) (j : ℕ) (o : Side) (F : Family X m) :
    Integrable (conditional σ E D w (charge s j o F O)) σ ∧
    (∫ u, conditional σ E D w (charge s j o F O) u ∂σ) = measured E s j o F O D 0 w := by
  have hi := zero_integrable hd h hw ho s j o F
  exact ⟨integrable_fiber hσ hi,(integral_fiber hσ hi).trans (zero_measured _ _ _ _ _ _ _ _).symm⟩

omit [MeasurableSpace X] [BorelSpace X] [IsFiniteMeasure σ] in
theorem conditional_eq (hd : Window D) (hu : ‖u‖ = 1) (w : X → ℝ)
    (hy : ∀ᵐ y ∂fiber σ (E.proj '' D) u, y ∈ face (E.proj '' D) u)
    {F : Family X m} {G : Family Y m} {o : Side} {O' : Set Y} (ho : MeasurableSet O')
    (hm : ∀ x ∈ face D (E.emb u), E.proj x ∈ O' ↔ x ∈ O)
    (hv : ∀ x ∈ face D (E.emb u), value s o G (E.proj x) = value s o F x) :
    conditional σ E D w (charge s j o F O) u =
      w (E.emb u) * score s j o G O' (fiber σ (E.proj '' D) u) := by
  rw [conditional,score,← integral_indicator ho,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy] with y hy
  have ht := Gauge.boundary (E.window hd).toSolid hy (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  obtain ⟨hx,he⟩ := E.record_zero_spec (E.window hd).compact ht
  have hh := E.lift_face (u:=u) hx (by rw [he];exact hy)
  have h₁ := hm _ hh
  have h₂ := hv _ hh
  rw [he] at h₁ h₂
  simp only [observe,charge]
  by_cases h' : y ∈ O'
  · rw [indicator_of_mem (h₁.mp h'),indicator_of_mem h',h₂]
  rw [indicator_of_notMem (mt h₁.mpr h'),indicator_of_notMem h']

omit [MeasurableSpace X] [BorelSpace X] in
theorem initial_ae (h : E.Lifts (K+L)) (hk : Window K) (hl : Window L) (ho : IsOpen O)
    (hs : 1 < s) (hp : ProjectionInequality p q l j (E.proj '' K) (E.proj '' L) (E.good K O))
    (hK : marginal (E.proj '' K) ≪ σ) (hL : marginal (E.proj '' L) ≪ σ)
    (hS : marginal (E.proj '' (K+L)) ≪ σ) (hu : ∀ᵐ u ∂σ, ‖u‖ = 1)
    (F : Family X m) (hw : ∀ x, 0 ≤ w x) :
    ∀ᵐ u ∂σ, conditional σ E (K+L) w (charge s j total F univ) u +
        l * conditional σ E K w (charge s j left F O) u ≤
      1/p * conditional σ E K w (charge s j left F univ) u +
        1/q * conditional σ E L w (charge s j right F univ) u := by
  have h₀ := (E.good_open hk.compact ho).measurableSet
  have hh := weighted_of_projection hp hs
  rw [← image_add] at hh
  have hs' := hk.add hl
  have hi := hh.local (E.window hk) (E.window hl) (E.window hs') h₀ hK hL hS
  filter_upwards [hu,hi,on_face (E.window hk) hK,on_face (E.window hl) hL,on_face (E.window hs') hS]
    with u he hc h₁ h₂ h₃
  obtain ⟨G,hg₁,hg₂,hg₃⟩ := lift_labels (s:=s) h hk hl F he
  have h₄ (x : X) := lift_mark (x:=x) (h.summands hk.toSolid hl.toSolid).1 O he
  rw [conditional_eq (O:=univ) hs' he w h₃ MeasurableSet.univ (fun _ _ => iff_of_true trivial trivial) hg₃,
    conditional_eq hk he w h₁ h₀ h₄ hg₁,
    conditional_eq (O:=univ) hk he w h₁ MeasurableSet.univ (fun _ _ => iff_of_true trivial trivial) hg₁,
    conditional_eq (O:=univ) hl he w h₂ MeasurableSet.univ (fun _ _ => iff_of_true trivial trivial) hg₂]
  have ht := mul_le_mul_of_nonneg_left (hc m G) (hw (E.emb u))
  linarith only [ht]

end Label

end Paper
end
