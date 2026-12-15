module

public import Paper.Projection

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

/-! ## Surface area comparison on each projected plane -/

variable [Nontrivial X] {p q l : ℝ} {j : ℕ} {O : Set X}

def Dominates (K D : Set X) (p : ℝ) : Prop :=
  ∀ a : X → ℝ, Continuous a → (∀ u, 0 ≤ a u) →
    p * surface volume D (fun u _ => a u) ≤ surface volume K (fun u _ => a u)

namespace Test
variable {a : X → ℝ}

def direction (a : X → ℝ) (ha : Continuous a) : Test X where
  val u _ := a u
  cont := ha.comp (continuous_subtype_val.comp continuous_fst)
  convex _ _ := convexOn_const _ convex_univ
  sign _ _ := Or.inr fun _ => rfl

def zeroTest (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Test X :=
  direction (fun _ => 0) continuous_const

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem zeroTest_nonneg : (zeroTest X).Nonneg := fun _ _ _ => le_rfl

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem root_test (ha : Continuous a) (hp : ∀ u, 0 ≤ a u) (j : ℕ) :
    ∃ f : Test X, f.Nonneg ∧ (∀ u x, f u x ^ (j+1) = a u) ∧ ∀ u x, f u x = f u 0 := by
  have hc : Continuous (fun u => root (j+1) (a u)) :=
    ha.rpow_const (fun _ => Or.inr (by positivity))
  exact ⟨direction _ hc,fun u _ _ => Real.rpow_nonneg (hp u) _,
    fun u _ => root_pow (Nat.succ_ne_zero j) (hp u),fun _ _ => rfl⟩

end Test

open Test

theorem surface_zero (μ : Measure X) [μ.IsAddHaarMeasure] (D : Set X) :
    surface μ D (fun _ _ => 0) = 0 := by
  unfold surface
  split
  · simp [boundary]
  rfl

theorem ProjectionInequality.dominance (h : ProjectionInequality p q l j K L O)
    (hk : Window K) (hp : 0 < p) (hq : 0 < q) (hl : 0 ≤ l) :
    Dominates K (K+L) p ∧ Dominates L (K+L) q := by
  constructor
  · intro a ha hpos
    obtain ⟨f,hf,he,he'⟩ := root_test ha hpos j
    have hs := h f (zeroTest X) f hf zeroTest_nonneg hf (by
      intro u _ x _ y _
      change f u (x+y) ≤ f u x + 0
      rw [add_zero,he' u (x+y),he' u x])
    have hx : 0 ≤ surface volume K (fun u => O.indicator (fun _ => a u)) :=
      surface_nonneg hk (fun u _ x _ => indicator_nonneg (fun _ _ => hpos u) x)
    simp only [he,zeroTest,direction,zero_pow (Nat.succ_ne_zero j),surface_zero,mul_zero,add_zero] at hs
    have hi := (le_add_of_nonneg_right (mul_nonneg hl hx)).trans hs
    rw [one_div,inv_mul_eq_div] at hi
    exact (le_div_iff₀' hp).mp hi
  intro a ha hpos
  obtain ⟨f,hf,he,he'⟩ := root_test ha hpos j
  have hs := h (zeroTest X) f f zeroTest_nonneg hf hf (by
    intro u _ x _ y _
    change f u (x+y) ≤ 0 + f u y
    rw [zero_add,he' u (x+y),he' u y])
  have hz : O.indicator (fun _ => (0:ℝ)) = (fun _ => 0) := by ext x;simp
  simp only [he,zeroTest,direction,zero_pow (Nat.succ_ne_zero j),hz,surface_zero,mul_zero,add_zero,
    zero_add,one_div,inv_mul_eq_div] at hs
  exact (le_div_iff₀' hq).mp hs

theorem ProjectionInequality.projected_dominance
    (h : ProjectionInequality p q l 0 K L O)
    (hk : Window K) (hl : Window L) (hp : 0 < p) (hq : 0 < q) (hl₀ : 0 ≤ l) (ho : IsOpen O)
    (E : Submodule ℝ X) [Nontrivial E] :
    let π := E.orthogonalProjectionOnto
    Dominates (π '' K) (π '' (K+L)) p ∧ Dominates (π '' L) (π '' (K+L)) q := by
  let F := Frame.onto E
  have hr : Module.finrank ℝ E + (d - Module.finrank ℝ E) = d :=
    Nat.add_sub_of_le E.finrank_le
  have hd := (h.all hk hl hl₀ ho _ F hr).dominance (F.window hk) hp hq hl₀
  rw [← image_add] at hd
  exact hd

end Paper
end
