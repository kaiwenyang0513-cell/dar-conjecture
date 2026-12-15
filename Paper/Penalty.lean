module

public import Paper.LiftTests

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

namespace Test

/-! ## The convex positive parts of the three residuals -/

variable [Nontrivial X] {t : ℝ} {f g h : Test X}

section geometry
omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] [Nontrivial X] in
theorem residual_value {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    (A : CutFamily X ι) (ht : 0 < t) (x : X) :
    A.residual t x = t * A.gap t⁻¹ x := by
  rw [A.gap_eq (inv_pos.mpr ht),inv_inv,mul_inv_cancel_left₀ ht.ne']

def penalty (f : Test X) (hd : Window D) (ht : 0 < t) : Profile X where
  val x := max 0 ((f.cut hd).residual t x)
  nonneg _ := le_max_left _ _
  cont := continuous_const.max ((f.cut hd).residual_cont t)
  convex := by
    have h : ConvexOn ℝ univ ((f.cut hd).residual t) := by
      have he : (f.cut hd).residual t = (fun x => t • (f.cut hd).gap t⁻¹ x) :=
        funext (residual_value _ ht)
      rw [he]
      exact ((f.cut hd).gap_convex t⁻¹).smul ht.le
    exact (convexOn_const (0:ℝ) convex_univ).sup h

theorem penalty_eq (f : Test X) (hd : Window D) (ht : 0 < t) (x : X) :
    f.penalty hd ht x = max 0 ((f.cut hd).residual t x) := rfl

theorem Compatible.penalty (h₀ : Compatible K L f g h) (hk : Window K) (hl : Window L)
    (ht : 0 < t) (x : X) (hx : x ∈ K) (y : X) (hy : y ∈ L) :
    h.penalty (hk.add hl) ht (x+y) ≤ f.penalty hk ht x + g.penalty hl ht y := by
  have hpos := add_nonneg ((f.penalty hk ht).nonneg x) ((g.penalty hl ht).nonneg y)
  rw [penalty_eq]
  refine max_le hpos ?_
  rw [penalty_eq,penalty_eq,residual_value _ ht]
  refine le_trans ?_ (add_le_add (le_max_right 0 _) (le_max_right 0 _))
  rw [residual_value _ ht,residual_value _ ht,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht.le
  obtain ⟨u,he⟩ := (h.cut (hk.add hl)).hit t⁻¹ (x+y)
  rw [he]
  have hb := (f.cut hk).below t⁻¹ x u
  have hc := (g.cut hl).below t⁻¹ y u
  refine le_trans ?_ (add_le_add hb hc)
  have ha := h₀ _ (mem_sphere_zero_iff_norm.mp u.property) x hx y hy
  simp only [cut,slack,height_sum hk.toSolid hl.toSolid,inner_add_right]
  linarith

end geometry

def fullRate (μ : Measure X) (f : Test X) (hd : Window D) (j : ℕ) (t : ℝ) :=
  ((j:ℝ)+1)/t^(j+1) * ∫ x in D, (max 0 ((f.cut hd).residual t x))^j ∂μ

def partRate (μ : Measure X) (f : Test X) (hd : Window D) (j : ℕ) (O : Set X) (t : ℝ) :=
  ((j:ℝ)+1)/t^(j+1) * ∫ x in D ∩ O, (max 0 ((f.cut hd).residual t x))^j ∂μ

variable {j : ℕ}

theorem full_limit (μ : Measure X) [μ.IsAddHaarMeasure] (hf : f.Nonneg)
    (hd : Window D) (hj : 0 < j) :
    Tendsto (f.fullRate μ hd j) (𝓝[>] 0) (𝓝 (surface μ D (fun u x => f u x ^ (j+1)))) := by
  let N := unitNormals μ (f.base hd)
  have he := CutFamily.layer N (continuous_const (y:=(1:ℝ))) hj
  simp only [mul_one,one_mul] at he
  rw [← surface_eq N,f.speed_eq μ hd (fun _ _ r => (max 0 r)^(j+1)),f.body] at he
  have hh : surface μ D (fun u x => (max 0 (f u x))^(j+1)) =
      surface μ D (fun u x => f u x ^ (j+1)) :=
    surface_congr hd (fun u hu x _ => by rw [max_eq_right (hf _ hu x)])
  rw [hh] at he
  exact he

theorem part_lower (μ : Measure X) [μ.IsAddHaarMeasure] (hf : f.Nonneg)
    (hd : Window D) (hj : 0 < j) {O : Set X} (ho : IsOpen O) :
    surface μ D (fun u => O.indicator (fun x => f u x ^ (j+1))) ≤
      liminf (f.partRate μ hd j O) (𝓝[>] 0) := by
  let N := unitNormals μ (f.base hd)
  have he := open_layer N ho (continuous_const (y:=(1:ℝ))) (fun _ => zero_le_one) hj
  have hh : boundary N (fun _ => O.indicator (fun x => (max 0 ((f.cut hd).speed x))^(j+1))) =
      surface μ D (fun u => O.indicator (fun x => f u x ^ (j+1))) := by
    trans surface μ (f.cut hd).body (fun u => O.indicator (fun x => f u x ^ (j+1)))
    · rw [surface_eq N]
      apply boundary_congr
      filter_upwards [regular_ae N] with x hx
      by_cases h : project (f.cut hd).body x ∈ O
      · rw [indicator_of_mem h,indicator_of_mem h,f.speed hd hx,max_eq_right (hf _ hx.2.1 _)]
      rw [indicator_of_notMem h,indicator_of_notMem h]
    rw [body]
  simp only [one_mul,hh] at he
  unfold partRate
  unfold layerRate at he
  simpa only [body,mul_one] using he

omit [μ.IsAddHaarMeasure] [BorelSpace X] [FiniteDimensional ℝ X] [Nontrivial X] in
theorem part_nonneg (μ : Measure X) (f : Test X) (hd : Window D) (j : ℕ) (O : Set X)
    {t : ℝ} (ht : 0 < t) : 0 ≤ f.partRate μ hd j O t :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => pow_nonneg (le_max_left _ _) _)

end Test

end Paper
end
