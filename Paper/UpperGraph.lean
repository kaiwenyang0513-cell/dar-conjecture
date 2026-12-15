module

public import Paper.FiberVolume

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

namespace Frame
variable {F : Frame X Y} {e : X}

/-! ## The positive-normal Jacobian on the upper graph

Cutting by the vertical segment [0,t e] removes exactly the top t
units of each vertical interval, truncated at its length. The two
expressions for this first variation give the integrated Jacobian.
-/

def cosine (e u : X) := max 0 ⟪u,e⟫

def segment (e : X) : Test X where
  val u _ := cosine e u
  cont := continuous_const.max ((continuous_subtype_val.comp continuous_fst).inner continuous_const)
  convex _ _ := convexOn_const _ convex_univ
  sign _ _ := Or.inr (fun _ => rfl)

section geometry
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem all_heights (hd : Window D) (x : X) :
    x ∈ D ↔ ∀ u, ‖u‖ = 1 → ⟪u,x⟫ ≤ ht D u := by
  have he := (segment (0:X)).body hd
  exact ⟨fun hx u _ => hd.le u hx,fun h => he.subset
    (fun u => h _ (mem_sphere_zero_iff_norm.mp u.property))⟩

omit [FiniteDimensional ℝ X] in
theorem max_move (x e u : X) {t : ℝ} (ht : 0 ≤ t) :
    ⟪u,x⟫ + t*cosine e u = max ⟪u,x⟫ ⟪u,x+t • e⟫ := by
  rw [cosine,mul_max_of_nonneg _ _ ht,mul_zero,inner_add_right,real_inner_smul_right,
    add_max,add_zero]

theorem segment_cut [Nontrivial X] (hd : Window D) (e : X) {t : ℝ} (ht : 0 ≤ t) :
    ((segment e).cut hd).perturb t = trimmed D e t := by
  ext x
  rw [Test.cut_iff,mem_trimmed,all_heights hd,all_heights hd]
  simp only [segment,max_move x e _ ht,max_le_iff,forall_and]

end geometry

variable [Nontrivial X]

/-- The Jacobian is zero on the lower graph. The proof already accounts
for the projection rim in the almost-everywhere limit of the slab. -/
theorem Normal.upper (he : F.Normal e) (hr : mY+1 = d) (hd : Window D)
    {a : Y → ℝ} (ha : Continuous a) :
    surface volume D (fun u x => a (F.proj x) * cosine e u) = ∫ y in F.proj '' D, a y := by
  have hf : Continuous (fun x => a (F.proj x)) := ha.comp F.proj.continuous_of_finiteDimensional
  refine tendsto_nhds_unique_of_eventuallyEq ((segment e).variation volume hd hf)
    (he.slab_limit hr hd ha) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [segment_cut hd e (le_of_lt ht)]

theorem continuous_integrable (N : Normals μ D (ballRef X)) {f : X → X → ℝ}
    (hc : Continuous (Function.uncurry f)) : BoundaryInt N f := by
  obtain ⟨H,hH⟩ := ((isCompact_sphere (0:X) 1).prod N.base.compact).exists_bound_of_continuousOn
    hc.continuousOn
  refine boundary_int_of_bound N (C:=H)
    ((hc.measurable.comp (N.meas.prodMk (measurable_project N.base))).aemeasurable) ?_
  exact Eventually.of_forall fun x =>
    hH (_,_) ⟨mem_sphere_zero_iff_norm.mpr (dir_unit N x),project_mem N.base x⟩

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ Y] [InnerProductSpace ℝ Y] in
theorem cutoff_volume {V B : Set Y} (hv : IsCompact V) (hB : IsOpen B) {χ : ℕ → Y → ℝ}
    (hc : ∀ n, Continuous (χ n)) (hb : ∀ n x, χ n x ∈ Icc (0:ℝ) 1)
    (hz : ∀ n x, x ∉ B → χ n x = 0) (ho : ∀ x ∈ B, ∀ᶠ n in atTop, χ n x = 1)
    {a : Y → ℝ} (ha : Continuous a) (ν : Measure Y) [IsLocallyFiniteMeasure ν] :
    Tendsto (fun n => ∫ y in V, χ n y * a y ∂ν) atTop (𝓝 (∫ y in V ∩ B, a y ∂ν)) := by
  rw [← setIntegral_indicator hB.measurableSet]
  apply tendsto_integral_of_dominated_convergence (fun y => ‖a y‖)
  · exact fun n => ((hc n).mul ha).aestronglyMeasurable
  · exact ha.norm.continuousOn.integrableOn_compact hv
  · intro n
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (hb n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n x).2
  filter_upwards with x
  apply EventuallyEq.tendsto
  by_cases hx : x ∈ B
  · filter_upwards [ho x hx] with n hn
    rw [hn,one_mul,indicator_of_mem hx]
  exact Eventually.of_forall fun n => by simp only [hz n x hx,zero_mul,indicator_of_notMem hx]

theorem Normal.upper_local (he : F.Normal e) (hr : mY+1 = d) (hd : Window D)
    {a : Y → ℝ} (ha : Continuous a) (hp : ∀ y, 0 ≤ a y)
    {O : Set X} {B : Set Y} (hO : MeasurableSet O) (hB : IsOpen B)
    (hlift : ∀ x ∈ D, F.proj x ∈ B → x ∈ O) :
    (∫ y in (F.proj '' D) ∩ B, a y) ≤
      surface volume D (fun u => O.indicator (fun x => a (F.proj x) * cosine e u)) := by
  obtain ⟨χ,hc,hb,hz,h₁⟩ := cutoffs hB
  apply le_of_tendsto' (cutoff_volume (F.window hd).compact hB hc hb hz h₁ ha volume)
  intro n
  have hh : Continuous (fun y => χ n y * a y) := (hc n).mul ha
  rw [← he.upper hr hd hh]
  have hcont {g : Y → ℝ} (hg : Continuous g) :
      Continuous (Function.uncurry (fun u x => g (F.proj x) * cosine e u)) :=
    (hg.comp (F.proj.continuous_of_finiteDimensional.comp continuous_snd)).mul
      (continuous_const.max (continuous_fst.inner continuous_const))
  refine surface_mono hd (continuous_integrable _ (hcont hh))
    (restricted_integrable _ (continuous_integrable _ (hcont ha)) hO) ?_
  intro u _ x hx
  by_cases ho : x ∈ O
  · rw [indicator_of_mem ho]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hp _) (hb n _).2)
      (le_max_left _ _)
  rw [indicator_of_notMem ho,hz n _ (mt (hlift x hx) ho),zero_mul,zero_mul]

end Frame

end Paper
end
