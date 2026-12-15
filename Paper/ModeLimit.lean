module

public import Paper.Band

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

open ConvexVol.Radial Metric
namespace CutFamily
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]

/-! ## Two dominated-convergence arguments for the moving shell -/

variable {A : CutFamily X ι} {M C R : ℝ} {a : X → ℝ} {Φ : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} {x w : X}

/-- Cone-coordinate integral on the boundary. The first argument of
the test is the unit normal, the second is its actual position. -/
def boundary (N : Normals μ D (ballRef X)) (f : X → X → ℝ) :=
  ∫ y in D, ((d:ℝ) / ht D (N.dir y)) * f (N.dir y) (project D y) ∂μ

def Primitive (Φ : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ {R h r : ℝ}, 0 < R → 0 < h → |r| ≤ h*R →
    (∫ s in Ioc (-R) R, Φ s (r-h*s)) = h⁻¹*g r

theorem change_value : Primitive change id := by
  intro R h r hR hh hr
  rw [change_integral hR hh hr,inv_mul_eq_div,id_eq]

theorem power_value {j : ℕ} (hj : 0 < j) :
    Primitive (power j) (fun r => (max 0 r)^(j+1)/((j:ℝ)+1)) :=
  fun hR hh hr => power_integral hR hh hr hj

variable [Nontrivial X]

/-- A bounded Borel density may have a prescribed trace only on the
side of the boundary where the volume change is recorded. -/
def RayTrace (A : CutFamily X ι) (a : X → ℝ) (Φ : ℝ → ℝ → ℝ) (f : X → X → ℝ) :=
  ∀ x w, A.Regular (project A.body x) w → ∀ s : ℝ,
    A.speed (project A.body x) - ht A.body w/d*s ≠ 0 →
    Tendsto (fun T => A.rayFn a Φ T x s) atTop (𝓝 (f w (project A.body x) *
      Φ s (A.speed (project A.body x) - ht A.body w/d*s)))

variable {H : ℝ} {f : X → X → ℝ}

theorem Envelope.single (h : Envelope A M C R) (ha : Measurable a)
    (hH : ∀ y ∈ (2:ℝ) • A.body, ‖a y‖ ≤ H) (tr : A.RayTrace a Φ f)
    (hm : Mode Φ) (hv : Primitive Φ g) (hx : A.Regular (project A.body x) w) :
    Tendsto (fun T => ∫ s in Ioc (-(2*R)) (2*R), A.rayFn a Φ T x s) atTop
      (𝓝 (((d:ℝ)/ht A.body w)*(f w (project A.body x)*g (A.speed (project A.body x))))) := by
  have hn : (0:ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hp := ht_pos h.base (norm_pos_iff.mp (zero_lt_one.trans_eq hx.2.1.symm))
  have hR := h.length
  have hr : 0 < 2*R := by positivity
  have hw := div_pos hp hn
  have hh := (h.speed_bound hx).trans
    (mul_le_mul_of_nonneg_left (show R ≤ 2*R by linarith) hw.le)
  have he := hv hr hw hh
  rw [inv_div] at he
  obtain ⟨B,_,hb⟩ := hm.bounded M h.positive
  rw [mul_left_comm,← he,← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => H*B)
  · exact Eventually.of_forall fun T =>
      ((ray_meas h.base ha hm T).comp
        (measurable_const (a:=x) |>.prodMk measurable_id)).aestronglyMeasurable
  · exact (eventually_ge_atTop _).mono fun T ht => h.ray_bound ht hb hH x
  · exact integrable_const _
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ A.speed (project A.body x)/(ht A.body w/d) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [ae_restrict_of_ae hne] with s hs
  have hne' : A.speed (project A.body x)-ht A.body w/d*s ≠ 0 :=
    sub_ne_zero.mpr (fun he => hs ((eq_div_iff hw.ne').mpr ((mul_comm _ _).trans he.symm)))
  exact tr x w hx s hne'

theorem trace_limit (N : Normals μ A.body (ballRef X)) (ha : Measurable a)
    (hH : ∀ y ∈ (2:ℝ) • A.body, ‖a y‖ ≤ H) (tr : A.RayTrace a Φ f)
    (hm : Mode Φ) (hv : Primitive Φ g) :
    Tendsto (fun T => T * ∫ y in (2:ℝ) • A.body, A.point a Φ T y ∂μ) atTop
      (𝓝 (boundary N (fun w x => f w x*g (A.speed x)))) := by
  obtain ⟨M,C,R,h⟩ := envelope N.base
  obtain ⟨B,_,hb⟩ := hm.bounded M h.positive
  let J := Ioc (-(2*R)) (2*R)
  let := isFiniteMeasure_restrict.mpr (N.base.compact.measure_lt_top (μ:=μ)).ne
  refine Tendsto.congr' (f₁:=fun T => ∫ x in A.body, (∫ s in J, A.rayFn a Φ T x s) ∂μ)
    (((eventually_ge_atTop C).and (eventually_ge_atTop (2*R))).mono
      (fun T ht => (h.formula μ ht.1 ht.2 ha hH hm).symm)) ?_
  unfold boundary
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => H*B*(volume.restrict J).real univ)
  · exact Eventually.of_forall fun T =>
      (ray_meas h.base ha hm T).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (2*R)] with T ht
    exact Eventually.of_forall fun x =>
      norm_integral_le_of_norm_le_const (h.ray_bound ht hb hH x)
  · exact integrable_const _
  filter_upwards [ae_restrict_of_ae (regular_ae N)] with x hx
  exact h.single ha hH tr hm hv hx

theorem mode_limit (N : Normals μ A.body (ballRef X)) (ha : Continuous a)
    (hm : Mode Φ) (hv : Primitive Φ g) :
    Tendsto (fun T => T * ∫ y in (2:ℝ) • A.body, A.point a Φ T y ∂μ) atTop
      (𝓝 (boundary N (fun _ x => a x*g (A.speed x)))) := by
  obtain ⟨H,hH⟩ := (N.base.compact.smul (2:ℝ)).exists_bound_of_continuousOn ha.continuousOn
  apply trace_limit (f:=fun _ => a) N ha.measurable hH _ hm hv
  intro x w hx s hne
  have hi : Tendsto (fun T => inward d T s • project A.body x) atTop (𝓝 (project A.body x)) := by
    simpa only [one_smul] using (inward_tendsto d s).smul_const (project A.body x)
  exact ((ha.tendsto _).comp hi).mul
    ((hm.cont _ _ hne).tendsto.comp (hx.inward_limit N.base s))

end CutFamily

end Paper
end
