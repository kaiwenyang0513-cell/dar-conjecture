module

public import Paper.RecordLimit
public import Paper.Translate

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

/-! ## The same reference measure for all segment sums -/

def dir (hd : Window D) := (unitNormals volume hd).dir
def rayTest (hd : Window D) (f : X → X → ℝ) :=
  D.indicator (liftTest (unitNormals volume hd) f)

theorem regular (hd : Window D) :
    ∀ᵐ y, Regular D (project D y) (dir hd y) := by
  let N := unitNormals volume hd
  filter_upwards [N.normal] with y hy
  exact ⟨⟨project_mem hd y,(hy _ (N.unit y)).mpr rfl⟩,dir_unit N y,
    fun v hv h => (hy v ((ball_height v).trans hv)).mp h.2⟩

theorem ray_integral (hd : Window D) (f : X → X → ℝ) :
    (∫ y, rayTest hd f y) = surface volume D f := by
  rw [rayTest,integral_indicator hd.compact.measurableSet,surface_eq (unitNormals volume hd)]
  rfl

theorem ray_meas (hd : Window D) {f : X → X → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (rayTest hd f) :=
  ((jac_meas (unitNormals volume hd)).mul (hf.comp (Area.point_meas hd))).indicator
    hd.compact.measurableSet

def sample (hd : Window D) (a : ℝ) (w g : X → ℝ) (i : ℕ) :=
  rayTest (A.windows hd a i) (fun u x => w u * g (A.locate D a i x))

theorem measured_eq (hd : Window D) (hs : 1 < s) (hw : Continuous w) (ho : MeasurableSet O)
    (F : Family X m) (i : ℕ) (hi : (Frame.fullSpace X).Generic D (scale s o) (A.v i)) :
    measured (Frame.fullSpace X) s 0 o F O D (A.body i) w =
      ∫ y, A.sample hd (scale s o) w (charge s 0 o F O) i y := by
  have hm := observe_meas hd.compact ((poly_rep _).compact.smul _)
    (hi.identifies hd (scale_pos hs o)) hw (charge_meas s 0 o F ho)
  rw [measured,body,test_integral ((Frame.fullSpace X).observed_shape hd _ _) hm,
    full_observed,sample,ray_integral]
  rfl

theorem sample_meas (hd : Window D) (ha : 0 < a) (hw : Continuous w) (hg : Measurable g)
    (i : ℕ) (hi : (Frame.fullSpace X).Generic D a (A.v i)) :
    Measurable (A.sample hd a w g i) :=
  ray_meas _ (observe_meas hd.compact ((poly_rep (A.v i)).compact.smul _)
    (hi.identifies hd ha) hw hg)

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem charge_nonneg (hs : 1 < s) (o : Side) (F : Family X m) (O : Set X) (z : X) :
    0 ≤ charge s 0 o F O z :=
  indicator_nonneg (fun _ _ => (mul_pos (base_pos hs _ _) (value_pos _ _ _ _)).le) _

theorem sample_nonneg (hd : Window D) (a : ℝ) (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, 0 ≤ g x)
    (i : ℕ) (y : X) : 0 ≤ A.sample hd a w g i y :=
  indicator_nonneg (fun _ _ => mul_nonneg (jac_nonneg _ _) (mul_nonneg (hw _) (hg _))) _

end Approximation

end Label

end Paper
end
