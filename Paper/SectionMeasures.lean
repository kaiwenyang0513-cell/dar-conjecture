module

public import Paper.HessianCoordinates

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The matrix measures evaluated on Borel sets of bounded slopes

We use ordinary matrix entries for signed integrals. The reference
measure in degree zero is defined on the whole slope space. -/

def measure (D : Set X) : Measure Y := (volume.restrict (H.base D)).map (H.grad D)

def density (D : Set X) (p : ℕ) (x : Y) := lift p (Coef.mat b (H.hess D x))

def sectionMatrix (D : Set X) (p : ℕ) (O : Set Y) : Matrix (Idx I p) (Idx I p) ℝ :=
  Matrix.of fun i j => ∫ x in H.pull D O, H.density b D p x i j

theorem base_finite (hd : Solid D) : volume (H.base D) < ∞ :=
  (measure_mono interior_subset).trans_lt
    (hd.compact.image H.F.proj.continuous_of_finiteDimensional).measure_lt_top

theorem finite (hd : Solid D) : IsFiniteMeasure (H.measure D) := by
  have : IsFiniteMeasure (volume.restrict (H.base D)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact H.base_finite hd⟩
  unfold measure
  infer_instance

theorem apply (hd : Rounded D) (ho : MeasurableSet O) :
    H.measure D O = volume (H.pull D O) := by
  rw [measure,Measure.map_apply_of_aemeasurable
    ((H.grad_continuous hd).aemeasurable isOpen_interior.measurableSet) ho,
    Measure.restrict_apply' (show MeasurableSet (H.base D) from isOpen_interior.measurableSet),inter_comm,pull]

theorem locality (hk : Rounded K) (hl : Rounded L) (ho : MeasurableSet O)
    (he : ∀ w ∈ O, H.F.proj '' face K (H.direction w) = H.F.proj '' face L (H.direction w))
    (p : ℕ) : H.sectionMatrix b K p O = H.sectionMatrix b L p O := by
  ext i j
  simp only [sectionMatrix,Matrix.of_apply,← (H.pull_same hk hl he).1]
  apply integral_congr_ae
  filter_upwards [H.hessian_same hk hl ho he] with x hx
  rw [density,density,hx]

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem density_zero (D : Set X) (x : Y) (i j : Idx I 0) : H.density b D 0 x i j = 1 := by
  rw [density,Compound.entry,Matrix.det_isEmpty]

theorem zero (hd : Rounded D) (ho : MeasurableSet O) (i j : Idx I 0) :
    H.sectionMatrix b D 0 O i j = (H.measure D O).toReal := by
  simp only [sectionMatrix,of_apply,density_zero,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,apply H hd ho]

end Upper

end Sections
end Paper
end
