module

public import Paper.TangentCenters
public import Paper.Frame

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

/-! ## Radius and center of the slice of an interior tangent ball -/

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem inside_tangent (hd : Solid D) (ha : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (hy : ‖y-(x-a • u)‖ ≤ a) : y ∈ D := by
  obtain ⟨hp,A,_,_,_,he⟩ := ha
  have hc := (Padded.center_support hd hp he hu hx).1
  rw [he]
  exact mem_add.mpr ⟨_,(scaled_ball hp _).mpr hy,_,hc,sub_add_cancel _ _⟩

theorem strict_tangent (hd : Solid D) (ha : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (hy : ‖y-(x-a • u)‖ < a) : y ∈ interior D := by
  refine interior_maximal (show ball (x-a • u) a ⊆ D from ?_) isOpen_ball ?_
  · exact fun z hz => inside_tangent hd ha hu hx
      (le_of_lt (by simpa [mem_ball,dist_eq_norm] using hz))
  · simpa [mem_ball,dist_eq_norm] using hy

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem disk_distance (F : Frame X Y) (hu : ‖u‖ = 1) (a : ℝ) (z : Y) :
    ‖F.emb (z-a • F.proj u)+a • u‖^2 = ‖z‖^2+a^2-(a*‖F.proj u‖)^2 := by
  rw [norm_add_sq_real,F.emb.norm_map,real_inner_smul_right,← F.adj,
    inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_smul_right,norm_smul,norm_smul,hu,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs]
  ring

theorem disk_center (F : Frame X Y) (hd : Solid D) (ha : Padded D a)
    (hu : ‖u‖ = 1) (hx : x ∈ face D u) (hp : F.proj u ≠ 0) :
    x + F.emb (-(a • F.proj u)) ∈ interior D := by
  apply strict_tangent hd ha hu hx
  rw [show x+F.emb (-(a • F.proj u))-(x-a • u) = F.emb (0-a • F.proj u)+a • u by
    rw [zero_sub]; abel]
  apply lt_of_pow_lt_pow_left₀ 2 ha.1.le
  rw [disk_distance F hu,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact sub_lt_self _ (pow_pos (mul_pos ha.1 (norm_pos_iff.mpr hp)) 2)

theorem disk_mem (F : Frame X Y) (hd : Solid D) (ha : Padded D a)
    (hu : ‖u‖ = 1) (hx : x ∈ face D u) {z : Y} (hz : ‖z‖ ≤ a*‖F.proj u‖) :
    x + F.emb (z-a • F.proj u) ∈ D := by
  apply inside_tangent hd ha hu hx
  rw [show x+F.emb (z-a • F.proj u)-(x-a • u) = F.emb (z-a • F.proj u)+a • u by abel]
  apply le_of_sq_le_sq _ ha.1.le
  rw [disk_distance F hu]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2]

end Sections
end Paper
end
