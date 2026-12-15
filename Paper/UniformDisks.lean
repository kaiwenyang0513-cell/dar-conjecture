module

public import Paper.SliceInterior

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]
omit [MeasurableSpace X] [BorelSpace X]

namespace Split
variable {G : Generators K L} (C : Split X k m)
variable {w : Rn m} {p : Param k} {a₀ : Rn k} {y₀ : Vertical (Rn m)}

/-! ## Uniform lower bound on the radii of the tangent disks -/

theorem lower (hd : Solid D) (hm : C.Meets D a₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : X, ‖u‖ = 1 → a₀ ∈ C.project '' face D u →
      δ ≤ ‖C.slice.proj u‖ := by
  let T := {u : X | ‖u‖ = 1 ∧ a₀ ∈ C.project '' face D u}
  have hT : IsCompact T := by
    apply (isCompact_sphere (0:X) 1).of_isClosed_subset
    · exact (FaceBorel.compact hd C.project).isClosed.preimage
        (continuous_id.prodMk continuous_const)
    exact fun u hu => mem_sphere_zero_iff_norm.mpr hu.1
  by_cases hn : T.Nonempty
  · obtain ⟨w,hw,h⟩ := hT.exists_isMinOn hn
      C.slice.proj.continuous_of_finiteDimensional.norm.continuousOn
    obtain ⟨hw,x,hx,hz⟩ := hw
    exact ⟨_,norm_pos_iff.mpr (C.nonzero hd hm hw hx hz),fun _ hu hv => h ⟨hu,hv⟩⟩
  exact ⟨1,zero_lt_one,fun u hu hv => (hn ⟨u,hu,hv⟩).elim⟩

omit [FiniteDimensional ℝ X] in
theorem full_boundary (hd : Solid D) (hy : y₀ ∈ frontier (C.cut D a₀)) :
    C.place a₀ y₀ ∈ frontier D := by
  have hc : IsClosed (C.cut D a₀) := hd.compact.isClosed.preimage (C.place_cont a₀)
  exact ⟨subset_closure (show C.place a₀ y₀ ∈ D from hc.frontier_subset hy),
    fun h => hy.2 (C.interior_cut h)⟩

omit [FiniteDimensional ℝ X] in
theorem disk_center_mem (hd : Solid D) (ha : Padded D a) (hu : ‖u‖ = 1)
    (hy : C.place a₀ y₀ ∈ face D u) (ht : 0 < r) (hr : r ≤ a * ‖C.slice.proj u‖) :
    ∃ c ∈ centers (C.cut D a₀) r, ‖y₀-c‖ ≤ r := by
  let v := a • C.slice.proj u
  have hv : r ≤ ‖v‖ := by rwa [show v=a • C.slice.proj u from rfl,norm_smul,Real.norm_eq_abs,
    abs_of_pos ha.1]
  have hv' : 0 < ‖v‖ := ht.trans_le hv
  let s := r/‖v‖
  have hs : 0 ≤ s := (div_pos ht hv').le
  have hs' : s ≤ 1 := (div_le_one hv').mpr hv
  have he : s * ‖v‖ = r := div_mul_cancel₀ r hv'.ne'
  refine ⟨y₀-s • v,?_,?_⟩
  · intro w hw
    change C.place a₀ (y₀-s • v+w) ∈ D
    rw [show y₀-s • v+w = y₀+(w+(1-s) • v-a • C.slice.proj u) by unfold v; module,
      C.place_add]
    apply disk_mem C.slice hd ha hu hy
    have hz := norm_add_le w ((1-s) • v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs')] at hz
    have hh : ‖v‖ = a * ‖C.slice.proj u‖ := by
      rw [show v=a • C.slice.proj u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1]
    linarith only [hz,hw,he,hh]
  · rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,he]

end Split

end Coordinate

end Sections
end Paper
end
