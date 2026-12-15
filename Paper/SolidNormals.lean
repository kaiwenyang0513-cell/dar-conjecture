module

public import Paper.DiskSection
public import Paper.HessianMix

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

/-! ## Supporting normals for sections without a distinguished interior origin -/

omit [MeasurableSpace X] [BorelSpace X]

theorem unit_support (hd : Solid D) (hx : x ∈ frontier D) :
    ∃ u, ‖u‖ = 1 ∧ x ∈ face D u := by
  obtain ⟨φ,hφ⟩ := geometric_hahn_banach_open_point hd.convex.interior isOpen_interior hx.2
  let w := (InnerProductSpace.toDual ℝ X).symm φ
  have he (z : X) : ⟪w,z⟫ = φ z := InnerProductSpace.toDual_symm_apply
  have hn : w ≠ 0 := by
    obtain ⟨y,hy⟩ := hd.full
    intro hw
    have hi := hφ y hy
    rw [← he,← he,hw,inner_zero_left,inner_zero_left] at hi
    exact (lt_irrefl _ hi)
  have hu := norm_pos_iff.mpr hn
  have hb : D ⊆ {y | φ y ≤ φ x} := by
    have hh := closure_minimal (show interior D ⊆ {y | φ y ≤ φ x}
      from fun y hy => (hφ y hy).le) (isClosed_le φ.continuous continuous_const)
    rw [hd.convex.closure_interior_eq_closure_of_nonempty_interior hd.full] at hh
    exact subset_closure.trans hh
  refine ⟨‖w‖⁻¹ • w,norm_smul_inv_norm (𝕜:=ℝ) hn,?_⟩
  rw [Face.direction hd (inv_pos.mpr hu)]
  have hx' := hd.compact.isClosed.frontier_subset hx
  refine ⟨hx',le_antisymm (hd.le w hx') ?_⟩
  obtain ⟨y,hy,hy'⟩ := hd.attains w
  rw [← hy',he,he]
  exact hb hy

open scoped Classical in
def outward (D : Set X) (x : X) :=
  if h : Solid D ∧ x ∈ frontier D then (unit_support h.1 h.2).choose else 0

theorem outward_spec (hd : Solid D) (hx : x ∈ frontier D) :
    ‖outward D x‖ = 1 ∧ x ∈ face D (outward D x) := by
  rw [outward,dite_eq_left (And.intro hd hx)]
  exact (unit_support hd hx).choose_spec

theorem outward_lip (hd : Solid D) (hp : Padded D a) :
    LipschitzOnWith ⟨a⁻¹,inv_nonneg.mpr hp.1.le⟩ (outward D) (frontier D) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := outward_spec hd hx
  obtain ⟨h₃,h₄⟩ := outward_spec hd hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (hp.lipschitz hd h₁ h₃ h₂ h₄).trans_eq (div_eq_inv_mul _ _)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

omit [FiniteDimensional ℝ X] in
theorem lift_inside (F : Frame X Y) (hd : Solid D) {z : Y} (hz : z ∈ interior (F.proj '' D)) :
    ∃ x ∈ interior D, F.proj x = z := by
  obtain ⟨x,hx⟩ := hd.full
  obtain ⟨w,hw,s,t,hs,ht,hst,he⟩ := Compound.extend_inside isOpen_interior hz (F.proj x)
  obtain ⟨y,hy,rfl⟩ := interior_subset hw
  exact ⟨_,hd.convex.combo_interior_closure_mem_interior hx (subset_closure hy) hs ht.le hst,
    by rw [map_add,map_smul,map_smul,he]⟩

end Sections
end Paper
end
