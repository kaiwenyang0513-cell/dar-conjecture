module

public import Paper.UpperNormals
public import Paper.OpenGraph
public import Paper.RoundedSections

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

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ## Identification of the slope and its horizontal fiber -/

def grad (D : Set X) (b : Y) := H.slope (outward D (H.graph D b))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem slope_direction (w : Y) : H.slope (H.direction w) = w := by
  rw [slope,direction,real_inner_comm H.e,H.normal.last,H.normal.first,inv_one,one_smul]

theorem direction_slope (hu : 0 < ⟪u,H.e⟫) : H.direction (H.slope u) = ⟪u,H.e⟫⁻¹ • u := by
  have h := H.normal.decompose H.rank u
  rw [Frame.join,real_inner_comm u H.e] at h
  conv_rhs => arg 2; rw [← h]
  rw [direction,Frame.join,slope,map_smul,smul_add,inv_smul_smul₀ hu.ne',one_smul]

omit [FiniteDimensional ℝ X] in
theorem over_interior (hd : Rounded D) (hu : 0 < ⟪u,H.e⟫) (hx : x ∈ face D u) :
    H.F.proj x ∈ H.base D := by
  let v := ‖u‖⁻¹ • u
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hn
  have hi : x ∈ face D v := by
    rwa [show v=‖u‖⁻¹ • u from rfl,Face.direction hd.toSolid (inv_pos.mpr (norm_pos_iff.mpr hn))]
  let F := Plane.axis H.normal.unit
  have h₀ : F.proj v ≠ 0 := by
    change ⟪H.e,‖u‖⁻¹ • u⟫ ≠ 0
    rw [real_inner_smul_right,real_inner_comm u H.e]
    exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hu).ne'
  obtain ⟨a,hp⟩ := hd.padded
  have hh := disk_center F hd.toSolid hp hv hi h₀
  have ho := H.F.proj.isOpenMap_of_finiteDimensional H.F.surjective
  refine ho.image_interior_subset D ⟨_,hh,?_⟩
  change H.F.proj (x+(-(a • F.proj v) : ℝ) • H.e) = _
  rw [map_add,map_smul,H.normal.perp,smul_zero,add_zero]

theorem graph_eq (hd : Solid D) (hu : 0 < ⟪u,H.e⟫) (hx : x ∈ face D u) :
    H.graph D (H.F.proj x) = x := by
  have h₁ := H.upper hd hx.1
  have h₂ := hd.le u (H.graph_mem hd (mem_image_of_mem _ hx.1))
  have h₃ := H.dot_join u (H.F.proj x) ⟪H.e,x⟫
  rw [H.normal.decompose H.rank] at h₃
  rw [graph,H.dot_join,← hx.2,h₃] at h₂
  have he := h₁.antisymm (le_of_mul_le_mul_right (le_of_add_le_add_left h₂) hu)
  rw [graph,← he,H.normal.decompose H.rank]

theorem grad_eq (hd : Rounded D) (hu : 0 < ⟪u,H.e⟫) (hx : x ∈ face D u) :
    H.grad D (H.F.proj x) = H.slope u := by
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  obtain ⟨a,ha⟩ := hd.padded
  have hr := inv_pos.mpr (norm_pos_iff.mpr hn)
  obtain ⟨h₁,h₂⟩ := outward_spec hd.toSolid (Gauge.boundary hd.toSolid hx hn)
  have he := ha.unique hd.toSolid h₁ (show ‖‖u‖⁻¹ • u‖ = 1 from norm_smul_inv_norm (𝕜:=ℝ) hn)
    h₂ (by rwa [Face.direction hd.toSolid hr])
  rw [grad,H.graph_eq hd.toSolid hu hx,he,slope,slope,map_smul,real_inner_smul_left,
    smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

end Upper

end Sections
end Paper
end
