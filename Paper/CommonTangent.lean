module

public import Paper.OpenSector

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

/-! ## One direction space for every face in the sector -/

open DirectionsLemma

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem tangent_left (hk : Solid K) (hl : Solid L) (u : X) :
    tangent K u ≤ tangent (K+L) u := by
  obtain ⟨z,hz,h⟩ := hl.attains u
  have hz' : z ∈ face L u := ⟨hz,h⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  simpa only [add_sub_add_right_eq_sub] using!
    DirectionsLemma.sub_mem (Face.add_mem hk hl hx hz') (Face.add_mem hk hl hy hz')

theorem tangent_sum (hk : Solid K) (hl : Solid L) (u : X) :
    tangent (K+L) u = tangent K u ⊔ tangent L u := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (sup_le (tangent_left hk hl u) (by rw [add_comm K]; exact tangent_left hl hk u))
  rw [Face.sum hk hl]
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,_,⟨z,hz,w,hw,rfl⟩,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,DirectionsLemma.sub_mem hx hz,_,DirectionsLemma.sub_mem hy hw,
    sub_add_sub_comm x z y w⟩

theorem tangent_scale (hk : Window K) (ha : 0 < a) (u : X) :
    tangent (a • K) u = tangent K u := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rw [Face.scale hk.toSolid ha]
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    change a • x - a • y ∈ tangent K u
    rw [← smul_sub]
    exact (tangent K u).smul_mem _ (DirectionsLemma.sub_mem hx hy)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have h : a • (x-y) ∈ tangent (a • K) u := by
      rw [smul_sub]
      apply DirectionsLemma.sub_mem <;> rw [Face.scale hk.toSolid ha]
      · exact smul_mem_smul_set hx
      · exact smul_mem_smul_set hy
    simpa only [inv_smul_smul₀ ha.ne'] using! (tangent (a • K) u).smul_mem a⁻¹ h

namespace Generators
variable (G : Generators K L)

def space (u : X) := tangent G.A u ⊔ tangent G.B u

theorem common (h : G.inside a b) (u : X) :
    tangent (G.body a b) u = G.space u := by
  rw [body,tangent_sum (G.left.smul h.1).toSolid (G.right.smul h.2).toSolid,
    tangent_scale G.left h.1,tangent_scale G.right h.2,space]

theorem original (u : X) : tangent K u = G.space u ∧ tangent L u = G.space u := by
  constructor
  · exact (congrArg (fun D => tangent D u) G.first_body.symm).trans
      (G.common (G.positive zero_le_one le_rfl (by norm_num)) u)
  · exact (congrArg (fun D => tangent D u) G.second_body.symm).trans
      (G.common (G.positive le_rfl zero_le_one (by norm_num)) u)

end Generators

end Sections
end Paper
end
