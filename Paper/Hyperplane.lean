module

public import Paper.Foundation

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Graphs
variable {X : Type*} [NormedAddCommGroup X]

theorem linear_level_null [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]
    (f : X →L[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) : μ {x | f x = c} = 0 := by
  let H : AffineSubspace ℝ X :=
    { carrier := {x | f x = c}
      smul_vsub_vadd_mem' := by
        intro r x y z hx hy hz
        change f x = c at hx
        change f y = c at hy
        change f z = c at hz
        change f (r • (x-y)+z) = c
        rw [map_add,map_smul,map_sub,hx,hy,hz,sub_self,smul_zero,zero_add] }
  apply μ.addHaar_affineSubspace H
  intro he
  have hall (x : X) : f x = c := show x ∈ H by rw [he]; exact AffineSubspace.mem_top _ _ _
  apply hf
  ext x
  exact (hall x).trans ((hall 0).symm.trans (map_zero f))

variable [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)

theorem hyperplane_null [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]
    (v : X) (hv : v ≠ 0) (c : ℝ) : μ {x : X | ⟪v,x⟫ = c} = 0 := by
  apply linear_level_null μ (innerSL ℝ v) _ c
  intro he
  exact hv (inner_self_eq_zero.mp (DFunLike.congr_fun he v))

end Graphs
end ConvexVol
end
