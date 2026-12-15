module

public import Paper.MinkowskiPolytopes
public import Paper.LawOrder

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

/-! ## The area measure Brunn–Minkowski inequality

The measures for the two approximating polytopes dominate the two
pushforwards on the same finite set. Pass to the limit only after
applying the supporting-plane inequalities on its cells. -/

variable {m : ℕ}

omit [IsFiniteMeasure σ] [IsFiniteMeasure τ] [FiniteDimensional ℝ X]
    [BorelSpace X] [Nontrivial X] [InnerProductSpace ℝ X] in
theorem SubMass.on_sphere {ρ : Measure X} (h : SubMass m σ τ ρ)
    (hs : OnSphere σ) (ht : OnSphere τ) : OnSphere ρ := by
  have hh := h (1/2) (by constructor <;> norm_num)
  apply (Measure.absolutelyContinuous_of_le hh).ae_le
  exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hs _,Measure.ae_smul_measure ht _⟩

theorem area_bm (hm : 0 < m) (hr : m+1 = d) (hk : Window K) (hl : Window L) :
    RootOrder m (marginal K) (marginal L) (marginal (K+L)) := by
  intro ρ hρ h
  have h₀ := h.on_sphere (on_sphere hk) (on_sphere hl)
  obtain ⟨T⟩ := Mesh.nonempty X
  obtain ⟨k,U,V,hk',hV,hW⟩ := T.polytopes hm hr hk hl
  have hle (i) : ρ.map (T.send (k i)) ≤ marginal (U i + V i) := by
    obtain ⟨hu,hv,_,_,h₁,h₂⟩ := hV i
    exact pushed hu hv hr hm (T.meas _) (T.finite _) (T.unit _) h h₁ h₂
  apply Equality.order_of_tests
  intro f hf hp
  apply le_of_tendsto_of_tendsto' (((T.move_weak h₀) f hf).comp hk') (hW f hf)
  intro i
  exact integral_mono_measure (hle i) (Eventually.of_forall hp)
    ((on_sphere ((hV i).1.add (hV i).2.1)).int hf)

end Area

end Paper
end
