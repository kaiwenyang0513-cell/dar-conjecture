module

public import Paper.VanishingCorrection
public import Paper.CompactHull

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

/-! ## A finite area support yields a polytope

Adding a point satisfying the listed half-spaces leaves the integrated
support unchanged. The equality case then excludes any enlargement. -/

def Polytope (D : Set X) := ∃ S : Set X, S.Finite ∧ D = {x | ∀ u ∈ S, ⟪u,x⟫ ≤ ht D u}

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] [FiniteDimensional ℝ X] in
theorem height_le (hk : Solid K) (hl : Solid L) (hs : K ⊆ L) (u : X) :
    ht K u ≤ ht L u := by
  obtain ⟨x,hx,he⟩ := hk.attains u
  exact he.symm.trans_le (hl.le _ (hs hx))

theorem determined (hd : Window D) (h : ∀ᵐ u ∂marginal D, ⟪u,x⟫ ≤ ht D u) : x ∈ D := by
  let C := convexHull ℝ (insert x D)
  have hi : D ⊆ C := (subset_insert _ _).trans (subset_convexHull ℝ _)
  have hc : Solid C := ⟨Hull.compact (hd.compact.insert _),convex_convexHull ℝ _,
    ⟨_,interior_mono hi hd.zero⟩⟩
  have hw : work (marginal D) C ≤ work (marginal D) D := by
    apply integral_mono_ae ((on_sphere hd).int hc.continuous) ((on_sphere hd).int hd.continuous)
    filter_upwards [h] with u hu
    have hs : C ⊆ {z | ⟪u,z⟫ ≤ ht D u} := by
      apply convexHull_min _ (convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _)
      rintro y (rfl|hy)
      · exact hu
      · exact hd.le u hy
    obtain ⟨z,hz,he⟩ := hc.attains u
    exact he.symm.trans_le (hs hz)
  obtain ⟨_,v,hv⟩ := rigid hd hc hw (measureReal_mono hi hc.compact.measure_lt_top.ne)
  have he := height_le hd.toSolid hc hi v
  have hh : ht D v = ⟪v,v⟫ + ht C v :=
    (congrArg (fun E => ht E v) hv).trans (translate_height hc v v)
  have hz : v = 0 := inner_self_eq_zero.mp (le_antisymm (by linarith only [he,hh]) real_inner_self_nonneg)
  rw [hz,zero_vadd] at hv
  rw [hv]
  exact subset_convexHull ℝ _ (mem_insert _ _)

theorem polytope (hd : Window D) {S : Set X} (hf : S.Finite)
    (hs : ∀ᵐ u ∂marginal D, u ∈ S) : Polytope D := by
  refine ⟨S,hf,Subset.antisymm (fun _ hx u _ => hd.le u hx) ?_⟩
  intro x hx
  exact determined hd (hs.mono fun u hu => hx u hu)

end Area

end Paper
end
