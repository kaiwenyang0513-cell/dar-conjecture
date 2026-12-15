module

public import Paper.BandSamples
public import Paper.CosineProjection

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

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

variable {V : Set X} {T : Set (Rn B.k)} {z : Rn B.k} {y : Rn B.m}

/-! ## The measurable horizontal coordinates of points on the upper graph -/

abbrev full := (⟨B.split.plane,B.split.e,B.split.normal,B.split.rank⟩ :
  Upper X (Horizontal B.k B.m))

def source (a b : ℝ) := {t : X × Rn B.k | t.1 ∈ B.valid (a,b,t.2)}

def row (a b : ℝ) (t : X × Rn B.k) := (t.2,B.split.B.proj (B.record t.1 (a,b,t.2)))

def rows (a b : ℝ) (V : Set X) (T : Set (Rn B.k)) :=
  B.row a b '' (B.source a b ∩ V ×ˢ T)

theorem source_meas (h : G.inside a b) : MeasurableSet (B.source a b) := by
  have he : B.source a b = (Prod.fst ⁻¹' B.M) ∩
      {t : X × Rn B.k | ‖t.1‖ = 1 ∧ t.2 ∈ B.split.project '' face (G.body a b) t.1} :=
    Subset.antisymm (fun _ ht => ⟨ht.1,B.unit ht.1,ht.2.2⟩) (fun _ ht => ⟨ht.1,h,ht.2.2⟩)
  rw [he]
  exact (B.measurable.preimage measurable_fst).inter
    (FaceBorel.compact (G.window h).toSolid B.split.project).measurableSet

theorem row_meas (a b : ℝ) : Measurable (B.row a b) :=
  measurable_snd.prodMk (B.split.B.proj.continuous_of_finiteDimensional.measurable.comp
    (B.measurable_lift measurable_fst (measurable_const.prodMk (measurable_const.prodMk
      measurable_snd))))

omit [BorelSpace X] in
theorem unique_above {v y₀ : X} (h : G.inside a b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x ∈ face (G.body a b) u) (hy : y₀ ∈ face (G.body a b) v)
    (he : 0 < ⟪u,B.split.e⟫) (hf : 0 < ⟪v,B.split.e⟫)
    (hz : B.split.A.proj x = B.split.A.proj y₀)
    (hw : B.split.B.proj x = B.split.B.proj y₀) : u = v ∧ x = y₀ := by
  have hd := (G.window h).toSolid
  have hg : B.full.F.proj x = B.full.F.proj y₀ :=
    congrArg (toLp 2) (Prod.ext hz hw)
  have hh : x = y₀ := (B.full.graph_eq hd he hx).symm.trans
    ((congrArg (B.full.graph _) hg).trans (B.full.graph_eq hd hf hy))
  obtain ⟨r,hr⟩ := G.padded h
  exact ⟨hr.unique hd hu hv hx (hh.symm ▸ hy),hh⟩

omit [BorelSpace X] in
theorem row_injective (h : G.inside a b) : InjOn (B.row a b) (B.source a b) := by
  rintro ⟨u,z⟩ hu ⟨v,t⟩ hv he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  obtain ⟨hx,hx'⟩ := B.record_face hu
  obtain ⟨hy,hy'⟩ := B.record_face hv
  exact Prod.ext (B.unique_above h (B.unit hu.1) (B.unit hv.1) hx hy
    (B.direction hu.1) (B.direction hv.1) (hx'.trans (h₁.trans hy'.symm)) h₂).1 h₁

theorem rows_meas (h : G.inside a b) (hv : MeasurableSet V) (ht : MeasurableSet T) :
    MeasurableSet (B.rows a b V T) :=
  ((B.source_meas h).inter (hv.prod ht)).image_of_measurable_injOn (B.row_meas a b)
    ((B.row_injective h).mono inter_subset_left)

end Band

end Coordinate

end Sections
end Paper
end
