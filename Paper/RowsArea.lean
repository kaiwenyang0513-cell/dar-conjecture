module

public import Paper.HorizontalRows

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

/-! ## The area of a rectangle in normal and face coordinates, with the cosine weight -/

omit [BorelSpace X] in
theorem rows_project (a b : ℝ) (V : Set X) (T : Set (Rn B.k)) :
    (ofLp : Horizontal B.k B.m → _) ⁻¹' B.rows a b V T ⊆ B.full.F.proj '' G.body a b := by
  intro r hr
  obtain ⟨⟨u,z⟩,⟨hu,_⟩,he⟩ := hr
  obtain ⟨hx,hx'⟩ := B.record_face hu
  refine ⟨_,hx.1,?_⟩
  apply (WithLp.linearEquiv 2 ℝ (Rn B.k × Rn B.m)).injective
  change (B.split.A.proj _,B.split.B.proj _) = r.ofLp
  rw [← he]
  exact Prod.ext hx' rfl

omit [BorelSpace X] in
theorem rows_iff (h : G.inside a b) (hu : ‖u‖ = 1) (hx : x ∈ face (G.body a b) u)
    (he : 0 < ⟪u,B.split.e⟫) :
    (B.split.A.proj x,B.split.B.proj x) ∈ B.rows a b V T ↔
      (u,x) ∈ (V ∩ B.M) ×ˢ (B.split.project ⁻¹' T) := by
  constructor
  · rintro ⟨⟨v,t⟩,⟨hv,hv',ht⟩,heq⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    obtain ⟨hy,hy'⟩ := B.record_face hv
    have huv : v = u := (B.unique_above h (B.unit hv.1) hu hy hx (B.direction hv.1) he
      (hy'.trans h₁) h₂).1
    subst v
    exact ⟨⟨hv',hv.1⟩,show B.split.A.proj x ∈ T from h₁ ▸ ht⟩
  rintro ⟨⟨hv,hm⟩,ht⟩
  have hz : u ∈ B.valid (a,b,B.split.project x) := ⟨hm,h,_,hx,rfl⟩
  refine ⟨(u,B.split.project x),⟨hz,hv,ht⟩,?_⟩
  exact Prod.ext rfl (congrArg B.split.B.proj (B.record_agrees hz hx rfl))

variable [Nontrivial X]

theorem area_rows (h : G.inside a b) (hv : MeasurableSet V) (ht : MeasurableSet T) :
    B.full.weighted (G.body a b) ((V ∩ B.M) ×ˢ (B.split.project ⁻¹' T)) =
      volume (B.rows a b V T) := by
  have hd := G.window h
  have hm := B.rows_meas h hv ht
  have hn := hm.preimage (WithLp.measurable_ofLp 2 _)
  rw [← (WithLp.volume_preserving_ofLp (Rn B.k) (Rn B.m)).measure_preimage hm.nullMeasurableSet,
    ← Measure.restrict_eq_self _ (B.rows_project a b V T),← B.full.projection hd,
    Measure.map_apply B.full.project_meas hn]
  apply measure_congr
  filter_upwards [B.full.weighted_support hd] with z hz
  exact propext (B.rows_iff h hz.1 hz.2.1 hz.2.2).symm

end Band

end Coordinate

end Sections
end Paper
end
