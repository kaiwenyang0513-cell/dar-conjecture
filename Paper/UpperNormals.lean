module

public import Paper.UpperCoordinates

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

/-! ## Convexity of the upper potential and the sign of its normal -/

theorem convex (hd : Solid D) : ConvexOn ℝ (H.F.proj '' D) (H.neg D) := by
  refine ⟨hd.convex.linear_image _,?_⟩
  intro b hb c hc s t hs ht he
  have h := H.upper hd (hd.convex (H.graph_mem hd hb) (H.graph_mem hd hc) hs ht he)
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,H.last,H.last,
    map_add,map_smul,map_smul,H.first,H.first] at h
  rw [smul_eq_mul,smul_eq_mul]
  linarith only [h]

theorem continuous (hd : Solid D) :
    ContinuousOn (H.graph D) (H.base D) :=
  H.F.emb.continuous.continuousOn.add
    ((H.convex hd).continuousOn_interior.neg.smul continuousOn_const)

theorem edge (hd : Solid D) (hb : b₀ ∈ H.F.proj '' D) : H.graph D b₀ ∈ frontier D := by
  refine ⟨subset_closure (H.graph_mem hd hb),fun hi => ?_⟩
  have hh : ∀ᶠ t in 𝓝[>] (-(H.neg D b₀)), H.F.join H.e b₀ t ∈ D :=
    mem_nhdsWithin_of_mem_nhds ((H.normal.line b₀).continuous.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hi))
  obtain ⟨t,ht,hg⟩ := (hh.and eventually_mem_nhdsWithin).exists
  exact (not_lt.mpr ((H.greatest hd hb).2 ht)) hg

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem dot_join (u : X) (b : Y) (t : ℝ) :
    ⟪u,H.F.join H.e b t⟫ = ⟪H.F.proj u,b⟫ + t*⟪u,H.e⟫ := by
  rw [Frame.join,inner_add_right,real_inner_smul_right,real_inner_comm (H.F.emb b),
    ← H.F.adj,real_inner_comm b]

theorem positive (hd : Solid D) (hb : b₀ ∈ H.base D)
    (hu : u ≠ 0) (hx : H.graph D b₀ ∈ face D u) : 0 < ⟪u,H.e⟫ := by
  obtain ⟨x,hx',rfl⟩ := lift_inside H.F hd hb
  have he := Gauge.interior_lt hd hx' hu
  have hl := H.upper hd (interior_subset hx')
  rw [← hx.2] at he
  change ⟪u,x⟫ < ⟪u,H.F.join H.e _ _⟫ at he
  rw [H.dot_join] at he
  have hh := H.dot_join u (H.F.proj x) ⟪H.e,x⟫
  rw [H.normal.decompose H.rank] at hh
  rw [hh] at he
  by_contra! hn
  exact (not_le.mpr he) (add_le_add_right (mul_le_mul_of_nonpos_right hl hn) _)

theorem normal_spec (hd : Solid D) (hb : b₀ ∈ H.base D) :
    let u := outward D (H.graph D b₀)
    (‖u‖ = 1 ∧ H.graph D b₀ ∈ face D u) ∧ 0 < ⟪u,H.e⟫ := by
  have hh := outward_spec hd (H.edge hd (interior_subset hb))
  exact ⟨hh,H.positive hd hb (norm_ne_zero_iff.mp (hh.1.trans_ne one_ne_zero)) hh.2⟩

end Upper

end Sections
end Paper
end
