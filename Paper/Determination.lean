module

public import Paper.NormalEquality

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## Recovering the body from two sets of normals -/

/-- If a point satisfies the supporting constraints along almost every
radial ray, it satisfies them everywhere needed. An exterior point
strictly violates every support at its radial projection. -/
theorem radial_test (hd : Window D) (N : Normals volume D (ballRef X))
    {x : X} (hh : ∀ᵐ y, ⟪N.dir y,x⟫ ≤ ht D (N.dir y)) : x ∈ D := by
  by_cases hx : x = 0
  · exact hx.symm ▸ interior_subset hd.zero
  let B := sphere (0:X) 1 ∩ {u | ⟪u,x⟫ ≤ ht D u}
  have hb : IsCompact B := (isCompact_sphere _ _).inter_right
    (isClosed_le (continuous_id.inner continuous_const) hd.continuous)
  let C := (B ×ˢ D) ∩ {p : X × X | p.2 ∈ face D p.1}
  have hc : IsCompact C := (hb.prod hd.compact).inter_right (Face.closed_graph hd.toSolid)
  have hm : project D x ∈ Prod.snd '' C := by
    by_contra h
    have ho := (hc.image continuous_snd).isClosed.isOpen_compl
    have hu := (Gauge.continuous_project hd hx).preimage_mem_nhds (ho.mem_nhds h)
    have hv := Measure.measure_pos_of_mem_nhds volume hu
    obtain ⟨y,hy,hn,h₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv.ne'
      (ae_restrict_of_ae (N.normal.and hh))
    exact hy ⟨(N.dir y,project D y),⟨⟨⟨mem_sphere_zero_iff_norm.mpr (dir_unit N _),h₀⟩,
      project_mem hd y⟩,project_mem hd y,(hn _ (N.unit y)).mpr rfl⟩,rfl⟩
  obtain ⟨⟨u,p⟩,⟨⟨⟨hu,hs⟩,_⟩,hp⟩,he⟩ := hm
  change p = project D x at he
  subst p
  have ht := ht_pos hd (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hu).trans_ne one_ne_zero))
  apply (rate_iff hd).mp
  apply le_of_mul_le_mul_right _ ht
  rw [one_mul,← hp.2,← real_inner_smul_right,reconstruct hd]
  exact hs.trans_eq hp.2.symm

theorem active_determines (hk : Window K) (hl : Window L) {x : X}
    (hh : ∀ u : X, ‖u‖ = 1 → u ∈ active K L ∪ active L K → ⟪u,x⟫ ≤ ht (K ∩ L) u) :
    x ∈ K ∩ L := by
  let N := unitNormals volume (hk.inter hl)
  exact radial_test (hk.inter hl) N ((acts hk hl N).mono fun _ h => hh _ (dir_unit N _) h)

end Equality

end Paper
end
