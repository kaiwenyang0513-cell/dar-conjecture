module

public import Paper.CompleteBlock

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
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Finitely many upper charts and a bounded slope on each one -/

open Module
namespace Split

def project (C : Split X k m) : X →L[ℝ] Rn k := C.A.proj.toContinuousLinearMap

def covers (C : Split X k m) (G : Generators K L) (u : X) :=
  (1:ℝ)/2 < ⟪u,C.e⟫ ∧ Nonempty (G.Axes u C.project)

end Split

theorem above {e : X} (he : ‖e‖ = 1) :
    ∃ W : Set (AnySplit X), W.Finite ∧ ∀ u : X, (1:ℝ)/2 < ⟪u,e⟫ →
      ∀ (K L : Set X) (G : Generators K L), ∃ C ∈ W, C.2.2.covers G u := by
  let Y := (ℝ ∙ e)ᗮ
  let F := Frame.onto Y
  let n := finrank ℝ Y
  let b := stdOrthonormalBasis ℝ Y
  obtain ⟨hr,h₀⟩ := Frame.drop e (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero))
  have hn : F.Normal e := by simpa only [he,inv_one,one_smul] using h₀
  let f (a : Σ k : Fin (n+1), Idx (Fin n) k.val) := pack b hn hr a.2
  refine ⟨range f,finite_range f,fun u hu K L G => ?_⟩
  obtain ⟨s,hs⟩ := minor b (G.space u) (horizontal hn hr (by linarith : 0 < ⟪u,e⟫) G)
  let a : Σ k : Fin (n+1), Idx (Fin n) k.val :=
    ⟨⟨_,Nat.lt_succ_of_le (subset_card s)⟩,s⟩
  exact ⟨f a,mem_range_self a,hu,Generators.axes_of_bijective hs⟩

theorem finite_charts :
    ∃ W : Set (AnySplit X), W.Finite ∧ ∀ u : X, ‖u‖ = 1 →
      ∀ (K L : Set X) (G : Generators K L), ∃ C ∈ W, C.2.2.covers G u := by
  classical
  let S := sphere (0:X) 1
  let U (v : S) := {u : X | (1:ℝ)/2 < ⟪u,v.val⟫}
  have h : S ⊆ ⋃ v, U v := by
    intro u hu
    refine mem_iUnion.mpr ⟨⟨u,hu⟩,?_⟩
    change (1:ℝ)/2 < ⟪u,u⟫
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp hu]
    norm_num
  obtain ⟨T,hT⟩ := (isCompact_sphere (0:X) 1).elim_finite_subcover U
    (fun _ => isOpen_lt continuous_const (continuous_id.inner continuous_const)) h
  choose W hW hw using fun v : S => above (mem_sphere_zero_iff_norm.mp v.property)
  refine ⟨⋃ v ∈ T, W v,T.finite_toSet.biUnion (fun v _ => hW v),fun u hu K L G => ?_⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hT (mem_sphere_zero_iff_norm.mpr hu))
  obtain ⟨ht,h₀⟩ := mem_iUnion.mp hv
  obtain ⟨C,hc,hg⟩ := hw v u h₀ K L G
  exact ⟨C,mem_iUnion₂.mpr ⟨v,ht,hc⟩,hg⟩

end Coordinate

end Sections
end Paper
end
