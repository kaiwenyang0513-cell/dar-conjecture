module

public import Paper.BaseLimit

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

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T O : Set Y}

/-! ## Uniform convergence of the upper graph and its gradient on compact subsets -/

def graphPair (D : Set X) (b : Y) := (H.graph D b, H.grad D b)

theorem jet_limit (ha : Tendsto A atTop (𝓝 U₀)) (hd : Rounded (U₀ : Set X))
    (hA : ∀ k, Rounded (A k : Set X)) (hs : IsCompact S) (hi : S ⊆ H.base U₀) :
    TendstoUniformlyOn (fun k => H.graphPair (A k)) (H.graphPair U₀) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  by_contra hn
  have hc := (not_eventually.mp hn).and_eventually
    (H.base_eventually ha (fun k => (hA k).toSolid) hs hi)
  obtain ⟨k,hk,hk'⟩ := frequently_iff_seq_forall.mp hc
  have hh (n) : ∃ b ∈ S, b ∈ H.base (A (k n)) ∧
      δ ≤ dist (H.graphPair U₀ b) (H.graphPair (A (k n)) b) := by
    have hn := (hk' n).1
    push Not at hn
    obtain ⟨b,hb,hb'⟩ := hn
    exact ⟨b,hb,(hk' n).2 hb,hb'⟩
  choose b hb hh hl using hh
  let q (n) := H.graph (A (k n)) (b n)
  let v (n) := outward (A (k n)) (q n)
  have hn (n) : (‖v n‖ = 1 ∧ q n ∈ face (A (k n)) (v n)) ∧ 0 < ⟪v n,H.e⟫ :=
    H.normal_spec (hA _).toSolid (hh n)
  obtain ⟨B,hB,hB'⟩ := Selection.bounded ha
  obtain ⟨⟨x,u⟩,⟨_,hu⟩,φ,hφ,ht⟩ := (hB.prod (isCompact_sphere (0:X) 1)).tendsto_subseq
    (x:=fun n => (q n,v n)) (fun n => ⟨hB' _ (hn n).1.2.1,
      mem_sphere_zero_iff_norm.mpr (hn n).1.1⟩)
  have hx : Tendsto (q ∘ φ) atTop (𝓝 x) := ht.fst_nhds
  have hv : Tendsto (v ∘ φ) atTop (𝓝 u) := ht.snd_nhds
  have hp : Tendsto (b ∘ φ) atTop (𝓝 (H.F.proj x)) :=
    ((H.F.proj.continuous_of_finiteDimensional.tendsto _).comp hx).congr fun _ => H.first _ _
  have hxs := hi (hs.isClosed.mem_of_tendsto hp (Eventually.of_forall fun n => hb (φ n)))
  have hf := Selection.limit_face ((ha.comp hk).comp hφ.tendsto_atTop) hx hv
    (fun n => (hn (φ n)).1.2)
  have hu' := H.strictly_above hd.toSolid hf (mem_sphere_zero_iff_norm.mp hu)
    (ge_of_tendsto' (hv.inner tendsto_const_nhds) (fun n => (hn (φ n)).2.le)) hxs
  have hj : ContinuousOn (H.graphPair U₀) (H.base U₀) :=
    (H.continuous hd.toSolid).prodMk (H.grad_continuous hd)
  have h₁ := (hj.continuousAt (isOpen_interior.mem_nhds hxs)).tendsto.comp hp
  have h₂ := hx.prodMk_nhds ((H.slope_continuous hu').tendsto.comp hv)
  have h₃ := ge_of_tendsto' (h₁.dist h₂) (fun n => hl (φ n))
  rw [graphPair,H.graph_eq hd.toSolid hu' hf,H.grad_eq hd hu' hf,dist_self] at h₃
  exact (not_le.mpr hδ) h₃

end Upper

end Sections
end Paper
end
