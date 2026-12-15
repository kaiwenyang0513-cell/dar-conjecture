module

public import Paper.ReducedEnergy

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → ℝ} {W : Set X}

variable {g : X → ℝ}

/-! ## Proposition 7.1, reduced degree zero

We use the component values of one scalar representative on the last
domain. At each earlier time they may all be shifted by the same number.
The argument allows the domain to be empty.
-/

theorem Pair.zero_degree (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hf : N.scalarClass K L t f)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    AntitoneOn (N.reduced K L μ f) (Icc 0 t) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hi : Icc 0 t ⊆ Ico (0:ℝ) 1 := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  apply ScalarFlux.antitone (H.reduced_continuous isCompact_Icc hi hn hf.1 μ)
  intro u hu c hl
  let d := N.shift K L μ f u
  let g (x : X) := f x+d
  have hg : N.scalarClass K L t g :=
    ⟨hf.1.add continuous_const,fun x hx =>
      (hf.2 x hx).mono fun _ h => congrArg (· + d) h⟩
  obtain ⟨a,b,F,h,hm,hb,he,S,⟨C⟩⟩ := hg.labelled H hn hu ht.2
  have hu' := hi (Ioo_subset_Icc_self hu)
  obtain ⟨hp,hh⟩ := C.midpoint_bound H hn h hm hb μ
  have hz : ∑ i, C.masses μ h.ordered i u * C.value i = 0 := by
    have ha := C.slices H hu' hm.2.le h.upper hn hg.1 id
      (fun x hx => (he x (H.domain_nested N hm.2.le h.upper hx)).symm) μ
    simp only [C.masses_eq h.ordered (Ioo_subset_Icc_self hm),id_eq] at ha ⊢
    exact ha.symm.trans (H.centered hu' hn hf.1 μ)
  have hv (r : ℝ) (hr : r ∈ Icc a b) : N.scalarEnergy K L μ g r =
      ScalarFlux.quadratic (C.masses μ h.ordered) C.value r := by
    have hri : r ∈ Ico (0:ℝ) 1 := ⟨h.lower.le.trans hr.1,hr.2.trans_lt h.upper⟩
    have ha := C.slices H hri hr.2 h.upper hn (f:=fun x => g x ^ 2) (hg.1.pow 2) (· ^ 2)
      (fun x hx => congrArg (· ^ 2) (he x (H.domain_nested N hr.2 h.upper hx)).symm) μ
    simp only [ScalarFlux.quadratic,C.masses_eq h.ordered hr]
    exact ha
  refine ScalarFlux.slope (f:=N.reduced K L μ f) (C.continuous H hn h μ) hp hz hh
    (hv _ (Ioo_subset_Icc_self hm)) ?_ hl
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hm.2)] with s hs
  have hs' : u+s ∈ Icc a b := ⟨by linarith [hm.1,hs.1],by linarith [hs.2]⟩
  rw [← hv _ hs']
  exact H.reduced_le ⟨h.lower.le.trans hs'.1,hs'.2.trans_lt h.upper⟩ hn hf.1 d μ

end NormalChart
end Paper
end
