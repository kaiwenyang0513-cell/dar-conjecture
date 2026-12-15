module

public import Paper.SurfaceLimit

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

open TopologicalSpace
variable {A B : ℕ → NonemptyCompacts X} {P Q : NonemptyCompacts X}
    {νs τs : ℕ → Measure X} [∀ n, IsFiniteMeasure (νs n)]

/-! ## Invariance under translations and convergence modulo translations -/

omit [MeasurableSpace X] [BorelSpace X] in
theorem raised_translate (hd : Window D) (hx : Window (x +ᵥ D)) (hc : Continuous φ)
    (t : ℝ) : raised hx hc t = x +ᵥ raised hd hc t := by
  ext y
  rw [raised,Test.cut_iff,mem_vadd_set_iff_neg_vadd_mem,raised,Test.cut_iff]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  rw [translate_height hd.toSolid,vadd_eq_add,inner_add_right,inner_neg_right]
  change ⟪u,y⟫ + t*(-φ u) ≤ _ ↔ _ + t*(-φ u) ≤ _
  constructor <;> intro h <;> linarith only [h]

theorem marginal_translate (hd : Window D) (hx : Window (x +ᵥ D)) :
    marginal (x +ᵥ D) = marginal D := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hh := first hx f.continuous
  simp_rw [raised_translate hd hx,vol_translate] at hh
  exact same_deriv hh (first hd f.continuous)

theorem weak_translate (ha : Tendsto A atTop (𝓝 P)) (hw : ∀ i, Window (A i : Set X))
    (hk : Window K) (he : K = x +ᵥ (P : Set X)) :
    Weak (fun i => marginal (A i : Set X)) (marginal K) := by
  let F (y : X) := x+y
  have hc : Continuous F := continuous_const.add continuous_id
  let B (n : ℕ) := NonemptyCompacts.map F hc (A n)
  let Q := NonemptyCompacts.map F hc P
  have hh : Tendsto B atTop (𝓝 Q) := (hc.nonemptyCompacts_map.tendsto _).comp ha
  have hQ : (Q : Set X) = K := he.symm
  have hi : ({0} : Set X) ⊆ interior (Q : Set X) :=
    singleton_subset_iff.mpr (hQ.symm ▸ hk.zero)
  have hs (n) : Solid (B n : Set X) := translate_solid (hw n).toSolid x
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Selection.inside_compact hh hs isCompact_singleton hi)
  have hB (n) : Window (B (n+N) : Set X) :=
    ⟨hs _,hN _ (Nat.le_add_left _ _) (mem_singleton _)⟩
  have ht := weak_area ((tendsto_add_atTop_iff_nat N).mpr hh) hB (hQ.symm ▸ hk)
  intro f hf
  apply (tendsto_add_atTop_iff_nat N).mp
  rw [← hQ]
  apply (ht f hf).congr
  intro n
  exact congrArg (fun ν : Measure X => ∫ u, f u ∂ν)
    (marginal_translate (hw (n+N)) (x:=x) (hB n))

end Area

end Paper
end
