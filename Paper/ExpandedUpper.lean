module

public import Paper.LevelLower

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

variable {s t r σ : ℝ} {A : Set ℝ}

open Shift
namespace Family
variable {G : Family X I} {V : X → X} {E : X ≃ₜ X} {l : Basis I ℝ X}
    [FiniteDimensional ℝ X]
variable {δ : ℝ}
variable {P : Periods X p} {b₀ : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-! ## Upper comparison by transporting a fixed competitor -/

def raisedCost (G : Family X I) (l : Basis I ℝ X) (V : X → X) (a : X → Total I) (s : ℝ) (x : X) :=
  Paper.Barrier.density (s^2) (G.pushed 0 1 V (s,x)) *
    base (fun y => G.transported l 0 1 V (s,y)) a x

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem raised_eq (G : Family X I) (l : Basis I ℝ X) (hc : Change V s E)
    (a : X → Total I) (x : X) :
    G.raisedCost l V a s x =
      |(jac V s x).det| * G.weighted (s^2) s (pullSlots l E.symm a) (E x) := by
  rw [raisedCost,base,transported,shifted,factor_eval,weighted_eq,pullSlots,hc.back,
    E.symm_apply_apply,hc.forward]
  simp only [pushed,zero_add,one_mul,jac,mul_left_comm]

theorem raised_integral (hs : 0 < s) (hc : Change V s E) (ho : IsOpen (G.domain 0))
    (hi : MapsTo E.symm (G.domain s) (G.domain 0))
    (μ : Measure X) [μ.IsAddHaarMeasure] (l : Basis I ℝ X) (a : X → Total I) :
    (∫ x in G.domain s, G.weighted (s^2) s (pullSlots l E.symm a) x ∂μ) =
      ∫ x in G.domain 0, G.raisedCost l V a s x ∂μ := by
  have hh : G.domain s ⊆ E '' G.domain 0 := fun y hy => ⟨_,hi hy,E.apply_symm_apply _⟩
  let f := G.weighted (s^2) s (pullSlots l E.symm a)
  have hz : ∀ x ∉ G.domain s, f x = 0 := fun x hx => outside (sq_pos_of_pos hs) hx _
  have hu := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ:=μ.restrict (E '' G.domain 0)) hz
  rw [Measure.restrict_restrict_of_subset hh,
    integral_image_eq_integral_abs_det_fderiv_smul μ ho.measurableSet
      (fun x _ => (hc.tangent x).hasFDerivWithinAt) E.injective.injOn] at hu
  exact hu.trans (integral_congr_ae (Eventually.of_forall fun x => (G.raised_eq l hc a x).symm))

omit [MeasurableSpace X] [BorelSpace X] in
theorem levels_zero (G : Family X I) (l : Basis I ℝ X) (P : Periods X p) (t : ℝ) :
    (G.levels l P t).domain 0 = G.domain t := by
  ext x
  simp [levels,domain]

theorem expanded_upper (H : G.Band A K b₀) (ht : t ∈ A) (ha : a ∈ P.trials l (G.domain t))
    (hw : ∃ T, IsCompact T ∧ T ⊆ G.domain t ∧ P.supported T)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ V : X → X, ContDiff ℝ ∞ V ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      (G.expand l P s).minimum μ (s^2) t ≤
        ∫ x in G.domain t, (G.levels l P t).raisedCost l V a s x ∂μ := by
  let L := G.levels l P t
  have hg := H.levels ht l P
  have hz : L.domain 0 = G.domain t := G.levels_zero l P t
  obtain ⟨T,hT,hi,hb⟩ := hw
  have hm : L.Stable (Icc 0 b₀) l 0 :=
    hg.period_stable hg.defining.opened (P:=P) (fun _ _ => rfl) hT (hz.symm ▸ hi) hb
  obtain ⟨V,hv,hk,ho⟩ := hg.regular.choose_field hg.transverse l 0 1
  have hp : L.PointsOut l 0 0 1 K V := fun x hx h => .inr (ho _ hx h)
  have hh := hg.pull hm hk hv hp
  simp only [zero_mul,one_mul,add_zero,zero_add] at hh
  refine ⟨V,hv,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds H.positive)] with s hs hs' hs''
  have he : s ∈ Icc 0 b₀ := ⟨le_of_lt hs',le_of_lt hs''⟩
  obtain ⟨E,hE,hu,hf⟩ := hs (left_mem_Icc.mpr H.positive.le) he
  have h₀ : a ∈ L.forms 0 := by
    change a ∈ P.trials l (L.domain 0)
    rwa [hz]
  have h' := (H.expanded ht he l P).le_weighted (μ:=μ) (ε:=s^2) (hf a h₀)
  rw [← hz,← raised_integral hs' hE hg.defining.opened hu μ l a]
  exact h'

end Family

end Minimum

end Bochner
end Paper
end
