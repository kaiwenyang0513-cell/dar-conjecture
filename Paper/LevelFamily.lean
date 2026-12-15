module

public import Paper.PeriodTransport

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

/-! ## Enlarging a level set before removing the boundary weight -/

def expand (G : Family X I) (l : Basis I ℝ X) (P : Periods X p) (s : ℝ) : Family X I where
  depth := fun z => G.depth z+s
  matrix := G.matrix
  forms := fun t => P.trials l {x | 0 < G.depth (t,x)+s}

def levels (G : Family X I) (l : Basis I ℝ X) (P : Periods X p) (t : ℝ) : Family X I where
  depth := fun z => G.depth (t,z.2)+z.1
  matrix := fun z => G.matrix (t,z.2)
  forms := fun s => P.trials l {x | 0 < G.depth (t,x)+s}

def raw (G : Family X I) (l : Basis I ℝ X) (P : Periods X p)
    [MeasurableSpace X] (μ : Measure X) (t : ℝ) :=
  least (μ.restrict (G.domain t)) (fun x => G.matrix (t,x)) (P.trials l (G.domain t))

structure Band (G : Family X I) (A : Set ℝ) (K : Set X) (b₀ : ℝ) : Prop where
  positive : 0 < b₀
  regular : ∀ t ∈ A, G.SmoothNear t K
  tight : ∃ L : Set X, IsCompact L ∧ L ⊆ interior K ∧
    ∀ t ∈ A, ∀ x, -b₀ ≤ G.depth (t,x) → x ∈ L
  transverse : ∀ t ∈ A, ∀ x ∈ K, G.depth (t,x) ∈ Icc (-b₀) 0 →
    ∃ v : X, fderiv ℝ G.depth (t,x) (0,v) ≠ 0

omit [FiniteDimensional ℝ X] in
theorem Band.corridor (H : G.Band A K b₀) (ht : t ∈ A) : G.Corridor A t K := by
  obtain ⟨L,hL,hi,hh⟩ := H.tight
  refine ⟨ht,H.regular _ ht,fun x hx h =>
    ⟨hi (hh _ ht _ ?_),H.transverse _ ht x hx ⟨?_,h.le⟩⟩,
    L,hL,hi,Eventually.of_forall fun v hv x hx =>
      hh v hv x ((neg_neg_of_pos H.positive).le.trans (le_of_lt hx))⟩ <;> linarith [H.positive]

theorem Band.expanded (H : G.Band A K b₀) (ht : t ∈ A) (hs : s ∈ Icc 0 b₀)
    (l : Basis I ℝ X) (P : Periods X p) : (G.expand l P s).Corridor A t K := by
  obtain ⟨L,hL,hi,hh⟩ := H.tight
  have hr := H.regular t ht
  refine ⟨ht,⟨hr.compact,fun x hx => (hr.depth _ hx).add contDiffAt_const,
    hr.metric,hr.positive⟩,?_,L,hL,hi,?_⟩
  · intro x hx he
    change G.depth (t,x)+s = 0 at he
    have hb : G.depth (t,x) ∈ Icc (-b₀) 0 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    obtain ⟨v,hv⟩ := H.transverse t ht x hx hb
    refine ⟨hi (hh _ ht _ hb.1),v,?_⟩
    change fderiv ℝ (fun z => G.depth z+s) (t,x) (0,v) ≠ 0
    rwa [fderiv_add_const]
  filter_upwards with v hv x hx
  change 0 < G.depth (v,x)+s at hx
  exact hh v hv x (by linarith [hs.2])

theorem Band.levels (H : G.Band A K b₀) (ht : t ∈ A) (l : Basis I ℝ X)
    (P : Periods X p) :
    (G.levels l P t).Corridor (Icc 0 b₀) 0 K := by
  obtain ⟨L,hL,hi,hh⟩ := H.tight
  have hr := H.regular t ht
  let ψ := fun z : ℝ × X => (t,z.2)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.prodMk contDiff_snd
  refine ⟨left_mem_Icc.mpr H.positive.le,⟨hr.compact,fun x hx => ?_,
    fun x hx => ?_,hr.positive⟩,?_,L,hL,hi,?_⟩
  · exact ((hr.depth x hx).comp (0,x) (f:=ψ) hψ.contDiffAt).add contDiffAt_fst
  · exact (hr.metric x hx).comp (0,x) (f:=ψ) hψ.contDiffAt
  · intro x hx he
    change G.depth (t,x)+(0:ℝ) = 0 at he
    obtain ⟨h₁,v,hv⟩ := (H.corridor ht).transverse x hx (by simpa using he)
    refine ⟨h₁,v,?_⟩
    have hd := Bochner.rate ((hr.depth x hx).comp (0,x) (f:=ψ) hψ.contDiffAt |>.add
      contDiffAt_fst) (0,v)
    have hu := (Bochner.rate (hr.depth x hx) (0,v)).along
    have hh' := hd.along
    simp only [Function.comp_apply,ψ,Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero] at hh' hu
    exact (hh'.unique hu).trans_ne hv
  filter_upwards with v hv x hx
  change 0 < G.depth (t,x)+v at hx
  exact hh t ht x (by linarith [hv.2])

end Family

end Minimum

end Bochner
end Paper
end
