module

public import Paper.RaisedLimit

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

/-! ## Removal of the boundary regularization -/

omit [MeasurableSpace X] [BorelSpace X] in
theorem smaller (hs : s ≤ b₀)
    (ha : ∃ α, P.represents ((G.expand l P b₀).domain t) α) :
    ∃ α, P.represents ((G.expand l P s).domain t) α := by
  obtain ⟨α,hα⟩ := ha
  exact ⟨α,⟨fun x hx => hα.1 x (lt_of_lt_of_le
    (show 0 < G.depth (t,x)+s from hx) (add_le_add_right hs _)),hα.2⟩⟩

theorem remove_weight (H : G.Band A K b₀) (ht : t ∈ A) (hr : r ∈ A)
    (hw : ∃ T, IsCompact T ∧ T ⊆ G.domain t ∧ P.supported T)
    (hne : ∀ v ∈ A, ∃ α, P.represents ((G.expand l P b₀).domain v) α)
    (hc : ∀ᶠ s in 𝓝[>] (0:ℝ),
      (G.expand l P s).minimum μ (s^2) r ≤ (G.expand l P s).minimum μ (s^2) t) :
    G.raw l P μ r ≤ G.raw l P μ t := by
  obtain ⟨α,hα⟩ := hne t ht
  have h₀ : (P.trials l (G.domain t)).Nonempty :=
    ⟨_,trials_restrict (G:=G) (l:=l) (P:=P) (t:=t) H.positive.le ⟨α,hα,rfl⟩⟩
  refine le_csInf (h₀.image _) ?_
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨V,hv,hV⟩ := expanded_upper H ht ha hw μ
  have hu := raised_limit (H.levels ht l P) hv l (trials_continuous ha) μ
  rw [levels_zero] at hu
  have hd := density_edge.mul_const (G.raw l P μ r)
  rw [one_mul] at hd
  refine le_of_tendsto_of_tendsto hd hu ?_
  filter_upwards [hc,hV,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds H.positive)] with s hs h₁ h₂ h₃
  have hi : s ∈ Icc 0 b₀ := ⟨le_of_lt h₂,le_of_lt h₃⟩
  exact (expanded_lower H hr hi (sq_pos_of_pos h₂) (smaller hi.2 (hne _ hr)) μ).trans
    (hs.trans h₁)

def Fits (G : Family X I) (l : Basis I ℝ X) (A : Set ℝ) (ε : ℝ) :=
  ∀ t ∈ A, ∃ F : Field X I, F.e = l ∧ Compatible F (G.domain t)
    (fun x => G.depth (t,x)) ε (fun x => G.matrix (t,x)) (G.differential l t)

variable [Nonempty I]

theorem regular_decrease (H : G.Band A K b₀) (hp : 0 < p) (hj : A.OrdConnected)
    (hw : ∀ t ∈ A, ∃ T, IsCompact T ∧ T ⊆ G.domain t ∧ P.supported T)
    (hne : ∀ t ∈ A, ∃ α, P.represents ((G.expand l P b₀).domain t) α)
    (hf : ∀ᶠ s in 𝓝[>] (0:ℝ), (G.expand l P s).Fits l A (s^2))
    (μ : Measure X) [μ.IsAddHaarMeasure] : AntitoneOn (G.raw l P μ) A := by
  intro t ht r hr htr
  refine remove_weight H ht hr (hw _ ht) hne ?_
  filter_upwards [hf,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds H.positive)] with s hs hs' hs''
  have hi : s ∈ Icc 0 b₀ := ⟨le_of_lt hs',le_of_lt hs''⟩
  have hh (v : ℝ) (hv : v ∈ A) :
      ∃ T, IsCompact T ∧ T ⊆ (G.expand l P s).domain v ∧ P.supported T := by
    obtain ⟨T,hT,h₁,h₂⟩ := hw v hv
    exact ⟨T,hT,h₁.trans (G.expand_subset l P v hi.1),h₂⟩
  exact period_decrease (sq_pos_of_pos hs') hp hj
    (fun v hv => ⟨K,H.expanded hv hi l P⟩) hs (fun _ _ => rfl) hh
    (fun v hv => smaller hi.2 (hne v hv)) μ ht hr htr

end Family

end Minimum

end Bochner
end Paper
end
