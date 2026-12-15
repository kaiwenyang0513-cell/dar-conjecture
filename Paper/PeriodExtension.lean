module

public import Paper.UniformTransversality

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

/-! ## Extending a representative past a transverse boundary -/

theorem Band.extend_period (H : G.Band A K b₀) (ht : t ∈ A)
    (hw : ∃ T, IsCompact T ∧ T ⊆ G.domain t ∧ P.supported T)
    (hne : ∃ α, P.represents (G.domain t) α) (l : Basis I ℝ X) :
    ∃ s : ℝ, s ∈ Ioc 0 b₀ ∧ ∃ α, P.represents ((G.expand l P s).domain t) α := by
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
  obtain ⟨s,hs,h₁,h₂⟩ := (hh.and ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from
    self_mem_nhdsWithin).and ((eventually_lt_nhds H.positive).filter_mono
      nhdsWithin_le_nhds))).exists
  obtain ⟨E,hE,_,hf⟩ := hs (left_mem_Icc.mpr H.positive.le) ⟨h₁.le,h₂.le⟩
  obtain ⟨α,hα⟩ := hne
  have ha : encode l p α ∈ L.forms 0 := by
    change _ ∈ P.trials l (L.domain 0)
    rw [hz]
    exact ⟨α,hα,rfl⟩
  obtain ⟨β,hβ,_⟩ := hf _ ha
  exact ⟨s,⟨h₁,h₂.le⟩,β,hβ⟩

end Family
end Minimum

namespace Model
open Minimum
variable {G : Model X I} {A : Set ℝ} {K : Set X} {s b₀ : ℝ}

theorem Regular.restrict (H : G.Regular A K b₀) (hs : s ∈ Ioc 0 b₀) : G.Regular A K s := by
  obtain ⟨T,hT,hi,hc⟩ := H.tight
  exact ⟨hs.1,H.compact,H.valid,⟨T,hT,hi,fun t ht x hx =>
    hc t ht x ((neg_le_neg hs.2).trans hx)⟩,fun t ht x hx hh =>
      H.transverse t ht x hx ⟨(neg_le_neg hs.2).trans hh.1,hh.2⟩⟩

end Model

end Bochner
end Paper
end
