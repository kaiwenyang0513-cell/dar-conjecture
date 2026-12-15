module

public import Paper.TransportPath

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

/-! ## Moving the domain by a vector field with an outward component -/

structure SmoothNear (G : Family X I) (t : ℝ) (K : Set X) : Prop where
  compact : IsCompact K
  depth : ∀ x ∈ K, ContDiffAt ℝ ∞ G.depth (t,x)
  metric : ∀ x ∈ K, ContDiffAt ℝ ∞ G.matrix (t,x)
  positive : ∀ x ∈ K, ∀ z : Total I, z ≠ 0 → 0 < z ⬝ᵥ G.matrix (t,x) z

def PointsOut (G : Family X I) (l : Basis I ℝ X) (t σ δ : ℝ) (K : Set X) (V : X → X) :=
  ∀ x ∈ K, G.depth (t,x) = 0 → (σ = δ ∧ V =ᶠ[𝓝 x] 0) ∨
    (G.differential l t).level δ V x < (G.differential l t).level σ 0 x

omit [FiniteDimensional ℝ X] in
theorem path_smooth {f : ℝ × X → Y} (hf : ContDiffAt ℝ ∞ f (t,x)) (σ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => f (t+σ*z.1,z.2)) (0,x) := by
  let φ : ℝ × X → ℝ × X := fun z => (t+σ*z.1,z.2)
  have hh : ContDiffAt ℝ ∞ f (φ (0,x)) := by simpa [φ] using hf
  exact hh.comp (0,x) ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).prodMk
    contDiffAt_snd)

omit [FiniteDimensional ℝ X] in
theorem SmoothNear.outward (H : G.SmoothNear t K) (hv : ContDiff ℝ ∞ V)
    (ho : G.PointsOut l t σ δ K V) :
    Outward K (G.levelPath t σ) (G.pushed t δ V) := by
  refine ⟨fun x => by simp [levelPath,pushed,push],fun x hx =>
    (path_smooth (H.depth x hx) σ).of_le (by simp),fun x hx =>
    (level_smooth (H.depth x hx) hv δ).of_le (by simp),?_⟩
  intro x hx hh
  simp only [levelPath,mul_zero,add_zero] at hh
  rcases ho x hx hh with ⟨rfl,h⟩|h
  · left
    filter_upwards [continuous_snd.continuousAt.eventually h] with z hz
    simp [pushed,levelPath,push,hz]
  right
  have h₁ := (time_derivative
    ((level_smooth (H.depth x hx) hv δ).differentiableAt (by simp))).unique
      (level_derivative (H.depth x hx) l δ V)
  have h₂ := (time_derivative
    ((path_smooth (H.depth x hx) σ).differentiableAt (by simp))).unique
      (level_time (H.depth x hx) l σ)
  exact h₁.trans_lt (h.trans_eq h₂.symm)

theorem SmoothNear.motion (H : G.SmoothNear t K) (hv : ContDiff ℝ ∞ V)
    (ho : G.PointsOut l t σ δ K V) :
    Motion K (G.levelPath t σ) (G.pushed t δ V) (G.metricPath t σ)
      (G.transported l t δ V) := by
  refine ⟨H.compact,H.outward hv ho,fun x => ?_,fun x hx =>
    (path_smooth (H.metric x hx) σ).of_le (by simp),fun x hx =>
    (transported_smooth (H.metric x hx) hv l δ).of_le (by simp)⟩
  simp [transported,metricPath,shifted_zero,factor_zero]

theorem SmoothNear.fixed_motion (H : G.SmoothNear t K) (hv : ContDiff ℝ ∞ V)
    (ho : G.PointsOut l t 0 δ K V) :
    Motion K (fun z => G.depth (t,z.2)) (G.pushed t δ V) (fun z => G.matrix (t,z.2))
      (G.transported l t δ V) := by
  have he : G.levelPath t 0 = fun z => G.depth (t,z.2) := by ext z; simp [levelPath]
  have he' : G.metricPath t 0 = fun z => G.matrix (t,z.2) := by funext z; simp [metricPath]
  rw [← he,← he']
  exact H.motion hv ho

omit [FiniteDimensional ℝ X] in
theorem inside (G : Family X I) (l : Basis I ℝ X)
    (hi : tsupport V ⊆ G.domain t) : G.PointsOut l t 0 0 K V := by
  intro x _ hx
  exact .inl ⟨rfl,notMem_tsupport_iff_eventuallyEq.mp (fun hy => (lt_irrefl (0:ℝ))
    (lt_of_lt_of_eq (hi hy) hx))⟩

end Family

end Minimum

end Bochner
end Paper
end
