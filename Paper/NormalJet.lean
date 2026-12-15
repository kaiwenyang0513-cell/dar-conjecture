module

public import Paper.BoundaryShape

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace MovingFrame
variable {z : ℝ × X} {a b : Option I} {M N : Matrix (Option I) (Option I) ℝ}
variable {G : MovingFrame X I}

/-! ## The connection coefficients of the normal model -/

def toJet (G : MovingFrame X I) (z : ℝ × X) : Jet I := by
  classical
  exact if g : G.Good z then {
    B := G.B z
    A := G.A z
    Γ := fun i => G.Γ i z
    Δ := fun i => G.Δ i z
    symm := g.here.symmetric
    speed := g.symm_A
    conn := g.here.gamma
    diff := g.torsion
    self := g.self_adjoint
  } else {
    B := 0
    A := 0
    Γ := fun _ => 0
    Δ := fun _ => 0
    symm := transpose_zero
    speed := transpose_zero
    conn := fun _ _ _ => rfl
    diff := fun _ _ _ => rfl
    self := fun _ => by simp
  }

def model (G : MovingFrame X I) : Model X I where
  e := G.e
  h := G.h
  mass := G.mass
  jet := G.toJet

theorem Good.co (g : G.Good z) : G.model.co z = G.B z := by
  simp [Model.co,model,toJet,g]

theorem Good.speed (g : G.Good z) : G.model.curvature z = G.A z := by
  simp [Model.curvature,model,toJet,g]

theorem Good.conn (g : G.Good z) (i : I) : G.model.conn i z = G.Γ i z := by
  simp [Model.conn,model,toJet,g]

theorem Good.dual (g : G.Good z) (i : I) : (G.model.jet z).dual i = G.Ξ i z := by
  simp [Jet.dual,model,toJet,g,Δ]

theorem Good.spatial (g : G.Good z) (i : I) :
    part (G.dir (some i)) G.model.co z = (G.model.jet z).db i := by
  have he : G.model.co =ᶠ[𝓝 z] G.B := g.near.mono fun _ h => h.co
  have ht : (G.model.jet z).B = G.B z := g.co
  have hc : (G.model.jet z).Γ i = G.Γ i z := g.conn i
  rw [Jet.db,g.dual,ht,hc,← g.here.spatial_B,((rate g.here.inverse _).congr he).eq]

theorem Good.model_gauss (g : G.Good z) (i j : I) :
    part (G.dir (some i)) (G.model.conn j) z -
      part (G.dir (some j)) (G.model.conn i) z +
      G.model.conn i z * G.model.conn j z - G.model.conn j z * G.model.conn i z =
        Bochner.gauss (G.model.curvature z) i j := by
  have he (i : I) : G.model.conn i =ᶠ[𝓝 z] G.Γ i := g.near.mono fun _ h => h.conn i
  rw [((rate (g.here.gamma_smooth j) _).congr (he j)).eq,
    ((rate (g.here.gamma_smooth i) _).congr (he i)).eq,g.conn,g.conn,g.speed]
  exact g.gauss _ _

theorem Good.valid (g : G.Good z) : G.model.Valid z := by
  have h := g.here
  have he : G.model.co =ᶠ[𝓝 z] G.B := g.near.mono fun _ h => h.co
  have hs : G.model.curvature =ᶠ[𝓝 z] G.A := g.near.mono fun _ h => h.speed
  have hn : G.model.normal =ᶠ[𝓝 z] G.normalField := by
    filter_upwards [g.near] with y hy
    rw [Model.normal,hy.co]
    rfl
  refine ⟨h.depth,(h.mass_rate none).smooth,h.pos,h.inverse.congr_of_eventuallyEq he,
    g.co.symm ▸ h.positive.inv,(part_smooth h.R (G.dir none)).congr_of_eventuallyEq hs,
    fun i => (h.gamma_smooth i).congr_of_eventuallyEq (g.near.mono fun _ h => h.conn i),
    g.spatial,?_,?_,?_,g.model_gauss,G.shape z,h.convex,?_⟩
  · intro i
    rw [Jet.density,g.dual]
    exact g.volume_space _
  · rw [((rate h.inverse (1,0)).congr he).eq,g.co,g.speed]
    exact h.time_B
  · rw [g.co,g.speed]
    exact h.volume_time
  intro i j
  rw [part,hn.fderiv_eq (𝕜:=ℝ),g.conn,hn.eq_of_nhds,g.co]
  exact g.normal_derivative _ _

end MovingFrame

end Bochner
end Paper
end
