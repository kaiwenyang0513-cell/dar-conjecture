module

public import Paper.ExactCoordinates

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

open Nerve
variable [FiniteDimensional ℝ X] {l : Basis I ℝ X} {α β : Smooth X p}

/-! ## A closed class specified by periods in a common interior set -/

structure Periods (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (p : ℕ) where
  tests : Set (Current X p × ℝ)
  cycles : ∀ z ∈ tests, z.1.Cycle

namespace Periods
variable {P : Periods X p}

def supported (P : Periods X p) (K : Set X) := ∀ z ∈ P.tests, z.1.BoundedOn K

def represents (P : Periods X p) (U : Set X) (α : Smooth X p) :=
  ClosedOn α U ∧ ∀ z ∈ P.tests, z.1 α = z.2

def trials (P : Periods X p) (l : Basis I ℝ X) (U : Set X) :=
  encode l p '' {α | P.represents U α}

omit [FiniteDimensional ℝ X] in
theorem represents.middle (h : P.represents U α) (g : P.represents U β) :
    P.represents U ((1/2:ℝ) • (α+β)) := by
  constructor
  · intro x hx
    change atPoint x (exterior _) = _
    rw [map_smul,map_add,map_smul,map_add,at_apply,at_apply,h.1 _ hx,g.1 _ hx,zero_add,smul_zero]
  intro z hz
  rw [map_smul,map_add,h.2 z hz,g.2 z hz,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ X] in
theorem represents.exact_add {P : Periods X (p+1)} {α : Smooth X (p+1)}
    (h : P.represents U α) (η : Smooth X p) (t : ℝ) :
    P.represents U (α + t • exterior η) := by
  constructor
  · intro x hx
    rw [map_add,map_smul,DeRham.twice,smul_zero,add_zero,h.1 x hx]
  intro z hz
  have he : z.1 (exterior η) = 0 := (P.cycles z hz : ∀ a, z.1 (exterior a) = 0) η
  rw [map_add,map_smul,h.2 z hz,he,smul_zero,add_zero]

theorem trial_class (hp : 0 < p) (hα : P.represents U α) (F : Field X I) :
    Class F U p (P.trials F.e U) := by
  refine ⟨⟨_,mem_image_of_mem _ (show α ∈ {η | P.represents U η} from hα)⟩,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨β,_,rfl⟩ x _
    exact (encode_smooth F.e β).contDiffAt
  · rintro _ ⟨β,_,rfl⟩ x _
    exact comp_grade F.e _
  · rintro _ ⟨β,hβ,rfl⟩ x hx
    change P.represents U β at hβ
    rw [exterior_encode,encode_apply,hβ.1 x hx,map_zero]
  · rintro _ ⟨β,hβ,rfl⟩ _ ⟨γ,hγ,rfl⟩
    exact ⟨_,represents.middle hβ hγ,by rw [map_smul,map_add]⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rintro _ ⟨β,hβ,rfl⟩ c hc _ _ z t
  obtain ⟨η,hη⟩ := exact_coordinates F k hc z
  exact ⟨_,represents.exact_add hβ η t,by rw [map_add,map_smul,hη]⟩

end Periods

end Minimum

end Bochner
end Paper
end
