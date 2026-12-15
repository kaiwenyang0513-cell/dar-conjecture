module

public import Paper.EulerNerve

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

namespace Nerve
variable {I E F G : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {s t : Finset I} {i j : I} {p n : ℕ}

open Metric
variable [Nonempty I] {N : ℕ} [NeZero N] {U : Rotation X N} {x y : X} {r : ℝ}
omit [MeasurableSpace X] [BorelSpace X]

/-! ## The nerve of a finite invariant ball cover

Each nonempty intersection is convex and its stabilizer cannot
contain the whole group, since the orbit average is zero. -/

structure Caps (X I : Type*) [NormedAddCommGroup X] where
  c : I → X
  inj : Function.Injective c
  r : ℝ
  pos : 0 < r
  misses : ∀ i, r ≤ ‖c i‖

namespace Caps

variable (A : Caps X I)

def region (s : Finset I) := {x : X | ∀ i ∈ s, x ∈ ball (A.c i) A.r}

def complex : Complex I where
  faces := {s | (A.region s).Nonempty}
  empty := ⟨0,by simp [region]⟩
  vertex := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i,A.c i,by simpa [region] using A.pos⟩
  closed := fun _ _ h ⟨z,hz⟩ => ⟨z,fun i hi => hz i (h hi)⟩

variable (U : Rotation X N) (e : ZMod N → I ↪ I)
    (he : ∀ g i, A.c (e g i) = U.move g (A.c i))

section
omit [FiniteDimensional ℝ X] [Fintype I] [LinearOrder I]

def motion (he : ∀ g i, A.c (e g i) = U.move g (A.c i)) : A.complex.Motion N where
  act g s := s.map (e g)
  zero s := by
    have h : e 0 = Function.Embedding.refl I := by
      ext i
      exact A.inj ((he 0 i).trans (U.zero _))
    rw [h,Finset.map_refl]
  add g k s := by
    have h : e (g+k) = (e k).trans (e g) := by
      ext i
      apply A.inj
      rw [he,U.add]
      change _ = A.c (e g (e k i))
      rw [he,he]
    rw [Finset.map_map,h]
  card _ _ := Finset.card_map _
  mem g s hs := by
    obtain ⟨x,hx⟩ := hs
    refine ⟨U.move g x,fun i hi => ?_⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    rw [he,mem_ball,(U.move g).isometry.dist_eq]
    exact hx _ hj
  fixed s hs hi := by
    obtain ⟨x,hx⟩ := hs
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i him => ?_
    have hh : (0:X) ∈ ball (A.c i) A.r := by
      apply U.orbit_convex (convex_ball _ _) (x:=x)
      intro g
      obtain ⟨j,hj,hij⟩ := Finset.mem_map.mp ((hi g).symm ▸ him : i ∈ s.map (e g))
      rw [← hij,he,mem_ball,(U.move g).isometry.dist_eq]
      exact hx _ hj
    exact (A.misses i).not_gt (by simpa [mem_ball] using hh)

end

omit [FiniteDimensional ℝ X] in
include he in
theorem witness : ∃ p f, A.complex.Witness p f := A.complex.euler U.prime (A.motion U e he)

end Caps

end Nerve

end Paper
end
