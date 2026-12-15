module

public import Paper.Surface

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

open ConvexVol.Radial Metric
namespace CutFamily
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]

/-! ## Two simultaneous lists of cuts -/

variable {κ : Type*} [TopologicalSpace κ] [CompactSpace κ] [Nonempty κ]

def combine (A : CutFamily X ι) (B : CutFamily X κ) : CutFamily X (ι ⊕ κ) where
  u := Sum.elim A.u B.u
  b := Sum.elim A.b B.b
  F := Sum.elim A.F B.F
  unit := Sum.forall.mpr ⟨A.unit,B.unit⟩
  pos := Sum.forall.mpr ⟨A.pos,B.pos⟩
  normal_cont := A.normal_cont.sumElim B.normal_cont
  height_cont := A.height_cont.sumElim B.height_cont
  test_cont := by
    have he : Function.uncurry (Sum.elim A.F B.F) =
        (Sum.elim (Function.uncurry A.F) (Function.uncurry B.F)) ∘ Homeomorph.sumProdDistrib := by
      funext p
      rcases p with ⟨i|j,x⟩ <;> rfl
    rw [he]
    exact (A.test_cont.sumElim B.test_cont).comp (Homeomorph.continuous _)
  convex := Sum.forall.mpr ⟨A.convex,B.convex⟩
  sign := Sum.forall.mpr ⟨A.sign,B.sign⟩

section geometry
omit [FiniteDimensional ℝ X] [BorelSpace X] [MeasurableSpace X]
variable (A : CutFamily X ι) (B : CutFamily X κ)

omit [CompactSpace ι] [CompactSpace κ] [Nonempty ι] [Nonempty κ] in
theorem combine_body : (A.combine B).body = A.body ∩ B.body := by
  ext x
  exact Sum.forall

theorem combine_perturb (t : ℝ) :
    (A.combine B).perturb t = A.perturb t ∩ B.perturb t := by
  ext x
  rw [mem_inter_iff,perturb_iff,perturb_iff,perturb_iff]
  exact Sum.forall

omit [CompactSpace ι] [CompactSpace κ] [Nonempty ι] [Nonempty κ] in
theorem combine_base (ha : Window A.body) (hb : Window B.body) :
    Window (A.combine B).body := by
  rw [combine_body]
  exact ha.inter hb

end geometry

variable [Nontrivial X] {A : CutFamily X ι}

theorem deriv (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window A.body) :
    HasDerivWithinAt (fun t => μ.real (A.perturb t))
      (-surface μ A.body (fun _ x => A.speed x)) (Ici 0) 0 := by
  let N := unitNormals μ hd
  rw [surface_eq N]
  apply right_deriv
  rw [perturb_zero]
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using
    variation N (continuous_const (y:=(1:ℝ)))

end CutFamily

namespace Test
open CutFamily
variable {f g : Test X}

def intersection (f g : Test X) (hk : Window K) (hl : Window L) :=
  (f.cut hk).combine (g.cut hl)

def loss (μ : Measure X) [μ.IsAddHaarMeasure] [Nontrivial X]
    (f g : Test X) (hk : Window K) (hl : Window L) :=
  surface μ (K ∩ L) (fun _ x => (intersection f g hk hl).speed x)

omit [MeasurableSpace X] [BorelSpace X] in
theorem intersection_body (f g : Test X) (hk : Window K) (hl : Window L) :
    (intersection f g hk hl).body = K ∩ L := by
  rw [intersection,combine_body,body,body]

variable [Nontrivial X]

theorem intersection_deriv (μ : Measure X) [μ.IsAddHaarMeasure]
    (f g : Test X) (hk : Window K) (hl : Window L) :
    HasDerivWithinAt (fun t => μ.real ((f.cut hk).perturb t ∩ (g.cut hl).perturb t))
      (-loss μ f g hk hl) (Ici 0) 0 := by
  have h := CutFamily.deriv μ (combine_base _ _ (f.base hk) (g.base hl))
  simp_rw [combine_perturb,combine_body,body] at h
  exact h

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] in
theorem intersection_le (hk : Window K) (hl : Window L) (f g : Test X) {x u : X}
    (hu : ‖u‖ = 1) (hx : ⟪u,x⟫ = ht K u) :
    f u x ≤ (intersection f g hk hl).speed x := by
  let i : Directions X := ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  exact le_speed (i:=Sum.inl i) (A:=intersection f g hk hl) (x:=x) (tight_eq.mpr hx)

omit [MeasurableSpace X] [BorelSpace X] in
theorem intersection_speed_nonneg (hk : Window K) (hl : Window L) (hf : f.Nonneg) (hg : g.Nonneg)
    {x w : X} (hr : (intersection f g hk hl).Regular x w) :
    0 ≤ (intersection f g hk hl).speed x := by
  have hb : Window (intersection f g hk hl).body := combine_base _ _ (f.base hk) (g.base hl)
  obtain ⟨i,_,he⟩ := hr.maximizer hb
  rw [he]
  cases i with
  | inl u => exact hf u (mem_sphere_zero_iff_norm.mp u.property) _
  | inr u => exact hg u (mem_sphere_zero_iff_norm.mp u.property) _

end Test

end Paper
end
