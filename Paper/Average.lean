module

public import Paper.RotateBoundary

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Test

/-! ## Averaging three convex tests over the cyclic group -/

variable {N : ℕ} [NeZero N] {U : Rotation X N} {f g h : Test X}

section geometry
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

def rotate {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : Test Y) (e : X ≃ₗᵢ[ℝ] Y) : Test X where
  val u x := f (e u) (e x)
  cont := f.eval_cont (e.continuous.comp (continuous_subtype_val.comp continuous_fst))
    (e.continuous.comp continuous_snd) (fun p =>
      (e.norm_map _).trans (mem_sphere_zero_iff_norm.mp p.1.property))
  convex u hu := (f.convex _ ((e.norm_map u).trans hu)).comp_linearMap e.toLinearMap
  sign u hu := by
    rcases f.sign _ ((e.norm_map u).trans hu) with h|h
    · exact Or.inl (fun _ => h _)
    exact Or.inr (fun x => (h _).trans (h _).symm)

def avg (U : Rotation X N) (hf : f.Nonneg) : Test X where
  val u x := (N:ℝ)⁻¹ * ∑ i : ZMod N, f (U.move i u) (U.move i x)
  cont := continuous_const.mul (continuous_finsetSum _ fun i _ => (f.rotate (U.move i)).cont)
  convex u hu := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    have h (i : ZMod N) := ((f.rotate (U.move i)).convex u hu).2
      (mem_univ x) (mem_univ y) ha hb hab
    have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
    simp only [rotate,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at he
    exact (mul_le_mul_of_nonneg_left he
      (show 0 ≤ (N:ℝ)⁻¹ by positivity)).trans_eq (by simp only [smul_eq_mul];ring)
  sign u hu := Or.inl fun x => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hf _ (((U.move i).norm_map _).trans hu) _)

theorem avg_nonneg (U : Rotation X N) (hf : f.Nonneg) : (avg U hf).Nonneg :=
  fun u hu _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hf _ (((U.move i).norm_map u).trans hu) _)

theorem avg_eq (U : Rotation X N) (hf : f.Nonneg) (u x : X) :
    avg U hf u x = (N:ℝ)⁻¹ * ∑ i : ZMod N, f (U.move i u) (U.move i x) := rfl

theorem avg_invariant (U : Rotation X N) (hf : f.Nonneg) (i : ZMod N) (u x : X) :
    avg U hf (U.move i u) (U.move i x) = avg U hf u x := by
  simp only [avg_eq,← U.add]
  exact congrArg ((N:ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight i)
    (fun j => f (U.move j u) (U.move j x)))

theorem Compatible.average (h₀ : Compatible K L f g h) (hk : U.Invariant K) (hl : U.Invariant L)
    (hf : f.Nonneg) (hg : g.Nonneg) (hh : h.Nonneg) :
    Compatible K L (avg U hf) (avg U hg) (avg U hh) := by
  intro u hu x hx y hy
  simp only [avg_eq,← mul_add,← Finset.sum_add_distrib,map_add]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
  exact fun i _ => h₀ _ (((U.move i).norm_map _).trans hu) _ (hk.mem i hx) _ (hl.mem i hy)

end geometry

variable [Nontrivial X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem avg_perturb (h : U.Invariant D) (hd : Window D) (hf : f.Nonneg) (t : ℝ) :
    U.Invariant (((avg U hf).cut hd).perturb t) := by
  intro i
  have he (j : ZMod N) (x : X) (hx : x ∈ ((avg U hf).cut hd).perturb t) :
      U.move j x ∈ ((avg U hf).cut hd).perturb t := by
    rw [cut_iff] at hx ⊢
    intro u hu
    obtain ⟨v,rfl⟩ := (U.move j).surjective u
    rw [(U.move j).norm_map] at hu
    rw [(U.move j).inner_map_map,h.height,avg_invariant]
    exact hx v hu
  refine Subset.antisymm (image_subset_iff.mpr (fun _ hx => he _ _ hx)) ?_
  intro x hx
  exact ⟨_,he (-i) x hx,by rw [← U.add,add_neg_cancel,U.zero]⟩

theorem avg_surface (hD : U.Invariant D) (hd : Window D) (hf : f.Nonneg) :
    surface volume D (avg U hf).val = surface volume D f.val := by
  let G : ZMod N → X → X → ℝ := fun i => (f.rotate (U.move i)).val
  have hi (i) := (f.rotate (U.move i)).integrable (unitNormals volume hd)
  have he (i) : surface volume D (G i) = surface volume D f.val := hD.surface hd _ i
  change surface volume D (fun u x => (N:ℝ)⁻¹ * ∑ i, G i u x) = _
  rw [surface_const_mul volume hd,surface_sum hd G hi]
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

theorem avg_restriction (hD : U.Invariant D) (hd : Window D) {O : Set X}
    (hO : U.Invariant O) (ho : MeasurableSet O) (hf : f.Nonneg) :
    surface volume D (fun w => O.indicator (avg U hf w)) =
      surface volume D (fun w => O.indicator (f w)) := by
  let G : ZMod N → X → X → ℝ := fun i w => O.indicator (f.rotate (U.move i) w)
  have hi (i) : BoundaryInt (unitNormals volume hd) (G i) :=
    restricted_integrable _ ((f.rotate (U.move i)).integrable _) ho
  have he (i) : surface volume D (G i) = surface volume D (fun w => O.indicator (f w)) := by
    refine Eq.trans ?_ (hD.surface hd _ i)
    apply surface_congr hd
    intro u _ x _
    unfold G
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx,indicator_of_mem ((hO.iff i x).mpr hx)];rfl
    rw [indicator_of_notMem hx,indicator_of_notMem (mt (hO.iff i x).mp hx)]
  have hj : (fun w => O.indicator (avg U hf w)) =
      (fun w x => (N:ℝ)⁻¹ * ∑ i, G i w x) := by
    funext w x
    by_cases hx : x ∈ O
    · simp only [G,indicator_of_mem hx,avg_eq,rotate]
    simp only [G,indicator_of_notMem hx,Finset.sum_const_zero,mul_zero]
  rw [hj,surface_const_mul volume hd,surface_sum hd G hi]
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

end Test

end Paper
end
