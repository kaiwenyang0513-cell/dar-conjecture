module

public import Paper.ContactFamily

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

namespace Collar
open Metric ConvexVol.Radial
open scoped ContDiff
variable {N : ℕ} [NeZero N] {U : Rotation X N} {x y c : X} {r a b ε : ℝ}
    {S : Set X} {f : X → ℝ}
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Uniform affine estimates near a compact regular level -/

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem tube {Y : Type*} {l : Filter Y} {P : X → Y → Prop} (hs : IsCompact S)
    (h : ∀ x ∈ S, ∀ᶠ z : X × Y in 𝓝 x ×ˢ l, P z.1 z.2) :
    ∀ᶠ y in l, ∀ x ∈ S, P x y := by
  obtain ⟨A,hA,B,hB,hi⟩ := Filter.mem_prod_iff.mp
    (hs.mem_nhdsSet_prod_of_forall (s:={z : X × Y | P z.1 z.2}) h)
  filter_upwards [hB] with y hy x hx
  exact hi (a:=(x,y)) ⟨subset_of_mem_nhdsSet hA hx,hy⟩

def Approximates (f : X → ℝ) (r ε : ℝ) (c : X) :=
    ∃ L : X →L[ℝ] ℝ, ∀ y ∈ ball c (2*r), |f y - f c - L (y-c)| ≤ ε*r

omit [FiniteDimensional ℝ X] in
theorem uniform (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ c ∈ S, Approximates f r ε c := by
  apply tube hs
  intro x hx
  let L := fderiv ℝ f x
  have hd : HasStrictFDerivAt f L x := (hf x hx).hasStrictFDerivAt one_ne_zero
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp (hd.isLittleO.def (half_pos he))
  have h₁ : ∀ᶠ c in 𝓝 x, dist c x < δ/2 := ball_mem_nhds _ (half_pos hδ)
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), r < δ/4 := mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity))
  filter_upwards [h₁.prod_mk h₂] with z hz
  obtain ⟨hc,hr⟩ := hz
  refine ⟨L,fun y hy => ?_⟩
  rw [mem_ball] at hy
  have hh : (y,z.1) ∈ ball (x,x) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(dist_triangle _ z.1 _).trans_lt (by dsimp;linarith),by dsimp;linarith⟩
  have ht : ‖f y - f z.1 - L (y - z.1)‖ ≤ ε/2 * ‖y-z.1‖ := hi hh
  rw [Real.norm_eq_abs,← dist_eq_norm] at ht
  exact ht.trans (by nlinarith)

omit [FiniteDimensional ℝ X] in
theorem lower_hull (h : Approximates f r ε c) (hs : S ⊆ ball c (2*r))
    (hf : ∀ x ∈ S, a ≤ f x) (hx : x ∈ convexHull ℝ S) : a-2*ε*r ≤ f x := by
  obtain ⟨L,hL⟩ := h
  have hi : S ⊆ {z | a-ε*r ≤ f c + L (z-c)} := by
    intro y hy
    exact show a-ε*r ≤ f c + L (y-c) by linarith [hf y hy,(abs_le.mp (hL y (hs hy))).2]
  have hv : Convex ℝ {z | a-ε*r ≤ f c + L (z-c)} := by
    intro y hy z hz u v hu hv huv
    change a-ε*r ≤ f c + L (y-c) at hy
    change a-ε*r ≤ f c + L (z-c) at hz
    change a-ε*r ≤ f c + L (u • y + v • z - c)
    rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rw [map_sub] at hy hz
    linarith [mul_le_mul_of_nonneg_left hy hu,mul_le_mul_of_nonneg_left hz hv,
      congrArg (fun t => t*(a-ε*r-f c+L c)) huv]
  have ht : a-ε*r ≤ f c + L (x-c) := convexHull_min hi hv hx
  linarith [(abs_le.mp (hL x (convexHull_min hs (convex_ball _ _) hx))).1]

end Collar
end Paper
end
