module

public import Paper.CechDescent
public import Paper.ShelteredCenters
public import Paper.MissingDirection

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

open DeRham
/-! ## The Euler obstruction in degrees below the dimension of the sphere -/

def InteriorCycle (p : ℕ) (f : X → ℝ) (S W : Set X) : Prop :=
  IsCompact S ∧ IsOpen W ∧ patch f ⊆ W ∧ Detected p S W ∧
  ∀ x ∈ S, x ≠ 0 ∧ 0 < f x ∧ ∀ t ∈ Icc (0:ℝ) 1, x+t • (‖x‖⁻¹ • x-x) ∈ W

theorem lift (U : Rotation X N) (hi : ∀ g x, f (U.move g x) = f x)
    (h : Regular f) (hs : IsCompact (patch f)) (hn : (patch f).Nonempty) :
    ∃ p S W, InteriorCycle p f S W := by
  obtain ⟨a,ha,hc⟩ := centers h hs
  obtain ⟨r,hd,hb,hr,hr'⟩ := (hc.and ((sheltered h ha).and
    ((eventually_mem_set.mpr (self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0))).and
      (eventually_lt_nhds zero_lt_one |>.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))))).exists
  obtain ⟨E,hE,hv,hh,he⟩ := finite_net U hi hs hd
  obtain ⟨y,hy⟩ := hn
  obtain ⟨x,hx,_⟩ := he y hy
  let : Fintype E := hE.fintype
  let : Nonempty E := ⟨⟨x,hx⟩⟩
  let : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  let A : Nerve.Caps X E := ⟨Subtype.val,Subtype.val_injective,r,hr,
    fun i => hr'.le.trans_eq (hh _ i.property).1.symm⟩
  let e : ZMod N → E ↪ E := fun g =>
    ⟨fun i => ⟨U.move g i.val,hv g _ i.property⟩,fun _ _ he =>
      Subtype.ext ((U.move g).injective (congrArg Subtype.val he))⟩
  have hk : IsCompact (thick f r) := hs.add (isCompact_closedBall _ _)
  have ht : thick f r ⊆ A.space := cover hr he
  obtain ⟨p,W,hw,hW,_,hT⟩ := A.equivariant hk ht U e (fun _ _ => rfl)
  refine ⟨p,A.core,W,A.compact,hw,fun y hy => hW (thick_mem hy ?_),hT,?_⟩
  · rw [dist_self]
    exact div_nonneg (show 0 < r from hr).le (by norm_num)
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  have hu : range A.c ⊆ E := by rintro _ ⟨j,rfl⟩;exact j.property
  have hz' : Safe f r z := hb E hh i.val i.property z
    (convexHull_mono (inter_subset_inter_left _ hu) (A.nearby i hi))
  obtain ⟨hn,_,ht'⟩ := homotopy h hr' hz'
  exact ⟨hn,hz'.2.2,fun t h => hW (ht' t h)⟩

theorem below_top {p : ℕ} {W : Set X} (h : Regular f) (hd : 1 < d)
    (he : ‖y‖ = 1) (hy : f y < 0) (hh : InteriorCycle p f S W) : p < d-1 := by
  obtain ⟨hs,_,_,ht,hi⟩ := hh
  refine SphereChart.dimension hd hs he (fun x hx => ⟨(hi x hx).1,?_⟩)
    (fun x hx => (hi x hx).2.2) ht
  intro he'
  have hu := h.2.2 _ (hi x hx).1
  rw [he'] at hu
  exact hy.not_ge (hu.symm ▸ (hi x hx).2.1.le)

end Collar
end Paper
end
