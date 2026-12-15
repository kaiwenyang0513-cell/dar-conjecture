module

public import Paper.SmoothExtension
public import Paper.SphereDifferential
public import Paper.ContactNerve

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

namespace DeRham
open Sections ContinuousAlternatingMap
open scoped ContDiff
variable {x y : X} {S W V : Set X} {p : ℕ} {a b : Smooth X p} {T : Current X p}
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Reduced de Rham periods on the open spherical domain

Only tangent components enter. A primitive can be defined on any
neighbourhood of the domain. In degree zero it is a single constant.
-/

def SameTangent (S : Set X) (a b : X → Form X p) :=
  ∀ x ∈ S, ∀ v : Fin p → X, (∀ i, ⟪x,v i⟫ = 0) → a x v = b x v

def Tangential (T : Current X p) (S : Set X) :=
  ∀ a b : Smooth X p, SameTangent S a.val b.val → T a = T b

def ReducedExact (V : Set X) : {k : ℕ} → Smooth X k → Prop
  | 0, a => ∃ c : ℝ, SameTangent V a.val (c • one X).val
  | k+1, a => ∃ (U : Set X) (b : X → Form X k), IsOpen U ∧ V ⊆ U ∧
      (∀ x ∈ U, ContDiffAt ℝ ∞ b x) ∧ SameTangent V a.val (extDeriv b)

structure Period (V W S : Set X) (a : Smooth X p) (T : Current X p) : Prop where
  near : IsOpen W
  closed : ClosedOn a W
  compact : IsCompact S
  inside : S ⊆ V
  bounded : T.BoundedOn S
  tangent : Tangential T S
  cycle : T.Cycle
  nonzero : 0 < T a

theorem Period.not_exact (h : Period V W S a T) : ¬ReducedExact V a := by
  intro he
  apply h.nonzero.ne'
  cases p with
  | zero =>
    obtain ⟨c,hc⟩ := he
    have he := h.tangent a (c • one X) (fun x hx => hc x (h.inside hx))
    have hz : T (one X) = 0 := h.cycle
    rw [he,_root_.map_smul,hz,smul_zero]
  | succ k =>
    obtain ⟨U,b,hu,hv,hb,hc⟩ := he
    obtain ⟨g,hg,hg'⟩ := extension h.compact hu (h.inside.trans hv) hb
    let q : Smooth X k := ⟨g,hg⟩
    have hh : SameTangent S a.val (exterior q).val := by
      intro x hx v ht
      rw [exterior_apply,show q.val = g from rfl,(hg' x hx).extDeriv_eq]
      exact hc _ (h.inside hx) v ht
    exact (h.tangent _ _ hh).trans (h.cycle q)

theorem regular_unit (hs : IsCompact S) (hi : ∀ x ∈ S, x ≠ 0) :
    ∃ g : X → X, ContDiff ℝ ∞ g ∧ ∀ x ∈ S, g =ᶠ[𝓝 x] unitize :=
  extension hs (isOpen_ne_fun continuous_id continuous_const) (fun x hx => hi x hx)
    (fun _ hx => ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)

theorem Current.BoundedOn.spherical {g : X → X} (h : T.BoundedOn S)
    (hg : ContDiff ℝ ∞ g) (hi : ∀ x ∈ S, x ≠ 0) (he : ∀ x ∈ S, g =ᶠ[𝓝 x] unitize) :
    Tangential (Current.push g hg T) (g '' S) := by
  intro a b hab
  apply h.congr (a:=pull g hg a) (b:=pull g hg b)
  intro x hx
  ext v
  rw [pull_apply,pull_apply]
  refine hab _ (mem_image_of_mem _ hx) (fderiv ℝ g x ∘ v) ?_
  intro i
  have hn := hi _ hx
  rw [Function.comp_apply,(he x hx).eq_of_nhds,(he x hx).fderiv_eq,(unit_derivative hn).fderiv,
    _root_.smul_apply,real_inner_smul_right,tangent_orthogonal (show ‖unitize x‖ = 1 from Collar.unit hn),mul_zero]

end DeRham
end Paper
end
