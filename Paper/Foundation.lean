module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-! # Geometric preliminaries
Compact convex bodies, support functions, centroid and overlap.
Only Mathlib is imported. The elementary lemmas are adapted from
the local geometry library supplied with the earlier Dar project.
This file contains no Dar-type bound or equality classification. -/
section PartCaps

/-! Basic facts on closed caps, for arbitrary covectors and depths. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Caps

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {D H : Set X} {e v x y : X} {a b : ℝ}

structure Solid (D : Set X) : Prop where
  compact : IsCompact D
  convex : Convex ℝ D
  full : (interior D).Nonempty

def ht (D : Set X) (e : X) := sSup ((fun x => ⟪e,x⟫) '' D)
theorem Solid.ne (hD : Solid D) : D.Nonempty := hD.full.mono interior_subset

theorem Solid.continuous (hD : Solid D) : Continuous (ht D) :=
  hD.compact.continuous_sSup (f := fun e x => ⟪e,x⟫) (continuous_fst.inner continuous_snd)

theorem Solid.le (hD : Solid D) (e : X) (hx : x ∈ D) : ⟪e,x⟫ ≤ ht D e :=
  le_csSup (hD.compact.bddAbove_image (continuous_const.inner continuous_id).continuousOn)
    (mem_image_of_mem _ hx)

theorem Solid.attains (hD : Solid D) (e : X) : ∃ x ∈ D, ⟪e,x⟫ = ht D e := by
  obtain ⟨x,hx,hmax⟩ := hD.compact.exists_isMaxOn hD.ne
    (show Continuous (fun z => ⟪e,z⟫) by fun_prop).continuousOn
  refine ⟨x,hx,le_antisymm (hD.le _ hx) (csSup_le (hD.ne.image _) ?_)⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hmax hy

theorem Solid.hom (hD : Solid D) (ha : 0 ≤ a) (e : X) : ht D (a • e) = a * ht D e := by
  obtain ⟨x,hx,he⟩ := hD.attains e
  obtain ⟨y,hy,he'⟩ := hD.attains (a • e)
  have hu := hD.le (a • e) hx
  rw [real_inner_smul_left,he] at hu
  refine le_antisymm ?_ hu
  rw [← he',real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hD.le e hy) ha

theorem Solid.subadd (hD : Solid D) (u v : X) : ht D (u+v) ≤ ht D u + ht D v := by
  obtain ⟨x,hx,he⟩ := hD.attains (u+v)
  rw [← he,inner_add_left]
  exact add_le_add (hD.le _ hx) (hD.le _ hx)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ X] [BorelSpace X] in
theorem Solid.pos (hD : Solid D) (μ : Measure X) [μ.IsAddHaarMeasure] : 0 < μ.real D :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos μ hD.full).trans_le
    (measure_mono interior_subset)).ne' hD.compact.measure_lt_top.ne

theorem solid_of_pos (hc : IsCompact D) (hv : Convex ℝ D) (hp : 0 < μ.real D) : Solid D := by
  refine ⟨hc,hv,?_⟩
  rw [hv.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hn
  have hz := measure_mono_null (subset_affineSpan ℝ D) (μ.addHaar_affineSubspace _ hn)
  simp [measureReal_def,hz] at hp

def overlap (μ : Measure X) (D H : Set X) : ℝ := ⨆ z : X, μ.real (D ∩ (z +ᵥ H))
end Caps
end ConvexVol
end

end PartCaps

namespace ConvexVol.Pencil

def subadd {E : Type*} [Add E] (f : E → ℝ) : Prop := ∀ x y, f (x + y) ≤ f x + f y

end ConvexVol.Pencil

section PartRepresent

/-!
Support functions on a Euclidean space. Finite sublinear functions
give compact convex sets, which may be lower dimensional.
-/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace SupportSets
open Caps Pencil

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {D H : Set X} {f g : X → ℝ} {a : ℝ}

def Hom (f : X → ℝ) := ∀ a : ℝ, 0 ≤ a → ∀ x, f (a • x) = a * f x

def window (f : X → ℝ) : Set X := {y | ∀ x : X, ⟪x,y⟫ ≤ f x}

structure Represents (D : Set X) (f : X → ℝ) : Prop where
  compact : IsCompact D
  convex : Convex ℝ D
  upper : ∀ x, ∀ y ∈ D, ⟪x,y⟫ ≤ f x
  attains : ∀ x, ∃ y ∈ D, ⟪x,y⟫ = f x

theorem represents_solid (h : Solid D) : Represents D (ht D) :=
  ⟨h.compact,h.convex,fun x _ hy => h.le x hy,h.attains⟩

theorem Represents.ne (h : Represents D f) : D.Nonempty := by
  obtain ⟨y,hy,_⟩ := h.attains 0
  exact ⟨y,hy⟩

theorem Represents.height (h : Represents D f) : ht D = f := by
  ext x
  obtain ⟨y,hy,he⟩ := h.attains x
  apply IsGreatest.csSup_eq
  refine ⟨⟨y,hy,he⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h.upper _ _ hz

theorem Represents.sum (h : Represents D f) (h' : Represents H g) :
    Represents (D+H) (fun x => f x + g x) := by
  refine ⟨h.compact.add h'.compact,h.convex.add h'.convex,?_,?_⟩
  · rintro x _ ⟨y,hy,z,hz,rfl⟩
    rw [inner_add_right]
    exact add_le_add (h.upper _ _ hy) (h'.upper _ _ hz)
  · intro x
    obtain ⟨y,hy,he⟩ := h.attains x
    obtain ⟨z,hz,he'⟩ := h'.attains x
    exact ⟨_,add_mem_add hy hz,by rw [inner_add_right,he,he']⟩

theorem Represents.scale (h : Represents D f) (ha : 0 ≤ a) :
    Represents (a • D) (fun x => a * f x) := by
  refine ⟨h.compact.smul a,h.convex.smul a,?_,?_⟩
  · rintro x _ ⟨y,hy,rfl⟩
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (h.upper _ _ hy) ha
  · intro x
    obtain ⟨y,hy,he⟩ := h.attains x
    exact ⟨a • y,mem_smul_set.mpr ⟨y,hy,rfl⟩,by rw [real_inner_smul_right,he]⟩

theorem Hom.zero (h : Hom f) : f 0 = 0 := by simpa using h 0 le_rfl 0

theorem Hom.line (h : Hom f) (hs : subadd f) (x : X) (a : ℝ) : a * f x ≤ f (a • x) := by
  rcases le_total 0 a with ha|ha
  · exact (h a ha x).ge
  · have hh := hs (a • x) ((-a) • x)
    rw [← add_smul,add_neg_cancel,zero_smul,h.zero] at hh
    rw [h (-a) (by linarith)] at hh
    linarith

theorem Hom.linear_at (h : Hom f) (hs : subadd f) (x : X) :
    ∃ φ : X →ₗ[ℝ] ℝ, φ x = f x ∧ ∀ z, φ z ≤ f z := by
  have hl : ∀ c : ℝ, c • x = 0 → c • f x = 0 := by
    intro c hc
    rcases smul_eq_zero.mp hc with h'|h'
    · rw [h',zero_smul]
    · rw [h',h.zero,smul_zero]
  let L : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' x (f x) hl
  have hp : ∀ z : L.domain, L z ≤ f z := by
    rintro ⟨z,hz⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    unfold L
    rw [LinearPMap.mkSpanSingleton'_apply]
    exact h.line hs _ _
  obtain ⟨φ,hφ,hle⟩ := exists_extension_of_le_sublinear L f (fun c hc => h c hc.le) hs hp
  refine ⟨φ,?_,hle⟩
  have hx : x ∈ L.domain := Submodule.mem_span_singleton_self _
  exact (hφ ⟨x,hx⟩).trans (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)

variable [FiniteDimensional ℝ X]

theorem compact_window (hc : Continuous f) : IsCompact (window f) := by
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · have he : window f = ⋂ x : X, {y | ⟪x,y⟫ ≤ f x} := by
      ext; simp [window]
    rw [he]
    exact isClosed_iInter (fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) 1).bddAbove_image hc.continuousOn
  apply (isBounded_iff_subset_closedBall 0).mpr
  refine ⟨max 0 C,?_⟩
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  by_cases hz : y = 0
  · simp [hz]
  apply le_max_of_le_right
  have hp := norm_pos_iff.mpr hz
  let u := ‖y‖⁻¹ • y
  have hu : u ∈ closedBall (0 : X) 1 := by
    rw [mem_closedBall,dist_zero_right]
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have he : ⟪u,y⟫ = ‖y‖ := by
    unfold u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
      inv_mul_cancel₀ hp.ne',one_mul]
  exact he.ge.trans ((hy u).trans (hC (mem_image_of_mem f hu)))

theorem represent (hc : Continuous f) (hh : Hom f) (hs : subadd f) : Represents (window f) f := by
  refine ⟨compact_window hc,?_,fun x _ hy => hy x,?_⟩
  · intro x hx y hy a b ha hb hab z
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have he : a * f z + b * f z = f z := by rw [← add_mul,hab,one_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx z) ha)
      (mul_le_mul_of_nonneg_left (hy z) hb)).trans_eq he
  · intro x
    obtain ⟨φ,hφ,hle⟩ := hh.linear_at hs x
    let y := (InnerProductSpace.toDual ℝ X).symm (LinearMap.toContinuousLinearMap φ)
    have he : ∀ z : X, ⟪z,y⟫ = φ z := by
      intro z
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    exact ⟨y,fun z => (he z).trans_le (hle z),(he x).trans hφ⟩

theorem Represents.eq_window (h : Represents D f) : D = window f := by
  refine Subset.antisymm (fun y hy x => h.upper x y hy) ?_
  intro y hy
  by_contra hn
  obtain ⟨φ,a,ha,hφ⟩ := geometric_hahn_banach_closed_point h.convex h.compact.isClosed hn
  let u := (InnerProductSpace.toDual ℝ X).symm φ
  have he : ∀ z : X, ⟪u,z⟫ = φ z := fun _ => InnerProductSpace.toDual_symm_apply
  obtain ⟨z,hz,ht⟩ := h.attains u
  have hh := hy u
  rw [he] at hh ht
  exact (not_le_of_gt (ha z hz)) (hφ.le.trans (hh.trans ht.ge))

theorem Represents.unique (h : Represents D f) (h' : Represents H f) : D = H :=
  h.eq_window.trans h'.eq_window.symm

end SupportSets
end ConvexVol
end

end PartRepresent
section PartTilt

/-! Optimized exponential integrals on convex bodies. -/
open MeasureTheory Set Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal
noncomputable section
namespace ConvexVol
namespace Tilt
open Caps

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K L : Set X} {a : ℝ}

structure Window (K : Set X) : Prop extends Solid K where
  zero : (0 : X) ∈ interior K

theorem Window.inter (hK : Window K) (hL : Window L) : Window (K ∩ L) := by
  have hz : (0 : X) ∈ interior (K ∩ L) := by rw [interior_inter]; exact ⟨hK.zero,hL.zero⟩
  exact ⟨⟨hK.compact.inter hL.compact,hK.convex.inter hL.convex,⟨0,hz⟩⟩,hz⟩

theorem Window.smul (hK : Window K) (ha : 0 < a) : Window (a • K) := by
  have hz : (0 : X) ∈ interior (a • K) := by
    rw [interior_smul₀ ha.ne']
    exact mem_smul_set.mpr ⟨0,hK.zero,smul_zero _⟩
  exact ⟨⟨hK.compact.smul a,hK.convex.smul a,⟨0,hz⟩⟩,hz⟩

theorem Window.add (hK : Window K) (hL : Window L) : Window (K + L) := by
  have h : K ⊆ K + L := fun x hx => mem_add.mpr ⟨x,hx,0,interior_subset hL.zero,add_zero _⟩
  exact ⟨⟨hK.compact.add hL.compact,hK.convex.add hL.convex,⟨0,interior_mono h hK.zero⟩⟩,
    interior_mono h hK.zero⟩

variable [MeasurableSpace X] {μ : Measure X}
def psi (μ : Measure X) (K : Set X) :=
  ⨅ θ : X, ∫ x in K, Real.exp ⟪θ,x⟫ ∂μ

theorem nonneg (μ : Measure X) (K : Set X) : 0 ≤ psi μ K :=
  le_ciInf fun _ => integral_nonneg fun _ => (Real.exp_pos _).le

theorem le_tilt (μ : Measure X) (K : Set X) (θ : X) :
    psi μ K ≤ ∫ x in K, Real.exp ⟪θ,x⟫ ∂μ :=
  ciInf_le ⟨0,forall_mem_range.mpr (fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)⟩ θ

theorem le_volume (μ : Measure X) (K : Set X) : psi μ K ≤ μ.real K := by
  simpa only [inner_zero_left,Real.exp_zero,setIntegral_const,smul_eq_mul,mul_one] using
    le_tilt μ K 0

variable [BorelSpace X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]
local notation "n" => Module.finrank ℝ X

theorem scale (μ : Measure X) [μ.IsAddHaarMeasure] (K : Set X) (ha : 0 < a) :
    psi μ (a • K) = a^n * psi μ K := by
  have hs : Function.Surjective (fun θ : X => a • θ) :=
    fun w => ⟨a⁻¹ • w,smul_inv_smul₀ ha.ne' _⟩
  unfold psi
  rw [← hs.iInf_comp (fun θ : X => ∫ x in K, Real.exp ⟪θ,x⟫ ∂μ),
    Real.mul_iInf_of_nonneg (pow_nonneg ha.le _)]
  apply iInf_congr
  intro θ
  simp only [real_inner_smul_left,← real_inner_smul_right]
  rw [μ.setIntegral_comp_smul_of_pos (fun v => Real.exp ⟪θ,v⟫) K ha,smul_eq_mul,
     mul_inv_cancel_left₀ (pow_pos ha n).ne']

theorem at_zero (hK : IsCompact K) (hc : ∫ x in K, x ∂μ = (0 : X)) :
    psi μ K = μ.real K := by
  apply le_antisymm (le_volume _ _)
  apply le_ciInf
  intro θ
  have hx : Integrable (fun x => x) (μ.restrict K) :=
    continuous_id.continuousOn.integrableOn_compact hK
  have hf : Integrable (fun x => ⟪θ,x⟫) (μ.restrict K) := hx.const_inner θ
  have hg : Integrable (fun _ => (1:ℝ)) (μ.restrict K) :=
    continuous_const.continuousOn.integrableOn_compact hK
  have he : Integrable (fun x => Real.exp ⟪θ,x⟫) (μ.restrict K) :=
    ((continuous_const.inner continuous_id).rexp).continuousOn.integrableOn_compact hK
  have hle := integral_mono (hf.add hg) he (fun x => Real.add_one_le_exp _)
  simp only [Pi.add_apply] at hle
  rwa [integral_add hf hg, integral_inner (𝕜 := ℝ) hx θ,hc,inner_zero_right,zero_add,
    setIntegral_const,smul_eq_mul,mul_one] at hle

theorem centroid (μ : Measure X) [μ.IsAddHaarMeasure] (hK : Solid K) :
    (⨍ x in K, x ∂μ) ∈ interior K := by
  let := isFiniteMeasure_restrict.mpr (hK.compact.measure_lt_top (μ := μ)).ne
  have hi : Integrable (fun x => x) (μ.restrict K) :=
    continuous_id.continuousOn.integrableOn_compact hK.compact
  obtain ⟨x,hx⟩ := hK.full
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds hx)
  have hs := hb.trans (interior_subset (s := K))
  have hm : (μ.restrict K) (Metric.closedBall x r) ≠ 0 := by
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,inter_eq_self_of_subset_left hs]
    exact (Metric.measure_closedBall_pos μ x hr).ne'
  apply hK.convex.average_mem_interior_of_set hm (ae_restrict_mem hK.compact.measurableSet) hi
  apply hb
  apply (convex_closedBall x r).set_average_mem Metric.isClosed_closedBall hm
    (measure_ne_top _ _)
  · exact ae_restrict_mem Metric.isClosed_closedBall.measurableSet
  · exact hi.integrableOn

structure Centered (μ : Measure X) (K : Set X) : Prop extends Window K where
  mean : ∫ x in K, x ∂μ = (0 : X)

theorem Centered.eq_vol (hc : Centered μ K) : psi μ K = μ.real K :=
  at_zero hc.compact hc.mean

end Tilt
end ConvexVol
end

end PartTilt

open MeasureTheory Set
open scoped Pointwise
noncomputable section
namespace ConvexVol.Sharp
open Caps
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {K L : Set X}
omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem overlap_limits (μ : Measure X) [μ.IsAddHaarMeasure] (hK : IsCompact K) (hL : IsCompact L)
    (hk : (interior K).Nonempty) (hl : (interior L).Nonempty) :
    0 < overlap μ K L ∧ overlap μ K L ≤ μ.real K ∧ overlap μ K L ≤ μ.real L := by
  have hu : ∀ z : X, μ.real (K ∩ (z +ᵥ L)) ≤ μ.real K :=
    fun _ => measureReal_mono inter_subset_left hK.measure_lt_top.ne
  refine ⟨?_,ciSup_le hu,ciSup_le (fun z => ?_)⟩
  · obtain ⟨x,hx⟩ := hk
    obtain ⟨y,hy⟩ := hl
    let z := x-y
    have hw : x ∈ z +ᵥ interior L := mem_vadd_set.mpr ⟨y,hy,sub_add_cancel _ _⟩
    have hpos := (isOpen_interior.inter (isOpen_interior.vadd z)).measure_pos μ ⟨x,hx,hw⟩
    have hp : 0 < μ (K ∩ (z +ᵥ L)) := hpos.trans_le
      (measure_mono (inter_subset_inter interior_subset (vadd_set_mono interior_subset)))
    have hpos' : 0 < μ.real (K ∩ (z +ᵥ L)) :=
      ENNReal.toReal_pos hp.ne' (hK.inter (hL.vadd z)).measure_lt_top.ne
    exact hpos'.trans_le (le_ciSup ⟨_,forall_mem_range.mpr hu⟩ z)
  · have he : μ.real (z +ᵥ L) = μ.real L := by rw [measureReal_def,measure_vadd]; rfl
    exact (measureReal_mono inter_subset_right (hL.vadd z).measure_lt_top.ne).trans_eq he

end ConvexVol.Sharp
end

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Tilt
open Caps Sharp
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K L U V : Set X} {p t : ℝ}

omit [InnerProductSpace ℝ X] in
theorem translate_sum (K L : Set X) (c e : X) :
    (c +ᵥ K) + (e +ᵥ L) = (c+e) +ᵥ (K+L) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    exact mem_vadd_set.mpr ⟨_,add_mem_add hu hv,by
      change c+e+(u+v)=c+u+(e+v)
      abel⟩
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact mem_add.mpr ⟨_,mem_vadd_set.mpr ⟨u,hu,rfl⟩,_,mem_vadd_set.mpr ⟨v,hv,rfl⟩,by
      change c+u+(e+v)=c+e+(u+v)
      abel⟩

variable [MeasurableSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
omit [InnerProductSpace ℝ X] in
theorem vol_translate [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] (K : Set X) (c : X) :
    μ.real (c +ᵥ K) = μ.real K := by rw [measureReal_def,measure_vadd]; rfl

variable [BorelSpace X] [FiniteDimensional ℝ X]
local notation "n" => Module.finrank ℝ X

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem overlap_translate (μ : Measure X) [μ.IsAddHaarMeasure] (K L : Set X) (c e : X) :
    overlap μ (c +ᵥ K) (e +ᵥ L) = overlap μ K L := by
  have hs : Function.Surjective (fun z : X => z+e-c) := fun x => ⟨x+c-e,by dsimp; abel⟩
  unfold overlap
  rw [← hs.iSup_comp (fun z : X => μ.real (K ∩ (z +ᵥ L)))]
  apply iSup_congr
  intro z
  conv => rhs; rw [← vol_translate μ _ c,vadd_set_inter,vadd_vadd]
  rw [vadd_vadd,add_sub_cancel]

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] [BorelSpace X] in
theorem inter_le_overlap (μ : Measure X) [μ.IsAddHaarMeasure] (hK : IsCompact K) (L : Set X) :
    μ.real (K ∩ L) ≤ overlap μ K L := by
  have hb : BddAbove (range (fun z : X => μ.real (K ∩ (z +ᵥ L)))) :=
    ⟨μ.real K,forall_mem_range.mpr (fun _ =>
      measureReal_mono inter_subset_left hK.measure_lt_top.ne)⟩
  simpa only [zero_vadd,overlap] using le_ciSup hb (0 : X)

omit [FiniteDimensional ℝ X] in
theorem mono (hL : IsCompact L) (hs : K ⊆ L) : psi μ K ≤ psi μ L := by
  refine le_ciInf (fun θ => (le_tilt μ K θ).trans ?_)
  exact setIntegral_mono_set
    ((continuous_const.inner continuous_id).rexp.continuousOn.integrableOn_compact hL)
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
    (Filter.Eventually.of_forall (fun _ h => hs h))
end Tilt
end ConvexVol
end
open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Tilt
open Caps Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ X] {K L : Set X}
    {μ : Measure X} [μ.IsAddHaarMeasure]
local notation "n" => Module.finrank ℝ X

theorem continuous_inter (μ : Measure X) [μ.IsAddHaarMeasure] (hk : IsCompact K) (hL : Solid L) :
    Continuous (fun z : X => μ.real (K ∩ (z +ᵥ L))) := by
  let F (z : X) := (z +ᵥ L).indicator (fun _ => (1:ℝ))
  have he : (fun z : X => μ.real (K ∩ (z +ᵥ L))) =
      (fun z : X => ∫ x in K, F z x ∂μ) := by
    ext z
    unfold F
    rw [setIntegral_indicator (hL.compact.vadd z).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  rw [he,continuous_iff_continuousAt]
  intro z
  have hb : Integrable (fun _ => (1:ℝ)) (μ.restrict K) :=
    continuous_const.continuousOn.integrableOn_compact hk
  apply continuousAt_of_dominated _ _ hb
  · have hnull : ∀ᵐ x ∂μ, x ∉ frontier (z +ᵥ L) := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using (hL.convex.vadd z).addHaar_frontier μ
    filter_upwards [ae_restrict_of_ae hnull] with x hx
    have hc : ContinuousAt (fun v : X => -v +ᵥ x) z := by fun_prop
    by_cases h : x ∈ z +ᵥ L
    · have hi : -z +ᵥ x ∈ interior L := by
        rw [← mem_vadd_set_iff_neg_vadd_mem,← interior_vadd]
        exact by_contra (fun hni => hx ⟨subset_closure h,hni⟩)
      apply (continuousAt_const (y := (1:ℝ))).congr
      filter_upwards [hc.eventually_mem (mem_interior_iff_mem_nhds.mp hi)] with v hv
      exact (indicator_of_mem (mem_vadd_set_iff_neg_vadd_mem.mpr hv) (fun _ => (1:ℝ))).symm
    · rw [mem_vadd_set_iff_neg_vadd_mem] at h
      apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [hc.eventually_mem (hL.compact.isClosed.isOpen_compl.mem_nhds h)] with v hv
      exact (indicator_of_notMem (mt mem_vadd_set_iff_neg_vadd_mem.mp hv) (fun _ => (1:ℝ))).symm
  · exact Eventually.of_forall (fun y =>
      (measurable_const.indicator (hL.compact.vadd y).measurableSet).aestronglyMeasurable)
  · refine Eventually.of_forall (fun y => Eventually.of_forall (fun x => ?_))
    exact (norm_indicator_le_norm_self (fun _ => (1:ℝ)) x).trans (le_of_eq norm_one)

theorem maximum (μ : Measure X) [μ.IsAddHaarMeasure] (hK : Solid K) (hL : Solid L) :
    ∃ z : X, μ.real (K ∩ (z +ᵥ L)) = overlap μ K L := by
  have hc : IsCompact (K-L) := by
    change IsCompact (image2 (· - ·) K L)
    rw [← image_prod]
    exact (hK.compact.prod hL.compact).image (continuous_fst.sub continuous_snd)
  obtain ⟨z,_,hz⟩ := hc.exists_isMaxOn (hK.ne.sub hL.ne)
    (continuous_inter μ hK.compact hL).continuousOn
  have hb : BddAbove (range (fun w : X => μ.real (K ∩ (w +ᵥ L)))) :=
    ⟨μ.real K,forall_mem_range.mpr (fun _ =>
      measureReal_mono inter_subset_left hK.compact.measure_lt_top.ne)⟩
  refine ⟨z,le_antisymm (le_ciSup hb z) (ciSup_le (fun w => ?_))⟩
  rcases (K ∩ (w +ᵥ L)).eq_empty_or_nonempty with h|h
  · rw [h,measureReal_empty]
    exact measureReal_nonneg
  · obtain ⟨_,hx,y,hy,rfl⟩ := h
    exact hz (mem_sub.mpr ⟨_,hx,y,hy,add_sub_cancel_right _ _⟩)

end Tilt
end ConvexVol
end
section PartMean

/-! The equality of the optimized and unweighted volumes detects
a vanishing first moment. -/
open MeasureTheory Set Filter Topology
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Tilt

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {K : Set X}

omit [FiniteDimensional ℝ X] in
theorem zero_direction (hk : IsCompact K) (h : psi μ K = μ.real K) (w : X) :
    ∫ x in K, ⟪w,x⟫ ∂μ = 0 := by
  let F := fun (a : ℝ) (x : X) => Real.exp (a * ⟪w,x⟫)
  let G := fun (a : ℝ) (x : X) => Real.exp (a * ⟪w,x⟫) * ⟪w,x⟫
  let B := fun x : X => Real.exp |⟪w,x⟫| * |⟪w,x⟫|
  have hf : ∀ t, Continuous (F t) := by intro; unfold F; fun_prop
  have hg : Continuous (G 0) := by unfold G; fun_prop
  have hb : Continuous B := by unfold B; fun_prop
  have hd : HasDerivAt (fun a => ∫ x in K, F a x ∂μ) (∫ x in K, G 0 x ∂μ) 0 := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)
      (Eventually.of_forall fun a => (hf a).aestronglyMeasurable)
      ((hf 0).continuousOn.integrableOn_compact hk) hg.aestronglyMeasurable _
      (hb.continuousOn.integrableOn_compact hk) _).2
    · refine Eventually.of_forall (fun x a ha => ?_)
      unfold G B
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      have ha' := (abs_le.mpr ⟨ha.1.le,ha.2.le⟩ : |a| ≤ 1)
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (abs_nonneg _)
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha')
    · exact Eventually.of_forall (fun x a _ => by
        simpa only [F,G,one_mul] using ((hasDerivAt_id' a).mul_const ⟪w,x⟫).exp)
  have hm : IsLocalMin (fun a => ∫ x in K, F a x ∂μ) 0 := by
    apply Eventually.of_forall
    intro a
    have he := le_tilt μ K (a • w)
    simp only [h,real_inner_smul_left] at he
    simpa only [F,zero_mul,Real.exp_zero,setIntegral_const,smul_eq_mul,mul_one] using he
  simpa only [G,zero_mul,Real.exp_zero,one_mul] using hm.hasDerivAt_eq_zero hd

theorem Window.centered (hk : Window K) (h : psi μ K = μ.real K) : Centered μ K := by
  refine ⟨hk,ext_inner_left ℝ (fun w => ?_)⟩
  have hx : Integrable (fun x => x) (μ.restrict K) :=
    continuous_id.continuousOn.integrableOn_compact hk.compact
  rw [← integral_inner (𝕜 := ℝ) hx w,inner_zero_right]
  exact zero_direction hk.compact h w

end Tilt
end ConvexVol
end

end PartMean
open MeasureTheory Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace ConvexVol
namespace Tilt
open Caps

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {K D : Set X} {w : X} {r c : ℝ}

def mass (μ : Measure X) (D : Set X) (w : X) := ∫ x in D, Real.exp ⟪w,x⟫ ∂μ

omit [FiniteDimensional ℝ X] in
theorem mass_int (μ : Measure X) [μ.IsAddHaarMeasure] (hk : IsCompact K) (w : X) :
    IntegrableOn (fun x => Real.exp ⟪w,x⟫) K μ :=
  (continuous_const.inner continuous_id).rexp.continuousOn.integrableOn_compact hk

end Tilt
end ConvexVol
end
