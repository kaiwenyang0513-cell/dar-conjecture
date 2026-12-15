module

public import Paper.FixedEquality
public import Paper.Boxes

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

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open WithLp

/-! ## The extra interval in dimension dN + 1 -/

abbrev Tower (X : Type*) := WithLp 2 (X × ℝ)
def block (D : Set X) (r : ℝ) : Set (Tower X) := {p | p.fst ∈ D ∧ |p.snd| ≤ r}

section
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem block_as (D : Set X) (r : ℝ) :
    block D r = toLp 2 '' (D ×ˢ Icc (-r) r) := by
  ext x
  constructor
  · exact fun hx => ⟨x.ofLp,⟨hx.1,abs_le.mp hx.2⟩,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨hy.1,abs_le.mpr hy.2⟩

theorem block_window (hd : Window D) (hr : 0 < r) : Window (block D r) := by
  rw [block_as]
  apply image_window (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm
    (hd.compact.prod isCompact_Icc) (hd.convex.prod (convex_Icc _ _))
  rw [interior_prod_eq,interior_Icc]
  exact ⟨hd.zero,neg_lt_zero.mpr hr,hr⟩

omit [InnerProductSpace ℝ X] in
theorem block_add (K L : Set X) (hr : 0 < r) (ht : 0 < t) :
    block K r + block L t = block (K+L) (r+t) := by
  ext p
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨add_mem_add hx.1 hy.1,(abs_add_le _ _).trans (add_le_add hx.2 hy.2)⟩
  rintro ⟨⟨x,hx,y,hy,he⟩,hm⟩
  have hz := abs_le.mp hm
  have hu : p.snd ∈ Icc (-r) r + Icc (-t) t := by
    rw [Icc_add_Icc (by linarith) (by linarith),← neg_add]
    exact hz
  obtain ⟨a,ha,b,hb,h⟩ := hu
  refine ⟨toLp 2 (x,a),⟨hx,abs_le.mpr ha⟩,toLp 2 (y,b),⟨hy,abs_le.mpr hb⟩,?_⟩
  exact congrArg (toLp 2) (Prod.ext he h)

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem block_inter (K L : Set X) (h : r ≤ t) :
    block K r ∩ block L t = block (K ∩ L) r := by
  ext x
  exact ⟨fun hx => ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩,
    fun hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2,hx.2.trans h⟩⟩

end

omit [MeasurableSpace X] [BorelSpace X] in
theorem tower_dim : Module.finrank ℝ (Tower X) = d+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (X × ℝ)).finrank_eq,Module.finrank_prod,Module.finrank_self]

theorem radius_window (hr : 0 < r) : Window (Icc (-r) r) := by
  exact Based.window ⟨isCompact_Icc,convex_Icc _ _,by rw [interior_Icc];exact ⟨neg_lt_zero.mpr hr,hr⟩⟩

theorem radius_psi (hr : 0 < r) : psi volume (Icc (-r) r) = 2*r := by
  have he := symmetric_center volume (measurableSet_Icc (a:=-r) (b:=r))
    (fun x => by simp only [mem_Icc];constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith)
  rw [(psi_eq_volume_iff volume (radius_window hr)).mpr he,volume_real_Icc,
    max_eq_left (by linarith)]
  ring

theorem block_mass (D : Set X) (r : ℝ) (a : Tower X) :
    Tilt.mass volume (block D r) a =
      Tilt.mass volume D a.fst * Tilt.mass volume (Icc (-r) r) a.snd := by
  simp only [block_as,Tilt.mass]
  rw [(volume_preserving_toLp X ℝ).setIntegral_image_emb
    (MeasurableEquiv.toLp 2 (X × ℝ)).measurableEmbedding,Measure.volume_eq_prod]
  simp_rw [prod_inner_apply,exp_add]
  exact setIntegral_prod_mul (fun x => exp ⟪a.fst,x⟫) (fun t => exp ⟪a.snd,t⟫) D (Icc (-r) r)

theorem block_base (hd : Window D) (hr : 0 < r) :
    Tilt.mass volume (block D r) (toLp 2 (tilt volume D,0)) = psi volume D * (2*r) := by
  rw [block_mass]
  change Tilt.mass volume D (tilt volume D) * Tilt.mass volume (Icc (-r) r) 0 = _
  rw [(best_tilt volume hd).best]
  simp only [Tilt.mass,inner_zero_left,exp_zero,setIntegral_const,smul_eq_mul,mul_one,
    volume_real_Icc,max_eq_left (show 0 ≤ r- -r by linarith)]
  ring

theorem block_psi (hd : Window D) (hr : 0 < r) :
    psi volume (block D r) = psi volume D * (2*r) := by
  apply le_antisymm ((le_tilt _ _ _).trans_eq (block_base hd hr))
  apply le_ciInf
  intro a
  change _ ≤ Tilt.mass volume (block D r) a
  rw [block_mass,← radius_psi hr]
  exact mul_le_mul (le_tilt _ _ _) (le_tilt _ _ _) (Tilt.nonneg _ _)
    ((Tilt.nonneg _ _).trans (le_tilt _ _ _))

theorem block_tilt (hd : Window D) (hr : 0 < r) :
    tilt volume (block D r) = toLp 2 (tilt volume D,0) :=
  (best_tilt _ (block_window hd hr)).unique
    ⟨block_window hd hr,(block_base hd hr).trans (block_psi hd hr).symm⟩

end Equality

end Paper
end
