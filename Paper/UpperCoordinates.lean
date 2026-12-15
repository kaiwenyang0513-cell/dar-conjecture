module

public import Paper.SolidNormals
public import Paper.Vertical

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

/-! ## The negative upper height over a horizontal hyperplane -/

structure Upper (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  F : Frame X Y
  e : X
  normal : F.Normal e
  rank : finrank ℝ Y + 1 = finrank ℝ X

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

def standard (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] :
    Upper (Vertical Y) Y where
  F := Frame.down Y
  e := toLp 2 ((0:Y),(1:ℝ))
  normal := by
    refine ⟨?_,rfl⟩
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]
    simp
  rank := (Frame.rank_vertical (Y:=Y)).symm

def base (D : Set X) := interior (H.F.proj '' D)
def neg (D : Set X) (b : Y) : ℝ := -sSup (H.F.fiber H.e D b)
def graph (D : Set X) (b : Y) := H.F.join H.e b (-(H.neg D b))
def direction (w : Y) := H.F.join H.e w 1
def slope (u : X) := ⟪u,H.e⟫⁻¹ • H.F.proj u

theorem standard_join (b : Y) (r : ℝ) :
    (standard Y).F.join (standard Y).e b r = toLp 2 (b,r) := by
  change toLp 2 (b+r • (0:Y),(0:ℝ)+r*1) = _
  rw [smul_zero,add_zero,mul_one,zero_add]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem first (D : Set X) (b : Y) : H.F.proj (H.graph D b) = b :=
  H.normal.first _ _

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem last (D : Set X) (b : Y) : ⟪H.e,H.graph D b⟫ = -(H.neg D b) :=
  H.normal.last _ _

theorem greatest (hd : Solid D) (hb : b₀ ∈ H.F.proj '' D) :
    IsGreatest (H.F.fiber H.e D b₀) (-(H.neg D b₀)) := by
  obtain ⟨x,hx,rfl⟩ := hb
  have hx' : ⟪H.e,x⟫ ∈ H.F.fiber H.e D (H.F.proj x) := by
    change H.F.join H.e (H.F.proj x) ⟪H.e,x⟫ ∈ D
    rwa [H.normal.decompose H.rank]
  obtain ⟨r,hr⟩ := (H.normal.compact hd.compact _).exists_isGreatest ⟨_,hx'⟩
  rwa [neg,neg_neg,hr.csSup_eq]

theorem graph_mem (hd : Solid D) (hb : b₀ ∈ H.F.proj '' D) : H.graph D b₀ ∈ D :=
  (H.greatest hd hb).1

theorem upper (hd : Solid D) (hx : x ∈ D) : ⟪H.e,x⟫ ≤ -(H.neg D (H.F.proj x)) := by
  apply (H.greatest hd (mem_image_of_mem _ hx)).2
  change H.F.join H.e (H.F.proj x) ⟪H.e,x⟫ ∈ D
  rwa [H.normal.decompose H.rank]

end Upper

end Sections
end Paper
end
