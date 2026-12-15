module

public import Paper.UpperGraph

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

/-! ## The first half of the descent in Proposition 3.1 -/

structure Profile (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  val : Y → ℝ
  cont : Continuous val
  convex : ConvexOn ℝ univ val
  nonneg : ∀ x, 0 ≤ val x

instance : CoeFun (Profile Y) (fun _ => Y → ℝ) := ⟨Profile.val⟩

def VolumeInequality (p q l : ℝ) (j : ℕ) (P Q O : Set Y) : Prop :=
  ∀ f g h : Profile Y, (∀ x ∈ P, ∀ y ∈ Q, h (x+y) ≤ f x + g y) →
    (∫ z in P+Q, h z ^ j) + l * (∫ x in P ∩ O, f x ^ j) ≤
      1/p * (∫ x in P, f x ^ j) + 1/q * (∫ y in Q, g y ^ j)

namespace Frame
variable {F : Frame X Y} {e : X}

section algebra
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]

def lift (F : Frame X Y) (e : X) (j : ℕ) (f : Profile Y) : Test X where
  val u x := root j (cosine e u) * f (F.proj x)
  cont := by
    have h : Continuous (fun p : Directions X × X => cosine e p.1) :=
      continuous_const.max ((continuous_subtype_val.comp continuous_fst).inner continuous_const)
    exact (h.rpow_const (p:=(j:ℝ)⁻¹) (fun _ => Or.inr (by positivity))).mul
      (f.cont.comp (F.proj.continuous_of_finiteDimensional.comp continuous_snd))
  convex u _ := (f.convex.comp_linearMap F.proj).smul
    (show 0 ≤ root j (cosine e u) from Real.rpow_nonneg (le_max_left _ _) _)
  sign _ _ := Or.inl fun _ => mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (f.nonneg _)

theorem lifted (F : Frame X Y) (e : X) (j : ℕ) (f : Profile Y) :
    (F.lift e j f).Nonneg :=
  fun _ _ _ => mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (f.nonneg _)

theorem lifted_power (F : Frame X Y) (e : X) {j : ℕ} (hj : j ≠ 0)
    (f : Profile Y) (u x : X) :
    F.lift e j f u x ^ j = f (F.proj x)^j * cosine e u := by
  change (root j (cosine e u) * f (F.proj x))^j = _
  rw [mul_pow,root_pow hj (show 0 ≤ cosine e u from le_max_left _ _),mul_comm]

theorem lift_compatible (F : Frame X Y) (e : X) (j : ℕ) {f g h : Profile Y}
    (hs : ∀ x ∈ F.proj '' K, ∀ y ∈ F.proj '' L, h (x+y) ≤ f x + g y) :
    Test.Compatible K L (F.lift e j f) (F.lift e j g) (F.lift e j h) := by
  intro u _ x hx y hy
  simp only [lift,map_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (hs _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy))
    (Real.rpow_nonneg (le_max_left _ _) _)

end algebra

variable [Nontrivial X] {p q l : ℝ} {O : Set X} {B : Set Y} {j : ℕ}

theorem Normal.volume_step (he : F.Normal e) (hr : mY+1 = d)
    (hk : Window K) (hl : Window L) (hl₀ : 0 ≤ l)
    (ho : MeasurableSet O) (hb : IsOpen B) (hlift : ∀ x ∈ K, F.proj x ∈ B → x ∈ O)
    (h : ProjectionInequality p q l j K L O) :
    VolumeInequality p q l (j+1) (F.proj '' K) (F.proj '' L) B := by
  intro f g h' hs
  have hI := h _ _ _ (F.lifted e (j+1) f) (F.lifted e (j+1) g)
    (F.lifted e (j+1) h') (F.lift_compatible e (j+1) hs)
  simp only [lifted_power _ _ (Nat.succ_ne_zero j)] at hI
  have hv (D : Set X) (hd : Window D) (g : Profile Y) :=
    he.upper hr hd (a:=fun y => g y^(j+1)) (g.cont.pow (j+1))
  rw [hv K hk f,hv L hl g,hv _ (hk.add hl) h',image_add] at hI
  have hx := he.upper_local hr hk (a:=fun y => f y^(j+1)) (f.cont.pow (j+1))
    (fun y => pow_nonneg (f.nonneg y) _) ho hb hlift
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hx hl₀) _).trans hI

end Frame

end Paper
end
