module

public import Paper.GradedForms
public import Paper.SmoothForms

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Nerve

/-! ## Signs and ordered deletion of a covariant slot -/

omit [Fintype I]

theorem position (s : Idx I p) (k : Fin p) :
    (s.val.filter (· < pick s k)).card = k.val := by
  rw [← Fin.card_Iio k]
  symm
  refine Finset.card_bij (fun i _ => pick s i) (fun i hi =>
    Finset.mem_filter.mpr ⟨pick_mem s i,(pick s).strictMono (Finset.mem_Iio.mp hi)⟩)
    (fun _ _ _ _ he => (pick s).injective he) ?_
  intro y hy
  obtain ⟨hy,hk⟩ := Finset.mem_filter.mp hy
  obtain ⟨i,rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mpr hy
  exact ⟨i,Finset.mem_Iio.mpr ((pick s).lt_iff_lt.mp hk),rfl⟩

theorem sign_pick (s : Idx I p) (k : Fin p) :
    sign (pick s k) s.val = (-1:ℝ) ^ k.val := by rw [sign,position]

def remove (s : Idx I (p+1)) (k : Fin (p+1)) : Idx I p :=
  ⟨s.val.erase (pick s k),show (s.val.erase (pick s k)).card = p by
    rw [Finset.card_erase_of_mem (pick_mem s k),show s.val.card = p+1 from s.property,Nat.add_sub_cancel]⟩

theorem pick_remove (s : Idx I (p+1)) (k : Fin (p+1)) :
    ⇑(pick (remove s k)) = pick s ∘ k.succAbove := by
  rw [pick,powersetCard.ofFinEmbEquiv_symm_apply]
  symm
  apply Finset.orderEmbOfFin_unique
  · exact fun i => Finset.mem_erase.mpr
      ⟨(pick s).injective.ne (Fin.succAbove_ne k i),pick_mem s _⟩
  exact (pick s).strictMono.comp (Fin.strictMono_succAbove k)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem drop_eval (b : I → X) (s : Idx I (p+1)) (k : Fin (p+1)) :
    b ∘ pick (remove s k) = k.removeNth (b ∘ pick s) := by
  rw [pick_remove]
  rfl

theorem permute_front (a : Form X (p+1)) (v : Fin (p+1) → X) (k : Fin (p+1)) :
    a.curryLeft (v k) (k.removeNth v) = (-1:ℝ)^k.val * a v := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,Matrix.vecCons,Fin.cons_removeNth_eq_comp_cycleRange_symm]
  change a.toAlternatingMap _ = _ * a.toAlternatingMap v
  rw [AlternatingMap.map_perm,Equiv.Perm.sign_symm,Fin.sign_cycleRange]
  simp [Units.smul_def]

theorem sum_pick {M : Type*} [AddCommMonoid M] (s : Idx I p) (f : I → M)
    : ∑ i ∈ s.val, f i = ∑ j, f (pick s j) := by
  symm
  exact Finset.sum_bij (fun i _ => pick s i) (fun i _ => pick_mem s i)
    (fun _ _ _ _ he => (pick s).injective he)
    (fun x hx => by
      obtain ⟨i,rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hx
      exact ⟨i,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)

end Bochner
end Paper
end
