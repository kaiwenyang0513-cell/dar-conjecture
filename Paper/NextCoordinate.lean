module

public import Paper.TransportData

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set (E × ℝ)} {f g h : E × ℝ → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

variable (Y : Plan (base S) (base F) (marginal S f) (marginal F g) k)

/-! ## One step of the conditional matching algorithm -/

def last (p : E × ℝ) := quantile F g (Y.toFun p.1) (cdf S f p.1 p.2)

def extend (p : E × ℝ) := (Y.toFun p.1,last Y p)

def rate (p : E × ℝ) :=
  (f p / marginal S f p.1) / (g (extend Y p) / marginal F g (Y.toFun p.1))

variable (hs : Patch S f) (hf : Patch F g) {p : E × ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem first_mem (hp : p ∈ S) : p.1 ∈ base S := ⟨p,hp,rfl⟩

include hs hf

theorem extend_mem (hp : p ∈ S) : extend Y p ∈ F :=
  (quantile_spec hf (Y.into (first_mem hp)) (cdf_inside hs (x:=p.1) (u:=p.2) hp)).1

theorem extend_cont (hp : p ∈ S) : ContinuousAt (extend Y) p := by
  have hy : ContinuousAt (fun z : E × ℝ => Y.toFun z.1) p :=
    (Y.cont _ (first_mem hp)).tendsto.comp (continuous_fst.tendsto p)
  have hc := cdf_cont hs (first_mem hp) p.2
  have hi := quantile_cont hf (Y.into (first_mem hp)) (cdf_inside hs (x:=p.1) (u:=p.2) hp)
  exact hy.prodMk (show ContinuousAt (last Y) p from hi.tendsto.comp (hy.prodMk hc).tendsto)

theorem rate_pos (hp : p ∈ S) : 0 < rate Y p :=
  div_pos (div_pos (hs.pos _ hp) (marginal_pos hs (first_mem hp)))
    (div_pos (hf.pos _ (extend_mem Y hs hf hp)) (marginal_pos hf (Y.into (first_mem hp))))

theorem rate_cont (hp : p ∈ S) : ContinuousAt (rate Y) p := by
  have hy : ContinuousAt (fun z : E × ℝ => Y.toFun z.1) p :=
    (Y.cont _ (first_mem hp)).tendsto.comp (continuous_fst.tendsto p)
  have hc : ContinuousAt (fun z : E × ℝ => marginal S f z.1) p :=
    (marginal_cont hs (first_mem hp)).tendsto.comp (continuous_fst.tendsto p)
  have hd : ContinuousAt (fun z => marginal F g (Y.toFun z.1)) p :=
    (marginal_cont hf (Y.into (first_mem hp))).tendsto.comp hy.tendsto
  have hg := hf.cont.continuousAt (hf.open_set.mem_nhds (extend_mem Y hs hf hp))
  have hp' := marginal_pos hf (Y.into (first_mem hp))
  exact ((hs.cont.continuousAt (hs.open_set.mem_nhds hp)).div hc
    (marginal_pos hs (first_mem hp)).ne').div
      ((hg.comp' (extend_cont Y hs hf hp)).div hd hp'.ne')
      (div_pos (hf.pos _ (extend_mem Y hs hf hp)) hp').ne'

theorem rate_deriv (ht : t ∈ vertical S x) :
    HasDerivAt (fun u => last Y (x,u)) (rate Y (x,t)) t := by
  have h₁ := quantile_deriv hf (Y.into (in_base.mpr ⟨t,ht⟩)) (cdf_inside hs ht)
  have h₂ := h₁.comp t (cdf_deriv hs ht)
  rw [rate,div_eq_inv_mul]
  exact h₂

theorem last_strict (x : E) : StrictMonoOn (fun u => last Y (x,u)) (vertical S x) := by
  intro a ha b hb hab
  exact quantile_strict hf (Y.into (in_base.mpr ⟨_,ha⟩))
    (cdf_inside hs ha) (cdf_inside hs hb) (cdf_strict hs x ha hb hab)

/-- The denominator of a conditional density cancels the density
in the preceding step. -/
theorem telescope (hp : p ∈ S) :
    g (extend Y p) * (rate Y p * ∏ i, Y.diag p.1 i) = f p := by
  have he := Y.change _ (first_mem hp)
  have h₁ := marginal_pos hs (first_mem hp)
  have h₂ := marginal_pos hf (Y.into (first_mem hp))
  have h₃ := hf.pos _ (extend_mem Y hs hf hp)
  unfold rate
  field_simp
  linarith only [congrArg (fun t => f p*t) he]

def join (hs : Patch S f) (hf : Patch F g) : Plan S F f g (k+1) where
  toFun := extend Y
  diag := fun p => Fin.cons (rate Y p) (Y.diag p.1)
  into := fun _ hp => extend_mem Y hs hf hp
  cont := fun _ hp => extend_cont Y hs hf hp
  dcont := by
    intro p hp
    apply continuousAt_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using rate_cont Y hs hf hp
    | succ i =>
      simp only [Fin.cons_succ]
      exact (continuousAt_pi.mp (Y.dcont _ (first_mem hp)) i).tendsto.comp (continuous_fst.tendsto p)
  pos := by
    intro p hp i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using rate_pos Y hs hf hp
    | succ i => simpa only [Fin.cons_succ] using Y.pos _ (first_mem hp) i
  change := by
    intro p hp
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact telescope Y hs hf hp

end Triangle
end Paper
end
