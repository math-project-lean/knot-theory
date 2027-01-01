import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07WithinIntegralRemainder
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07UniformHorizontalRemainder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07

universe u
variable {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev subSlab (S : Set X) := S ×ˢ (univ : Set ℝ)

def horizontalDerivative (S : Set X) (f : X × ℝ → E) (z : X × ℝ) : X →L[ℝ] E :=
  (fderivWithin ℝ f (subSlab S) z).comp (ContinuousLinearMap.inl ℝ X ℝ)

theorem horizontalDerivative_smooth {S : Set X} (hD : UniqueDiffOn ℝ S)
    (f : X × ℝ → E) (hf : ContDiffOn ℝ ∞ f (subSlab S)) :
    ContDiffOn ℝ ∞ (horizontalDerivative S f) (subSlab S) := by
  have h := hf.fderivWithin (hD.prod uniqueDiffOn_univ) (m := ∞) (by simp)
  exact h.clm_comp contDiffOn_const

theorem horizontalDerivative_hasFDeriv {S : Set X} (f : X × ℝ → E)
    (hf : ContDiffOn ℝ ∞ f (subSlab S)) {x : X} (hx : x ∈ S) (t : ℝ) :
    HasFDerivWithinAt (fun y => f (y,t)) (horizontalDerivative S f (x,t)) S x := by
  have h := (hf.differentiableOn (by simp) (x,t) ⟨hx,mem_univ _⟩).hasFDerivWithinAt
  have hint : HasFDerivAt (fun y : X => (y,t)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hm : MapsTo (fun y : X => (y,t)) S (subSlab S) :=
    fun _ hy => ⟨hy,mem_univ t⟩
  exact h.comp x hint.hasFDerivWithinAt hm

theorem paramIntegral_hasFDerivWithin {S : Set X} (hS : IsCompact S) (hcv : Convex ℝ S)
    (hD : UniqueDiffOn ℝ S) (f : X × ℝ → E) (hf : ContDiffOn ℝ ∞ f (subSlab S))
    {x : X} (hx : x ∈ S) :
    HasFDerivWithinAt (fun y => ∫ t in (0:ℝ)..1, f (y,t))
      (∫ t in (0:ℝ)..1, horizontalDerivative S f (x,t)) S x := by
  have h := (horizontalDerivative_smooth hD f hf).continuousOn
  have hor : ∀ y ∈ S, ∀ t ∈ Icc (0:ℝ) 1,
      HasFDerivWithinAt (fun z => f (z,t)) (horizontalDerivative S f (y,t)) S y :=
    fun y hy t _ => horizontalDerivative_hasFDeriv f hf hy t
  have hrem := uniform_horizontal_remainder hS hcv f (horizontalDerivative S f)
    (h.mono (prod_mono Subset.rfl (subset_univ _))) hor x hx
  have hL : ContinuousOn (fun t => horizontalDerivative S f (x,t)) (Icc (0:ℝ) 1) :=
    h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hx,mem_univ _⟩)
  have hY (y : X) (hy : y ∈ S) : ContinuousOn (fun t => f (y,t)) (Icc (0:ℝ) 1) :=
    hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hy,mem_univ _⟩)
  exact within_integral_of_uniform_remainder (fun y t => f (y,t)) _ hL hY hx hrem

theorem paramIntegral_smooth {S : Set X} (hS : IsCompact S) (hcv : Convex ℝ S)
    (hD : UniqueDiffOn ℝ S) (f : X × ℝ → E) (hf : ContDiffOn ℝ ∞ f (subSlab S)) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, f (y,t)) S := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing E with
  | zero =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t in (0:ℝ)..1, f (y,t)) S :=
      fun _ hx => (paramIntegral_hasFDerivWithin hS hcv hD f hf hx).differentiableWithinAt
    simpa using hd.continuousOn
  | succ k ih =>
    have hF x (hx : x ∈ S) := paramIntegral_hasFDerivWithin hS hcv hD f hf hx
    have hd : DifferentiableOn ℝ (fun y => ∫ t in (0:ℝ)..1, f (y,t)) S :=
      fun x hx => (hF x hx).differentiableWithinAt
    have hR : ContDiffOn ℝ (k : WithTop ℕ∞)
        (fun y => ∫ t in (0:ℝ)..1, horizontalDerivative S f (y,t)) S :=
      ih (horizontalDerivative S f) (horizontalDerivative_smooth hD f hf)
    have eqD : EqOn (fderivWithin ℝ (fun y => ∫ t in (0:ℝ)..1, f (y,t)) S)
        (fun y => ∫ t in (0:ℝ)..1, horizontalDerivative S f (y,t)) S :=
      fun x hx => (hF x hx).fderivWithin (hD x hx)
    apply (contDiffOn_succ_iff_fderivWithin hD (n := (k : WithTop ℕ∞))).mpr
    exact ⟨hd,by simp,hR.congr eqD⟩

#print axioms paramIntegral_hasFDerivWithin
#print axioms paramIntegral_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
