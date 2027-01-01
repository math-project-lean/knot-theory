import P053E29OriginalLocalQuotientAtlas
/-! The literal chart metric on the actual local finite quotient. Every
covariance equation uses the true derivative of its original global deck
coordinate map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalQuotientMetric
open P043LocalQuotientAtlas
universe u v w
variable {M X : Type u} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m n : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)
  (D : CoverData I C base X)
  (t : ι → NativeE m → NativeE m →L[ℝ] NativeE m →L[ℝ] ℝ)
  (hs : ∀i,ContDiffOn ℝ ∞ (t i) (C i).target)
  (hsymm : ∀i z,z∈(C i).target → ∀v w,t i z v w=t i z w v)
  (hpos : ∀i z,z∈(C i).target → ∀v,v≠0 → 0<t i z v v)
  (hcov : ∀k i j z,z∈(changeMap I C base k i j).source → ∀v w,
    t j (changeMap I C base k i j z)
      (fderiv ℝ (changeMap I C base k i j) z v)
      (fderiv ℝ (changeMap I C base k i j) z w)=t i z v w)

def metric : NativeMetricData (atlas I C base D) where
  tensor := t
  smooth := hs
  symmetric := hsymm
  positive := hpos
  deck_covariant i k z hz v w := by
    have hsource : z∈(changeMap I C base (D.localIndex i k) i i).source := by
      rw [local_source I C base D i k]
      exact hz
    change t i (changeMap I C base (D.localIndex i k) i i z)
      (changeDerivative I C base (D.localIndex i k) i i z v)
      (changeDerivative I C base (D.localIndex i k) i i z w)=t i z v w
    change t i (changeMap I C base (D.localIndex i k) i i z)
      ((changeDerivative I C base (D.localIndex i k) i i z).toContinuousLinearMap v)
      ((changeDerivative I C base (D.localIndex i k) i i z).toContinuousLinearMap w)=_
    rw [changeDerivative_fderiv I C base (D.localIndex i k) i i z hsource]
    exact hcov _ _ _ _ hsource v w
  arrow_covariant a z hz v w := by
    change t a.target (changeMap I C base a.shift a.source a.target z)
      ((changeDerivative I C base a.shift a.source a.target z).toContinuousLinearMap v)
      ((changeDerivative I C base a.shift a.source a.target z).toContinuousLinearMap w)=_
    rw [changeDerivative_fderiv I C base a.shift a.source a.target z hz]
    exact hcov _ _ _ _ hz v w

#print axioms metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalQuotientMetric
