import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullChartMetric
import KnotHolonomy.ContractRevision20261125.P003.BoundaryOriginalMetric
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Mixed

/-! Exact original metric pullback through retained and mixed coordinate changes.
All tensors are the literal original patchedConeInner or its full smooth extension. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryMetricOverlap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection GaugeGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open BoundaryI01Atlas BoundaryI01Mixed
abbrev E3 := BoundaryI01Atlas.E3

theorem symmetric_bilinear_ext (f g : E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (hf : ∀ v w, f v w = f w v) (hg : ∀ v w, g v w = g w v)
    (he : ∀ v, f v v = g v v) : f = g := by
  ext v w
  have h := he (v+w)
  simp only [map_add, add_apply] at h
  rw [hf w v, hg w v] at h
  linarith [he v,he w]

theorem regular_quadratic {K : Representative} {n : ℕ} (nu : ℝ)
    (a : ActualArrow K n) (p q : Complement K)
    (hp : a.source = .inr p) (hq : a.target = .inr q)
    {x : E3} (hx : x ∈ a.domain) (v : E3) :
    BoundaryOriginalMetric.tensor K nu q (a.toFun x)
      (arrowDerivative a x v) (arrowDerivative a x v) =
    BoundaryOriginalMetric.tensor K nu p x v v := by
  exact congrArg (fun z : TangentBundle (𝓡 3) (Complement K) =>
    patchedConeInner K nu z.proj z.2 z.2)
    (BoundaryI01Regular.regularArrow_tangentMap a p q hp hq hx v)

theorem regular_metric {K : Representative} {n : ℕ} (nu : ℝ)
    (a : ActualArrow K n) (p q : Complement K)
    (hp : a.source = .inr p) (hq : a.target = .inr q)
    {x : E3} (hx : x ∈ a.domain) (v w : E3) :
    BoundaryOriginalMetric.tensor K nu q (a.toFun x)
      (arrowDerivative a x v) (arrowDerivative a x w) =
    BoundaryOriginalMetric.tensor K nu p x v w := by
  let f := (BoundaryOriginalMetric.tensor K nu q (a.toFun x)).bilinearComp
    (arrowDerivative a x).toContinuousLinearMap (arrowDerivative a x).toContinuousLinearMap
  have h : f = BoundaryOriginalMetric.tensor K nu p x := symmetric_bilinear_ext f _
    (fun v w => BoundaryOriginalMetric.tensor_symmetric K nu q _ _ _)
    (BoundaryOriginalMetric.tensor_symmetric K nu p x)
    (regular_quadratic nu a p q hp hq hx)
  exact congrArg (fun T => T v w) h

theorem mixed_quadratic (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (s : Circle) (p : Complement K) (x : E3) (hx : x ∈ mixedDomain K n s p)
    (hr : ‖((fullChart s).symm x).2‖ ≤ innerRadius K) (v : E3) :
    BoundaryOriginalMetric.tensor K (n : ℝ) p ((fullRegularArrow K n hn s p).toFun x)
      (arrowDerivative (fullRegularArrow K n hn s p) x v)
      (arrowDerivative (fullRegularArrow K n hn s p) x v) =
    BoundaryFullChartMetric.tensor K s x v v := by
  let x0 := mixedSourcePoint K n s p x hx
  let xp := chartPuncturedLift K s x0 x
  let vx := mfderiv 𝓘(ℝ,E3) sourceModel (chartPuncturedLift K s x0) x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  have hp : xp.val = (fullChart s).symm x :=
    chartPuncturedLift_coe K s x0 x ⟨hx.1.1.2,hx.1.2⟩
  have hr' : ‖xp.val.2‖ ≤ innerRadius K := by rw [hp]; exact hr
  have ht := congrArg (fun z : TangentBundle (𝓡 3) (Complement K) =>
    patchedConeInner K (n : ℝ) z.proj z.2 z.2)
    (mixedTarget_tangentMap K n hn s p x0 x hx v)
  have hl := congrArg (fun z : TangentBundle sourceModel Source =>
    nativeTubeFullSourceInner K z.proj z.2 z.2)
    (mixedLift_tangentMap K n s p x0 x hx v)
  calc
    _ = patchedConeInner K (n : ℝ) (nativeTubeCoveredParam K n xp)
        (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) xp vx)
        (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) xp vx) := ht
    _ = nativeTubeFullSourceInner K xp.val
        (nativeTubeSourceDerivativeEquiv K xp vx)
        (nativeTubeSourceDerivativeEquiv K xp vx) :=
      nativeTubeFullSourceInner_native_pullback K hn xp hr' vx vx
    _ = BoundaryFullChartMetric.tensor K s x v v := by
      rw [BoundaryFullChartMetric.tensor_apply]
      exact hl

theorem mixed_metric (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (s : Circle) (p : Complement K) (x : E3) (hx : x ∈ mixedDomain K n s p)
    (hr : ‖((fullChart s).symm x).2‖ ≤ innerRadius K) (v w : E3) :
    BoundaryOriginalMetric.tensor K (n : ℝ) p ((fullRegularArrow K n hn s p).toFun x)
      (arrowDerivative (fullRegularArrow K n hn s p) x v)
      (arrowDerivative (fullRegularArrow K n hn s p) x w) =
    BoundaryFullChartMetric.tensor K s x v w := by
  let a := fullRegularArrow K n hn s p
  let f := (BoundaryOriginalMetric.tensor K (n : ℝ) p (a.toFun x)).bilinearComp
    (arrowDerivative a x).toContinuousLinearMap (arrowDerivative a x).toContinuousLinearMap
  have h : f = BoundaryFullChartMetric.tensor K s x := symmetric_bilinear_ext f _
    (fun v w => BoundaryOriginalMetric.tensor_symmetric K (n : ℝ) p _ _ _)
    (BoundaryFullChartMetric.tensor_symmetric K s x)
    (mixed_quadratic K hn s p x hx hr)
  exact congrArg (fun T => T v w) h

#print axioms regular_metric
#print axioms mixed_metric
end KnotHolonomy.ContractRevision20261125.P003.BoundaryMetricOverlap
