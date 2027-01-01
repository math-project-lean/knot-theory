import P043RetainedMeasureOriginalGeometry

set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalOutgoingChartMetric. -/
section P043GlobalRemainingGeometryAssemblyPart2


/-! Same-witness outgoing cap metric and actual Levi-Civita pullback on
any genuine old auxiliary chart of the posted point. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingChartMetric
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
  (q : actual962FullPiece x d n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "g" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local notation "A" => P037OutgoingOriented.nativeAtlas x d n hn S anchor w.B hS
local notation "D7" => P037PairedNative.atlas x d n S hn anchor w (.inl q)
local notation "D8" => P043GlobalAddedChartData.D8 x d n S hn anchor w hS (.inl q)
local notation "i0" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion


theorem domain_read (z : E4) (hz : z∈(D7).native.domain i0) :
    z∈(outgoing809NormalizedChart x d n S hn q).domain := hz


theorem tensor_read (z v t : E4) (hz : z∈(D7).native.domain i0) :
    (D8).metric.tensor i0 z v t=P043OutgoingCapMetricReadback.tensor x d n hn S anchor w.B hS q z v t := by
  have hleft := congrArg
    (fun F : (D7).native.Chart → E4 → E4→L[ℝ]E4→L[ℝ]ℝ => F i0 z v t)
    (D8).actualTensor
  have hg := congrArg
    (fun g0 => GG08Reentry1031.outgoing1031Tensor x d n S hn g0 q z v t)
    w.g_eq
  exact hleft.trans (hg.trans
    (P043OutgoingCapMetricReadback.normalized_tensor x d n hn S anchor w.B hS q z hz v t).symm)



def coordinateChange (j : (A).Chart) :=
  letI := CS
  (param q).trans (C j)


def copyDomain (j : (A).Chart) : Set E4 :=
  (D7).native.domain i0 ∩ (coordinateChange x d n hn S anchor w hS q j).source


theorem copyDomain_open (j : (A).Chart) :
    IsOpen (copyDomain x d n hn S anchor w hS q j) :=
  ((D7).native.domain_open i0).inter (coordinateChange x d n hn S anchor w hS q j).open_source


theorem metric_pullback (j : (A).Chart) (z : E4)
    (hz : z∈copyDomain x d n hn S anchor w hS q j) (v t : E4) :
    (g).tensor j (coordinateChange x d n hn S anchor w hS q j z)
      (fderiv ℝ (coordinateChange x d n hn S anchor w hS q j) z v)
      (fderiv ℝ (coordinateChange x d n hn S anchor w hS q j) z t)=(D8).metric.tensor i0 z v t := by
  letI := CS
  have hchart := (P043PartialMetricRechart.tensor_chart (𝓡 4) C cov g (param q).symm j z hz.2 v t).symm
  have ht := tensor_read x d n hn S anchor w hS q z v t hz.1
  exact hchart.trans ht.symm


theorem lc_pullback (j : (A).Chart) (z : E4)
    (hz : z∈copyDomain x d n hn S anchor w hS q j) (v t : E4) :
    fderiv ℝ (coordinateChange x d n hn S anchor w hS q j) z
        (P026LC.nativeLC (D7).native (D8).metric i0 z v t)=
      @HAdd.hAdd E4 E4 E4 (inferInstance : HAdd E4 E4 E4)
        (fderiv ℝ (fderiv ℝ (coordinateChange x d n hn S anchor w hS q j)) z v t)
        (P026LC.nativeLC A g j (coordinateChange x d n hn S anchor w hS q j z)
          (fderiv ℝ (coordinateChange x d n hn S anchor w hS q j) z v)
          (fderiv ℝ (coordinateChange x d n hn S anchor w hS q j) z t) : E4) := by
  letI := CS
  let f := coordinateChange x d n hn S anchor w hS q j
  have hj : f z∈(A).domain j := (C j).map_source hz.2.2
  have hs : ∀ᶠ y in 𝓝 (f z), ∀ a b, (g).tensor j y a b=(g).tensor j y b a := by
    filter_upwards [((A).domain_open j).mem_nhds hj] with y hy
    exact (g).symmetric j y hy
  have hm : ∀ᶠ y in 𝓝 z, ∀ a b,
      (g).tensor j (f y) (fderiv ℝ f y a) (fderiv ℝ f y b)=(D8).metric.tensor i0 y a b := by
    filter_upwards [(copyDomain_open x d n hn S anchor w hS q j).mem_nhds hz] with y hy
    exact metric_pullback x d n hn S anchor w hS q j y hy
  have h := P043EuclideanMetricPullback.coefficient_pullback ((D8).metric.tensor i0) ((g).tensor j) f z
    (f.contMDiffOn_toFun.contDiffOn.contDiffAt (f.open_source.mem_nhds hz.2))
    (((D8).metric.smooth i0).contDiffAt (((D7).native.domain_open i0).mem_nhds hz.1))
    (((g).smooth j).contDiffAt (((A).domain_open j).mem_nhds hj))
    ((D8).metric.symmetric i0 z hz.1) ((D8).metric.positive i0 z hz.1)
    hs ((g).positive j (f z) hj) hm v t
  -- coefficient_native is rfl in the fixed, validated parent; exact uses that definitional equality.
  exact h

#print axioms tensor_read
#print axioms lc_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingChartMetric
end

end P043GlobalRemainingGeometryAssemblyPart2
