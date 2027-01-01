import P037IncomingAuxiliaryMetric
import P037OutgoingAuxiliaryMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037CylinderMetric
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricWindows001
open Geometry.GG41 Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product
open P037MetricGluing P037ActualNative

section Product
variable {Y E H : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H Y]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y]

/-- The actual entire real cylinder, with its product tangent metric. -/
theorem realCylinderMetric_quadratic_smooth
    (g : Y → E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle I Y => g z.proj z.snd z.snd)) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (Y × ℝ) => realProductForm (g z.proj.1) z.snd z.snd) := by
  let J := I.prod 𝓘(ℝ,ℝ)
  have hfst : ContMDiff J I ∞ (Prod.fst : Y×ℝ → Y) := contMDiff_fst
  have hs : ContMDiff J.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle J (Y×ℝ) => g z.proj.1 z.snd.1 z.snd.1) := by
    have h := hg.comp (hfst.contMDiff_tangentMap (m := ∞) (by simp))
    convert h using 1
    funext z
    change g z.proj.1 z.snd.1 z.snd.1 =
      g z.proj.1 (mfderiv J I Prod.fst z.proj z.snd) (mfderiv J I Prod.fst z.proj z.snd)
    rw [mfderiv_fst]
    rfl
  have htime : ContMDiff J 𝓘(ℝ,ℝ) ∞ (Prod.snd : Y×ℝ → ℝ) := contMDiff_snd
  have ht : ContMDiff J.tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle J (Y×ℝ) => z.snd.2) := by
    have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n := ∞)).comp
      (htime.contMDiff_tangentMap (m := ∞) (by simp))
    convert h using 1
    funext z
    change z.snd.2 = mfderiv J 𝓘(ℝ,ℝ) Prod.snd z.proj z.snd
    rw [mfderiv_snd]
    rfl
  exact hs.add (ht.mul ht)
end Product

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)


/-- Literal complete outgoing boundary metric, in the accepted actual atlas. -/
def outgoingBoundary : NativeMetricData (outgoingBoundaryNativeAtlas x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  refine nativeOfTangentMetric 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn) _
    (outgoingBoundaryMetric x d n hn B.g) ?_
    (fun p => originalBoundaryMetric_symmetric x d n hn B.g B.cap_symmetric ((outgoingBoundaryHomeomorph x d n hn).symm p))
    (fun p => originalBoundaryMetric_positive x d n hn B.g B.cap_positive ((outgoingBoundaryHomeomorph x d n hn).symm p))
  intro i
  exact chartTensor_smooth_of_quadratic _ _
    (fun p => originalBoundaryMetric_symmetric x d n hn B.g B.cap_symmetric ((outgoingBoundaryHomeomorph x d n hn).symm p))
    (outgoingBoundaryMetric_quadratic_smooth x d n hn B.g B.cap_quadratic_smooth) _

/-- Literal complete incoming boundary tensor, in the accepted actual atlas. -/
def incomingBoundary : NativeMetricData incomingBoundaryNativeAtlas := by
  refine nativeOfTangentMetric (𝓡 3) incomingBoundaryChartE3 _
    (incomingNativeBoundaryTensor x d S hn) ?_
    (incomingNativeBoundaryTensor_symmetric x d S hn)
    (incomingNativeBoundaryTensor_positive x d S hn)
  intro i
  exact chartTensor_smooth_of_quadratic _ _
    (incomingNativeBoundaryTensor_symmetric x d S hn)
    (incomingNativeBoundaryTensor_quadratic_smooth x d S hn hS) _

/-- The full outgoing raw-clock cylinder uses precisely the same B.g boundary tensor. -/
def outgoingCylinder : NativeMetricData (outgoingCylinderNativeAtlas x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  let g := fun p : OutgoingCylinder x d n => realProductForm (outgoingBoundaryMetric x d n hn B.g p.1)
  have hs : ∀ p v w, g p v w = g p w v := fun p =>
    realProductForm_symmetric _ (originalBoundaryMetric_symmetric x d n hn B.g B.cap_symmetric ((outgoingBoundaryHomeomorph x d n hn).symm p.1))
  have hp : ∀ p v, v ≠ 0 → 0 < g p v v := fun p =>
    realProductForm_positive _ (originalBoundaryMetric_positive x d n hn B.g B.cap_positive ((outgoingBoundaryHomeomorph x d n hn).symm p.1))
  refine nativeOfTangentMetric OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) _ g ?_ hs hp
  intro i
  exact chartTensor_smooth_of_quadratic _ _ hs
    (realCylinderMetric_quadratic_smooth 𝓘(ℝ,BoundaryCoord) _
      (outgoingBoundaryMetric_quadratic_smooth x d n hn B.g B.cap_quadratic_smooth)) _

/-- The full incoming raw-clock cylinder uses the complete original native boundary tensor. -/
def incomingCylinder : NativeMetricData incomingCylinderNativeAtlas := by
  let g : IncomingCylinder → (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ :=
    fun p => realProductForm (incomingNativeBoundaryTensor x d S hn p.1)
  have hs : ∀ p v w, g p v w = g p w v := fun p =>
    realProductForm_symmetric _ (incomingNativeBoundaryTensor_symmetric x d S hn p.1)
  have hp : ∀ p v, v ≠ 0 → 0 < g p v v := fun p =>
    realProductForm_positive _ (incomingNativeBoundaryTensor_positive x d S hn p.1)
  refine nativeOfTangentMetric SourceActualCapSphereRegularity.SphereTimeModel incomingCylinderChartE4 _ g ?_ hs hp
  intro i
  exact chartTensor_smooth_of_quadratic _ _ hs
    (realCylinderMetric_quadratic_smooth (𝓡 3) _
      (incomingNativeBoundaryTensor_quadratic_smooth x d S hn hS)) _

#print axioms realCylinderMetric_quadratic_smooth
#print axioms outgoingBoundary
#print axioms incomingBoundary
#print axioms outgoingCylinder
#print axioms incomingCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037CylinderMetric
