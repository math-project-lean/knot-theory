import P053OutgoingFirstJetReadback
import P053OutgoingOrdinaryLocalInverse
import P053CrossMetricTrace
import P053OriginalNormalizedTargetCore

/-! Literal original physical adjoint through the actual outgoing product
chart. Both first covariant jets, the metric trace, the scalar sign and
square-root-two normalization are inherited from the fixed original data. -/
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace BigOperators
namespace P053.OutgoingAdjointReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open KnotHolonomy.P002I02 Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037ActualNative
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open ASDNormalConventions
open P053OutgoingRegularTensor P053OutgoingDeepEnd
open OriginalRegularTensorPullback OutgoingOrdinaryConnectionChange
open _root_.P053.OutgoingOriginalMetricChange (regularParameter)

open NativeTargetJets P038Geometry
section MetricBasis
universe um
variable {M0 : Type um} [TopologicalSpace M0]
  (A0 : NativeAtlasData M0) (g0 : NativeMetricData A0)

theorem basis_readback (i : A0.Chart) (z : A0.Model) (hz : z ∈ A0.domain i)
    (j : Fin A0.dimension) :
    (metricUnitBasis (g0.tensor i z) (g0.symmetric i z hz) (g0.positive i z hz)
      (EuclideanSpace.basisFun (Fin A0.dimension) ℝ).toBasis) j =
        actualTangentFrame g0 i z j := by
  rw [metricUnitBasis_apply,actualTangentFrame_on g0 i z hz]

theorem basis_metric (i : A0.Chart) (z : A0.Model) (hz : z ∈ A0.domain i)
    (j k : Fin A0.dimension) :
    g0.tensor i z
      ((metricUnitBasis (g0.tensor i z) (g0.symmetric i z hz) (g0.positive i z hz)
        (EuclideanSpace.basisFun (Fin A0.dimension) ℝ).toBasis) j)
      ((metricUnitBasis (g0.tensor i z) (g0.symmetric i z hz) (g0.positive i z hz)
        (EuclideanSpace.basisFun (Fin A0.dimension) ℝ).toBasis) k) =
      if j = k then 1 else 0 := by
  rw [metricUnitBasis_apply,metricUnitBasis_apply]
  exact metricUnitFrame_orthonormal (g0.tensor i z) (g0.symmetric i z hz)
    (g0.positive i z hz) (EuclideanSpace.basisFun (Fin A0.dimension) ℝ).toBasis j k
end MetricBasis

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (paired : Paired x d n S hn anchor)
  (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap) (y₀ : P053OutgoingDeepEnd.fixedSheetBoundaryDomain x d n hn R cap a₀)
  (pos : PositiveNormalConvention S)

attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth
open OutgoingRegularJetTransport
open NativeTargetJets P038Geometry
variable [T2Space (KnotHolonomy.FullContracts20261013.Completion.Ambient d.disk)]


local notation "A" => outgoingCylinderNativeAtlas x d n hn
local notation "G" => P037CylinderMetric.outgoingCylinder x d n hn S anchor paired.B
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "C" => SignedGlobalJets.connection A G V
local notation "pull" => P053OutgoingProductTensor.linear x d n hn R cap a₀ y₀ S hS hAb anchor paired pos

/-- The right hand side uses exactly the two normalized original compact
cores, pulled by the original all-slot tensor map. -/
def productAdjoint (a : E29RetainedI13.targetCore S hS)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4) : NativeOrdered 4 1 V :=
  -(orderedCovariantTensor C ia
    (pull 0 ia (OriginalNormalizedTargetCore.scalar S hS a)) z) -
  nativeDivergenceContraction («V» := fun _ => V) G ia z
    (orderedCovariantTensor C ia
      (pull 2 ia (OriginalNormalizedTargetCore.two S hS a)) z)

theorem ordinary_readback (a : E29RetainedI13.targetCore S hS)
    (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b)
    (v : Fin 1 → NativeE 4) :
    (RetainedI13PhysicalGraph.adjoint S hS a).val (.inr b)
      (coordinateChange x d n hn S R cap a₀ y₀ ia b z)
      (fun j => fderiv ℝ (coordinateChange x d n hn S R cap a₀ y₀ ia b) z (v j)) =
    frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z
      (productAdjoint x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia z v) := by
  let F := coordinateChange x d n hn S R cap a₀ y₀ ia b
  let U := localDomain x d n hn S R cap a₀ y₀ ia b
  let D : NativeE 4 ≃L[ℝ] NativeE 4 := SmoothLocalInverse.derivativeEquiv U F
    (OutgoingOrdinaryLocalInverse.derivative_injective x d n hn S hS anchor paired.B R cap a₀ y₀ ia b) z hz
  have hD (w : NativeE 4) : D w = fderiv ℝ F z w :=
    congrArg (fun T : NativeE 4 →L[ℝ] NativeE 4 => T w)
      (SmoothLocalInverse.derivativeEquiv_eq U F
        (OutgoingOrdinaryLocalInverse.derivative_injective x d n hn S hS anchor paired.B R cap a₀ y₀ ia b) z hz)
  let e0 := (EuclideanSpace.basisFun (Fin (A).dimension) ℝ).toBasis
  let e : Module.Basis (Fin 4) ℝ (NativeE 4) :=
    metricUnitBasis ((G).tensor ia z) ((G).symmetric ia z hz.1.1)
      ((G).positive ia z hz.1.1) e0
  have he (j : Fin 4) : e j = actualTangentFrame G ia z j :=
    basis_readback A G ia z hz.1.1 j
  have horth (j k : Fin 4) :
      (originalNativeMetric S hS).tensor (.inr b) (F z) (D (e j)) (D (e k)) =
        if j=k then 1 else 0 := by
    rw [hD,hD]
    change originalNativeMetricTensor S (.inr b) (F z)
      (fderiv ℝ F z (e j)) (fderiv ℝ F z (e k)) = _
    rw [OutgoingOrdinaryConnectionChange.metric x d n hn S hS anchor paired.B R cap a₀ y₀ ia b z hz]
    exact basis_metric A G ia z hz.1.1 j k
  let a0 := OriginalNormalizedTargetCore.scalar S hS a
  let a2 := OriginalNormalizedTargetCore.two S hS a
  let s0 := orderedCovariantTensor C ia (pull 0 ia a0) z
  let s2 := orderedCovariantTensor C ia (pull 2 ia a2) z
  have h0 (w : Fin 1 → NativeE 4) :=
    OutgoingFirstJetReadback.native_covariant x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a0 ia b z hz w
  have h2 (w : Fin 3 → NativeE 4) :=
    OutgoingFirstJetReadback.native_covariant x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a2 ia b z hz w
  have hs0 : ∀ w : Fin 1 → NativeE 4,
      orderedCovariantTensor (originalNativeConnection S hS) (.inr b)
        (fun y => normalizedScalarLift («A» := originalNativeAtlas S) («V» := fun _ => AdjointModel)
          (.inr b) (a.1.val (.inr b) y Fin.elim0,a.2.val.val (.inr b) y)) (F z)
        (fun j => D (w j)) =
      frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z (s0 w) := by
    intro w
    simpa only [a0,OriginalNormalizedTargetCore.scalar_field,hD] using h0 w
  have hs2 : ∀ w : Fin 3 → NativeE 4,
      orderedCovariantTensor (originalNativeConnection S hS) (.inr b)
        (fun y => normalizedFormLift («A» := originalNativeAtlas S) («V» := fun _ => AdjointModel)
          (.inr b) (a.1.val (.inr b) y Fin.elim0,a.2.val.val (.inr b) y)) (F z)
        (fun j => D (w j)) =
      frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z (s2 w) := by
    intro w
    simpa only [a2,OriginalNormalizedTargetCore.two_field,hD] using h2 w
  have htrace := CrossMetricTrace.normalized_from_jets
    (originalNativeAtlas S) (originalNativeMetric S hS) (.inr b) (F z)
    (coordinateChange_mem x d n hn S R cap a₀ y₀ ia b z hz) e D
    (frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z) horth
    (originalNativeConnection S hS)
    (fun y => (a.1.val (.inr b) y Fin.elim0,a.2.val.val (.inr b) y)) s0 s2 hs0 hs2 v
  have ha := congrArg (fun T : NativeOrdered 4 1 AdjointModel =>
      T (fun j => fderiv ℝ F z (v j)))
    (RetainedI13PhysicalGraph.adjoint_original S hS a (.inr b) (F z)
      (coordinateChange_mem x d n hn S R cap a₀ y₀ ia b z hz))
  have hproduct : productAdjoint x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia z v =
      -(s0 v) - ∑ j, s2 ![e j,e j,v 0] := by
    change -(s0 v) - nativeDivergenceContraction («V» := fun _ => V) G ia z s2 v = _
    rw [nativeDivergenceContraction_apply]
    simp only [he]
    all_goals rfl
  have hslots : (fun j => D (v j)) = (fun j => fderiv ℝ F z (v j)) :=
    funext (fun j => hD (v j))
  have hinput := congrArg (fun slots : Fin 1 → NativeE 4 =>
      nativeNormalizedAdjoint (originalNativeMetric S hS)
        (originalNativeConnection S hS) (.inr b)
        (fun y => (a.1.val (.inr b) y Fin.elim0,a.2.val.val (.inr b) y)) (F z) slots)
    hslots
  have houtput := congrArg (frame x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z) hproduct
  exact ha.trans (hinput.symm.trans (htrace.trans houtput.symm))


theorem product_readback (a : E29RetainedI13.targetCore S hS)
    (ia : OutgoingChartIndex x d n hn × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n hn S R cap a₀ y₀ ia b) :
    pull 1 ia (RetainedI13PhysicalGraph.adjoint S hS a) z =
      productAdjoint x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia z := by
  apply ContinuousMultilinearMap.ext
  intro v
  apply (frameIso x d n hn S hS hAb anchor paired R cap a₀ y₀ ia b z).injective
  exact (tensor_readback x d n hn S hS hAb anchor paired R cap a₀ y₀ pos
    (RetainedI13PhysicalGraph.adjoint S hS a) ia b z hz v).symm.trans
      (ordinary_readback x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia b z hz v)


theorem productAdjoint_smooth (a : E29RetainedI13.targetCore S hS)
    (ia : OutgoingChartIndex x d n hn × ℝ) :
    ContDiffOn ℝ ∞ (productAdjoint x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia)
      (P053OutgoingProductTensor.deepDomain x d n hn ia) := by
  let U := P053OutgoingProductTensor.deepDomain x d n hn ia
  have hU : IsOpen U := P053OutgoingProductTensor.deepDomain_open x d n hn ia
  have hΓ := (SignedGlobalJets.christoffel_smooth A G V ia).mono
    (fun y (hy : y ∈ U) => hy.1)
  have hC : ContDiffOn ℝ ∞ ((C).coefficient ia) U := contDiffOn_const
  have h0 := orderedCovariantTensor_smooth C ia
    (pull 0 ia (OriginalNormalizedTargetCore.scalar S hS a)) U hU
    (P053OutgoingProductTensor.linear_smooth x d n hn R cap a₀ y₀ S hS hAb anchor paired pos
      (OriginalNormalizedTargetCore.scalar S hS a) ia) hC hΓ
  have h2 := orderedCovariantTensor_smooth C ia
    (pull 2 ia (OriginalNormalizedTargetCore.two S hS a)) U hU
    (P053OutgoingProductTensor.linear_smooth x d n hn R cap a₀ y₀ S hS hAb anchor paired pos
      (OriginalNormalizedTargetCore.two S hS a) ia) hC hΓ
  have hd := (nativeDivergenceContraction_smooth
    (P037OriginalFlat.nativeCoefficients x d S hS hAb anchor A) G ia).mono
      (fun y (hy : y ∈ U) => hy.1)
  exact h0.neg.sub (hd.clm_apply h2)

theorem regular_product_readback (a : E29RetainedI13.targetCore S hS)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4)
    (hz : z ∈ P053OutgoingRegularTensor.domain x d n hn R cap a₀ y₀ ia) :
    pull 1 ia (RetainedI13PhysicalGraph.adjoint S hS a) z =
      productAdjoint x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia z := by
  let p := P053OutgoingRegularTensor.sourcePoint x d n hn R cap a₀ y₀ S ia z
  have hc : p ∈ (chartAt (NativeE 4) p).source := mem_chart_source _ _
  have hf : p ∈ originalRegularFrameBase S p := originalRegularFrameBase_self S p
  exact product_readback x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia p z ⟨hz,hc,hf⟩

/-- The equality includes the whole original singular axis. -/
theorem full_axis_readback (a : E29RetainedI13.targetCore S hS)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : NativeE 4)
    (hz : z ∈ P053OutgoingProductTensor.deepDomain x d n hn ia) :
    pull 1 ia (RetainedI13PhysicalGraph.adjoint S hS a) z =
      productAdjoint x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia z := by
  have he : EqOn (pull 1 ia (RetainedI13PhysicalGraph.adjoint S hS a))
      (productAdjoint x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia)
      (P053OutgoingProductTensor.deepDomain x d n hn ia ∩ P053OutgoingProductTensor.regularLocus x d n hn ia) := by
    intro y hy
    exact regular_product_readback x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia y
      (by rwa [P053OutgoingProductTensor.regularDomain_eq x d n hn R cap a₀ y₀])
  exact he.of_subset_closure
    (P053OutgoingProductTensor.linear_smooth x d n hn R cap a₀ y₀ S hS hAb anchor paired pos
      (RetainedI13PhysicalGraph.adjoint S hS a) ia).continuousOn
    (productAdjoint_smooth x d n hn S hS hAb anchor paired R cap a₀ y₀ pos a ia).continuousOn
    inter_subset_left
    (P053OutgoingProductTensor.regular_density x d n hn S hS ia
      (P053OutgoingProductTensor.deepDomain x d n hn ia)
      (P053OutgoingProductTensor.deepDomain_open x d n hn ia) Subset.rfl) hz

#print axioms ordinary_readback
#print axioms product_readback
#print axioms full_axis_readback
end P053.OutgoingAdjointReadback
