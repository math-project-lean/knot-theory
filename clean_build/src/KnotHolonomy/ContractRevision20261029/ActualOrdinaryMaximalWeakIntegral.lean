import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCompactIntegral
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTranspose
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalSource

/-! The original maximal graph in the actual ordinary chart, with
both absolute L1 statements and its literal scalar/two-form source.
No ordinary H1 or distributional equation is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryMaximalWeakIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryRankTwoGreen ActualOrdinaryReferenceGreen
open ActualOrdinaryCompactIntegral ActualOrdinaryPhysicalTranspose ActualOrdinaryPhysicalSource
open ActualScalarTestCovariantReadout ActualPhysicalIntrinsicWeakIdentity
open ActualSupportedEndSuspension ActualSupportedEndSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualOrdinaryEndTranspose (q : ASDGeometry.Complement S.completion)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) : Model 4 → ℝ :=
  actualOrdinaryWeightedTranspose S q
    (fun j => ordinaryTensorCoefficient S q
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi) (fun _ => j))
    (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0)
    (fun j k => ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![j,k])

def actualOrdinaryEndSource (q : ASDGeometry.Complement S.completion)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) : Model 4 → ℝ :=
  actualOrdinaryWeightedSource S q
    (ordinaryTensorCoefficient S q (actualSignedEndScalarSource S (if side then 1 else -1)
      side anchor u w chi chiTime) Fin.elim0)
    (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0)
    (fun j k => ordinaryTensorCoefficient S q (actualSignedEndTwoSource S (if side then 1 else -1)
      circle0 side anchor u w chi chiTime) ![j,k])
    (fun j k => ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![j,k])

theorem actualMaximalGraph_ordinary_compact_integral
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (Z : ASDConfiguration.VectorField (G := S.completion))
    (hZ : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) _)))
    (U : Set (ASDGeometry.Complement S.completion)) (hUtail : U ⊆ actualPhysicalTailSet S side)
    (hZgerm : ∀ x ∈ U, Z =ᶠ[𝓝 x] actualParallelEndFrame S.completion nu circle0 side anchor 0)
    (hPU : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ∀ z ∈ P, (extChartAt (𝓡 4) q).symm z ∈ U)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap))
    (hself : ∀ x, ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x)
    (hfC : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ∀ x ∉ (extChartAt (𝓡 4) q).symm '' P, f x = 0)
    (hFC : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ∀ x ∉ (extChartAt (𝓡 4) q).symm '' P, F x = 0)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    IntegrableOn (actualOrdinaryEndTranspose S circle0 side anchor q u chi f F) P ∧
      IntegrableOn (actualOrdinaryEndSource S circle0 side anchor q u w chi chiTime f F) P ∧
      (∫ z in P, actualOrdinaryEndTranspose S circle0 side anchor q u chi f F z) =
        ∫ z in P, actualOrdinaryEndSource S circle0 side anchor q u w chi chiTime f F z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let C := (extChartAt (𝓡 4) q).symm '' P
  have htarget : P ⊆ (extChartAt (𝓡 4) q).target := fun z hz => (hPQ hz).1
  have hC := (ordinaryChart_compact_image S.completion q P hP htarget).1
  have hCU : C ⊆ U := by
    rintro x ⟨z,hz,rfl⟩
    exact hPU z hz
  let TP := actualIntrinsicTransposePairing S circle0 side anchor u chi f F hF
  let SP := actualIntrinsicSourcePairing S circle0 side anchor u w chi chiTime f F
  have hw := actualMaximalGraph_intrinsic_compact_integral S hS circle0 side anchor
    Z hZ U hUtail hZgerm f hf F hF hself C hC hCU hfC hFC
    u w chi chiTime hchi hchiTime hcchi huw hs
  have hT := (actualOrdinaryChart_compact_integrable_iff S.completion S.metricData.metric S.measure
    hS.volume q P hP htarget TP).mp hw.1
  have hR := (actualOrdinaryChart_compact_integrable_iff S.completion S.metricData.metric S.measure
    hS.volume q P hP htarget SP).mp hw.2.1
  have hTeq : (fun z => Real.sqrt (ASDGeometry.chartMetricGram S.completion S.metricData.metric q z).det *
      TP ((extChartAt (𝓡 4) q).symm z)) =ᵐ[volume.restrict P]
      actualOrdinaryEndTranspose S circle0 side anchor q u chi f F := by
    filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
    exact actualIntrinsicTransposePairing_ordinary S hS circle0 side anchor q z (hPQ hz)
      (hUtail (hPU z hz)) u chi f hf F hF
  have hSeq : (fun z => Real.sqrt (ASDGeometry.chartMetricGram S.completion S.metricData.metric q z).det *
      SP ((extChartAt (𝓡 4) q).symm z)) =ᵐ[volume.restrict P]
      actualOrdinaryEndSource S circle0 side anchor q u w chi chiTime f F := by
    filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
    exact actualIntrinsicSourcePairing_ordinary S hS circle0 side anchor q z (hPQ hz)
      (hUtail (hPU z hz)) u w chi chiTime f F
  refine ⟨hT.congr hTeq,hR.congr hSeq,?_⟩
  have hTi := actualOrdinaryChart_compact_integral S.completion S.metricData.metric S.measure
    hS.volume q P hP htarget TP
  have hSi := actualOrdinaryChart_compact_integral S.completion S.metricData.metric S.measure
    hS.volume q P hP htarget SP
  exact (integral_congr_ae hTeq).symm.trans
    (hTi.symm.trans (hw.2.2.trans (hSi.trans (integral_congr_ae hSeq))))

#print axioms actualMaximalGraph_ordinary_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryMaximalWeakIntegral
end

