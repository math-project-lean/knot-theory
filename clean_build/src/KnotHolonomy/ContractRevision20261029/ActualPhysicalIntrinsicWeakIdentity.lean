import KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicTranspose
import KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicSource
import KnotHolonomy.ContractRevision20261029.ActualSupportedEndSource
import KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalPairingSupport

/-! The SAME original maximal graph has the intrinsic compact weak
identity, with the already constructed original rank-zero/rank-two full
source. Geometry supplies a common smooth parallel-time test patch before
all tests and rough fields. Both absolute L1 pairings are inherited from
the established actual physical maximal identity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicWeakIdentity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction NativeFredholm
open NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualPhysicalTargetTestConstruction ActualPhysicalParallelTargetJet
open ActualPhysicalIntrinsicTranspose ActualPhysicalIntrinsicSource
open ActualPhysicalMaximalWeakPairing ActualPhysicalMaximalPairingSupport
open ActualSupportedEndSuspension ActualSupportedEndSource ActualEndTargetTensor
open ActualCompactEndChartTests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualIntrinsicTransposePairing
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap)) :
    ASDGeometry.Complement S.completion → ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact fun q => -(∑ i : Fin 4,
    inner ℝ (actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chi q
      (fun _ : Fin 1 => actualParallelEndFrame S.completion nu z0 side anchor i q))
    (S.nativeAdjoint.val f q (actualParallelEndFrame S.completion nu z0 side anchor i q) +
      (2 : ℝ) • ∑ d : Fin 4,
        nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
          (fun x => (F x).toContinuousMultilinearMap) hF q
          ![actualParallelEndFrame S.completion nu z0 side anchor d q,
            actualParallelEndFrame S.completion nu z0 side anchor d q,
            actualParallelEndFrame S.completion nu z0 side anchor i q]))

def actualIntrinsicSourcePairing
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  inner ℝ (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime q Fin.elim0)
    (f q) + ∑ d : Fin 4, ∑ i : Fin 4,
    inner ℝ (actualSignedEndTwoSource S (if side then 1 else -1) z0 side anchor u w chi chiTime q
      ![actualParallelEndFrame S.completion nu z0 side anchor d q,
        actualParallelEndFrame S.completion nu z0 side anchor i q])
      (F q ![actualParallelEndFrame S.completion nu z0 side anchor d q,
        actualParallelEndFrame S.completion nu z0 side anchor i q])

include z0 in
theorem actualFullSourceScalarAt_eq_original
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualFullSourceScalarAt S side u w chi chiTime p =
      actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime
        (nativeProductEndPoint S.completion side p) Fin.elim0 := by
  rw [(actualSignedEndSource_atPoint S (if side then 1 else -1) z0 side anchor
    u w chi chiTime p ht).1,actualEndTargetScalarTensor_atPoint]
  rfl

theorem actualFullSourceTwoFormAt_eq_original
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    (actualFullSourceTwoFormAt S hS z0 side u w chi chiTime p ht).toContinuousMultilinearMap =
      actualSignedEndTwoSource S (if side then 1 else -1) z0 side anchor u w chi chiTime
        (nativeProductEndPoint S.completion side p) := by
  rw [(actualSignedEndSource_atPoint S (if side then 1 else -1) z0 side anchor
    u w chi chiTime p ht).2,actualEndTargetTwoTensor_atPoint S hS]
  rfl

include hS in
theorem actualPhysicalSourcePairing_targetDual_original
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (Z : ASDConfiguration.VectorField (G := S.completion))
    (heZ : Z q = actualParallelEndFrame S.completion nu z0 side anchor 0 q)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (hself : ∀ x, ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x) :
    actualPhysicalSourcePairing S z0 side anchor
      (actualTargetDualTestOneForm S.bundle S.metricData.metric Z f F) u w chi chiTime q =
        actualIntrinsicSourcePairing S z0 side anchor u w chi chiTime f F q := by
  obtain ⟨p,ht,rfl⟩ := hq
  rw [actualPhysicalSourcePairing_targetDual S hS z0 side anchor u w chi chiTime p ht Z heZ f F (hself _)]
  dsimp only
  unfold actualIntrinsicSourcePairing
  rw [actualFullSourceScalarAt_eq_original S z0 side anchor u w chi chiTime p ht]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact congrArg (fun T => T ![actualParallelEndFrame S.completion nu z0 side anchor d
      (nativeProductEndPoint S.completion side p),
    actualParallelEndFrame S.completion nu z0 side anchor i (nativeProductEndPoint S.completion side p)])
    (actualFullSourceTwoFormAt_eq_original S hS z0 side anchor u w chi chiTime p ht)

/-- The common actual geometric patch and time extension precede every
smooth target test, rough maximal pair and cutoff. -/
theorem exists_actualIntrinsicTargetTestPatch
    (q0 : ASDGeometry.Complement S.completion) (hq0 : q0 ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ (Z : ASDConfiguration.VectorField (G := S.completion)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) _)) ∧
      ∃ U : Set (ASDGeometry.Complement S.completion), IsOpen U ∧ q0 ∈ U ∧
        U ⊆ actualPhysicalTailSet S side ∧ ∀ q ∈ U,
          Z =ᶠ[𝓝 q] actualParallelEndFrame S.completion nu z0 side anchor 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨p,ht,rfl⟩ := hq0
  obtain ⟨Z,hZ,heZ⟩ := exists_actualPhysicalTargetTestField S z0 side anchor p
  obtain ⟨V,hV,hVo,hqV⟩ := mem_nhds_iff.mp heZ
  refine ⟨Z,hZ,V ∩ actualPhysicalTailSet S side,hVo.inter (actualPhysicalTailSet_isOpen S side),
    ⟨hqV,⟨p,ht,rfl⟩⟩,inter_subset_right,?_⟩
  intro q hq
  filter_upwards [hVo.mem_nhds hq.1] with x hx
  exact hV hx

include hS in
theorem actualMaximalGraph_intrinsic_compact_integral
    (Z : ASDConfiguration.VectorField (G := S.completion))
    (hZ : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) _)))
    (U : Set (ASDGeometry.Complement S.completion)) (hUtail : U ⊆ actualPhysicalTailSet S side)
    (hZgerm : ∀ q ∈ U, Z =ᶠ[𝓝 q] actualParallelEndFrame S.completion nu z0 side anchor 0)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap))
    (hself : ∀ x, ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C) (hCU : C ⊆ U)
    (hfC : ∀ q ∉ C, f q = 0) (hFC : ∀ q ∉ C, F q = 0)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    IntegrableOn (actualIntrinsicTransposePairing S z0 side anchor u chi f F hF) C S.measure ∧
    IntegrableOn (actualIntrinsicSourcePairing S z0 side anchor u w chi chiTime f F) C S.measure ∧
    (∫ q in C, actualIntrinsicTransposePairing S z0 side anchor u chi f F hF q ∂S.measure) =
      ∫ q in C, actualIntrinsicSourcePairing S z0 side anchor u w chi chiTime f F q ∂S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let a := actualTargetDualTestOneForm S.bundle S.metricData.metric Z f F
  have ha := actualTargetDualTestOneForm_smooth S.bundle S.adjoint S.metricData.metric Z hZ f hf F hF
  have hCa := actualTargetDualTestOneForm_support S.bundle S.metricData.metric Z f F C hfC hFC
  have hCtail : C ⊆ actualPhysicalTailSet S side := hCU.trans hUtail
  have hCend : C ⊆ physicalEndOpen S.completion side := hCtail.trans (actualPhysicalTailSet_subset_end S side)
  have hL1 := actualPhysicalMaximal_pairings_integrable S hS z0 side anchor a ha C hC hCend hCa
    u w chi chiTime hchi hchiTime hcchi
  have hI := actualMaximalGraph_physicalWeak_compact_integral S hS z0 side anchor a ha C hC hCend hCa
    u w chi chiTime hchi hchiTime hcchi hCtail huw hs
  have hTP : actualPhysicalTransposePairing S hS z0 side anchor a ha C hC hCend hCa u chi =ᵐ[
      S.measure.restrict C] actualIntrinsicTransposePairing S z0 side anchor u chi f F hF := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with q hq
    have hZq := hZgerm q (hCU hq)
    obtain ⟨p,ht,rfl⟩ := hCtail hq
    exact actualPhysicalTransposePairing_targetDual S hS z0 side anchor p ht Z hZ hZq f hf F hF hself
      C hC hCend hfC hFC u chi
  have hSP : actualPhysicalSourcePairing S z0 side anchor a u w chi chiTime =ᵐ[
      S.measure.restrict C] actualIntrinsicSourcePairing S z0 side anchor u w chi chiTime f F := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with q hq
    exact actualPhysicalSourcePairing_targetDual_original S hS z0 side anchor u w chi chiTime q
      (hCtail hq) Z (hZgerm q (hCU hq)).self_of_nhds f F hself
  exact ⟨(hL1.1.mono_set hCtail).congr hTP,(hL1.2.mono_set hCtail).congr hSP,
    (integral_congr_ae hTP).symm.trans (hI.trans (integral_congr_ae hSP))⟩

#print axioms actualPhysicalSourcePairing_targetDual_original
#print axioms exists_actualIntrinsicTargetTestPatch
#print axioms actualMaximalGraph_intrinsic_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicWeakIdentity
end
