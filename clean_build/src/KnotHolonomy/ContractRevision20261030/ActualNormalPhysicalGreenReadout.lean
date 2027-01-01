import KnotHolonomy.ContractRevision20261030.ActualNormalOrbifoldScalarTest
import KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent
import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalH1Transpose

set_option maxHeartbeats 8000000

/-! Pointwise readout of the already proved normal maximal/maximal H1
identity.  The same original cover differential, fiber isometry, full
source, genuine time correction and scalar current are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalPhysicalGreenReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeCanonicalNormalTensor NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalFullSourcePairing ActualPhysicalTransposeJetMatrix
open ActualNormalTransposeCovariantPairing ActualNormalCovariantMaximalWeak
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators ActualNormalTransposeH1Tests
open ActualBoundarySuspensionPhysicalTime ActualBoundarySuspensionPhysicalPairing
open ActualBoundarySuspensionNormalTimeReadout
open KnotHolonomy.ContractRevision20261030.ActualNormalOrbifoldScalarTest
open KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalEndFrameExtension_coverTangent
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i : Fin 4) :
    coverTangent nu (S.atlas.charts s).chart z
      (actualNormalEndFrameExtension S hS s circle0 side anchor z.val i) =
      actualParallelEndFrame S.completion nu circle0 side anchor i
        (coverPoint nu (S.atlas.charts s).chart z) := by
  simp only [actualNormalEndFrameExtension, dif_pos z.property, actualNormalEndFrameVector]
  exact actualNormalVectorPreimage_apply S hS s z _

theorem actualNormalPullback_endFrame_inner (A B : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i j : Fin 4) :
    inner ℝ
      (nativeNormalTensorPullback S s A z.val
        (fun _ => actualNormalEndFrameExtension S hS s circle0 side anchor z.val i))
      (nativeNormalTensorPullback S s B z.val
        (fun _ => actualNormalEndFrameExtension S hS s circle0 side anchor z.val j)) =
      inner ℝ
        (A (coverPoint nu (S.atlas.charts s).chart z)
          (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor i
            (coverPoint nu (S.atlas.charts s).chart z)))
        (B (coverPoint nu (S.atlas.charts s).chart z)
          (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor j
            (coverPoint nu (S.atlas.charts s).chart z))) := by
  simp only [actualNormalEndFrameExtension, dif_pos z.property, actualNormalEndFrameVector]
  exact actualNormalTensorPullback_inner_preimage S hS s A B z _ _

theorem actualNormalPullback_sub_smul (A B : CovariantTensor S.bundle 1) (c : ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    nativeNormalTensorPullback S s (A-c•B) z.val =
      nativeNormalTensorPullback S s A z.val-c•nativeNormalTensorPullback S s B z.val := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [nativeNormalTensorPullback_offAxis, ContinuousMultilinearMap.sub_apply,
    ContinuousMultilinearMap.smul_apply, nativeNormalTensorPullback_offAxis,
    nativeNormalTensorPullback_offAxis]
  simp only [Pi.sub_apply, Pi.smul_apply, ContinuousMultilinearMap.sub_apply,
    ContinuousMultilinearMap.smul_apply, map_sub, map_smul]

theorem actualNormalValuePairing_physical
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (F : CovariantTensor S.bundle 1) :
    actualNormalValuePairingOperator S hS s circle0 side anchor (nativeNormalTensorPullback S s F) z.val
      (nativeNormalTensorPullback S s
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi) z.val) =
      (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z.val *
        actualBoundarySuspensionMetricPairing S circle0 side anchor u chi F
          (coverPoint nu (S.atlas.charts s).chart z) := by
  rw [actualNormalValuePairingOperator_apply,
    actualBoundarySuspensionMetricPairing_originalFiber S hS circle0 side anchor u chi F _ hztail]
  dsimp only [actualNormalTransposeScalarValue]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [actualNormalPullback_endFrame_inner S hS s circle0 side anchor]
  exact real_inner_comm _ _

theorem actualNormalJetPairing_derivative_physical
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi psi : ℝ → ℝ)
    (f : Completion.Ambient disk → ℝ) (hf : AmbientOrbifoldSmooth S.bundle S.atlas f) :
    actualNormalJetPairingOperator S hS s circle0 side anchor
      (nativeNormalTensorPullback S s
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)) z.val
      (actualCoordinateDerivativeTensor
        (fun a => fderiv ℝ (actualNormalOrbifoldScalarTest S s f) z.val
          (EuclideanSpace.basisFun (Fin 4) ℝ a))
        (nativeNormalTensorPullback S s
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psi) z.val)) =
      (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z.val *
        actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi psi
          (fun q => f q.val) (coverPoint nu (S.atlas.charts s).chart z) := by
  rw [actualNormalJetPairingOperator_apply]
  dsimp only [actualBoundaryPhysicalGreenCurrent]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  rw [actualCoordinateDerivativeTensor_apply, real_inner_smul_right,
    ← actualModel_directional_sum,
    actualNormalOrbifoldScalarTest_fderiv S s f hf z,
    actualNormalEndFrameExtension_coverTangent S hS s circle0 side anchor,
    actualNormalPullback_endFrame_inner S hS s circle0 side anchor]
  ring

theorem actualNormalJetPairing_transpose_physical
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi psi psiTime : ℝ → ℝ) (D : NormalTwoTensor)
    (hR : ∀ i : Fin 4,
      let L := actualNormalEndFrameExtension S hS s circle0 side anchor z.val;
      -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
        D ![L d,L r]) =
        nativeNormalTensorPullback S s (actualPhysicalFullSourceEncoding S circle0 side anchor v y psi psiTime)
          z.val (fun _ => L i) -
        (2 : ℝ) • nativeNormalTensorPullback S s
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psiTime)
            z.val (fun _ => L i)) :
    actualNormalJetPairingOperator S hS s circle0 side anchor
      (nativeNormalTensorPullback S s
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)) z.val D =
      -((nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z.val *
        actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
          (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y psi psiTime)
          (coverPoint nu (S.atlas.charts s).chart z)) := by
  let A := nativeNormalTensorPullback S s
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
  let R := actualPhysicalTransposeSourceEncoding S circle0 side anchor v y psi psiTime
  let L := actualNormalEndFrameExtension S hS s circle0 side anchor z.val
  have hmodel : nativeNormalTensorPullback S s R z.val =
      nativeNormalTensorPullback S s (actualPhysicalFullSourceEncoding S circle0 side anchor v y psi psiTime) z.val -
        (2 : ℝ) • nativeNormalTensorPullback S s
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psiTime) z.val :=
    actualNormalPullback_sub_smul S s _ _ (2 : ℝ) z
  have hr (i : Fin 4) :
      -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
        D ![L d,L r]) = nativeNormalTensorPullback S s R z.val (fun _ => L i) := by
    rw [hmodel, ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.smul_apply]
    exact hR i
  have hp := actualFiniteTransposeRows_pairing (actualPhysicalCoulombCoefficient (if side then 1 else -1))
    (fun i => A z.val (fun _ => L i)) (fun i => nativeNormalTensorPullback S s R z.val (fun _ => L i))
    (fun d r => D ![L d,L r]) hr
  have he : -(actualNormalJetPairingOperator S hS s circle0 side anchor A z.val D) =
      actualNormalValuePairingOperator S hS s circle0 side anchor (nativeNormalTensorPullback S s R)
        z.val (A z.val) := by
    rw [actualNormalJetPairingOperator_apply, actualNormalValuePairingOperator_apply]
    dsimp only [actualNormalTransposeScalarValue]
    rw [← mul_neg, hp]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _
  have hv := actualNormalValuePairing_physical S hS s circle0 side anchor z hztail u chi R
  change actualNormalJetPairingOperator S hS s circle0 side anchor A z.val D = _
  rw [← hv]
  linarith only [he]

#print axioms actualNormalValuePairing_physical
#print axioms actualNormalJetPairing_derivative_physical
#print axioms actualNormalJetPairing_transpose_physical
end KnotHolonomy.ContractRevision20261030.ActualNormalPhysicalGreenReadout
end
