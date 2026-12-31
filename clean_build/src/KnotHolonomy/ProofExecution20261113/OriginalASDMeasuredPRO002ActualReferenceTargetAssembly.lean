import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyTargetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002UniformFullAxisCores
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineFirstJetUnit
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetFiberInverse

open scoped Matrix Matrix.Norms.Elementwise

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualCovariantNativeTargetRows.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualSignedCovariantTarget
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private tracePart antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualCovariantNativeTargetRows
universe u

/-- Affine target restoration is read in exactly the same physical tangent
directions and adjoint trivialization from which its coefficients came. -/
theorem same_affine_target_returns_its_literal_physical_scalar_and_pair_values
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : Model 4 ≃L[ℝ] Model 4) (y : TargetFull),
      let C := S.atlas.charts s
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
        (L (EuclideanSpace.single i (1 : ℝ)))
      actualTargetColor (C.fiberIsometry z
        (actualOriginalCoverTensorReturnAt S hGeom s z 0
          (actualTargetAffineScalar L y) Fin.elim0)) = y.ofLp.1 ∧
      ∀ l : Fin 6,
        actualTargetColor (C.fiberIsometry z
          (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (actualTargetAffineTwo L y)
            ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)])) =
          actualTargetColumn l y := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s z L y C dir
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  have h := same_actual_affine_target_restoration_has_the_original_pair_values L y
  constructor
  · change actualTargetColor (C.fiberIsometry z ((C.fiberIsometry z).symm
      (actualTargetAffineScalar L y (fun i => e.symm (Fin.elim0 i))))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hEmpty : (fun i : Fin 0 => e.symm (Fin.elim0 i)) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [hEmpty]
    exact h.1
  · intro l
    change actualTargetColor (C.fiberIsometry z ((C.fiberIsometry z).symm
      (actualTargetAffineTwo L y (fun i => e.symm
        (![e (L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ))),
          e (L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ)))] i))))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hArgs : (fun i : Fin 2 => e.symm
        (![e (L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ))),
          e (L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ)))] i)) =
        ![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] := by
      funext i
      fin_cases i <;> simp
    rw [hArgs]
    exact h.2 l

/-- Projection of the actual normalized first tensor to the native scalar
and self-dual output agrees with projection in the same retained affine
axes and return through those axes. This is a pointwise identity of the
original CFC values, including the original positive trace convention. -/
theorem same_actual_covariant_affine_target_has_the_original_native_first_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : Model 4 ≃L[ℝ] Model 4),
      let C := S.atlas.charts s
      let q := ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
        (L (EuclideanSpace.single i (1 : ℝ)))
      let epsilon := if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1
      let g := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
      let rows := fun j : Fin 4 => (WithLp.toLp 2 (fun a : Fin 3 × Fin 4 =>
        (actualTargetColor (C.fiberIsometry z (T q ![dir j,dir a.2]))).ofLp a.1) : TargetTwelve)
      let full := actualCovariantTarget g epsilon rows
      nativeFirstRows (preferredOrientationSign S.completion q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q)) =
        WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 0 (actualTargetAffineScalar L full)),
           CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s T z L C q gc dir epsilon g rows full
  let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun p =>
    tracePart (CovariantSobolev.tangentFrame p)
      (CovariantSobolev.metricGram S.metricData.metric p)⁻¹ (T p)
  let A : ASDClosedGraph.TwoForm S.bundle := fun p => antisymmetricPart (T p)
  have hPairRead (j i : Fin 4) (a : Fin 3) :
      (rows j).ofLp (a,i) =
        (actualTargetColor (C.fiberIsometry z (T q ![dir j,dir i]))).ofLp a := rfl
  have hTrace : actualTargetColor (C.fiberIsometry z (tr q Fin.elim0)) = full.ofLp.1 := by
    have hNative := same_original_native_trace_has_its_actual_affine_cover_row S hGeom s T z L
    change C.fiberIsometry z (tr q Fin.elim0) =
      ∑ i : Fin 4,∑ j : Fin 4,g⁻¹ i j •
        actualOriginalNativeTensorRawCoverRead S.bundle C 2 T z.val
          ![L (EuclideanSpace.single i (1 : ℝ)),L (EuclideanSpace.single j (1 : ℝ))] at hNative
    have hRaw (i j : Fin 4) : actualOriginalNativeTensorRawCoverRead S.bundle C 2 T z.val
        ![L (EuclideanSpace.single i (1 : ℝ)),L (EuclideanSpace.single j (1 : ℝ))] =
        C.fiberIsometry z (T q ![dir i,dir j]) := by
      rw [actual_original_native_tensor_raw_cover_read_apply]
      apply congrArg (C.fiberIsometry z)
      apply congrArg (T q)
      funext k
      fin_cases k <;> rfl
    rw [hNative]
    simp only [map_sum,map_smul]
    apply PiLp.ext
    intro a
    simp only [euclidean_sum_apply,PiLp.smul_apply,smul_eq_mul]
    change (∑ i : Fin 4,∑ j : Fin 4,g⁻¹ i j *
        (actualTargetColor (actualOriginalNativeTensorRawCoverRead S.bundle C 2 T z.val
          ![L (EuclideanSpace.single i (1 : ℝ)),L (EuclideanSpace.single j (1 : ℝ))])).ofLp a) =
      ∑ i : Fin 4,∑ j : Fin 4,g⁻¹ i j * (rows i).ofLp (a,j)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hRaw]
  have hExterior (i j : Fin 4) (a : Fin 3) :
      (actualTargetColor (C.fiberIsometry z (A q ![dir i,dir j]))).ofLp a =
        (rows i).ofLp (a,j) - (rows j).ofLp (a,i) := by
    change (actualTargetColor (C.fiberIsometry z
      (antisymmetricPart (T q) ![dir i,dir j]))).ofLp a = _
    rw [antisymmetricPart_read,map_sub,map_sub]
    rfl
  have hProjected (l : Fin 6) :
      actualTargetColor (C.fiberIsometry z
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric A q
          ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)])) =
        actualTargetColumn l full := by
    have hHodge : ASDGeometry.hodgeAt S.completion S.metricData.metric q (A q)
        ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
        epsilon • ∑ j : Fin 6,
          FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j •
            A q ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] :=
      same_original_hodge_has_its_actual_affine_cover_row S hGeom s z L (A q) l
    unfold ASDClosedGraph.selfDualPart
    simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,
      map_smul,map_add,hHodge,map_sum]
    apply PiLp.ext
    intro a
    simp only [PiLp.smul_apply,PiLp.add_apply,euclidean_sum_apply,
      smul_eq_mul,hExterior,actualTargetColumn_value,full,actualCovariantTarget,
      WithLp.ofLp_toLp,actualExteriorRow]
    ring
  have hReturn := same_affine_target_returns_its_literal_physical_scalar_and_pair_values
    S hGeom s z L full
  have hScalar : actualOriginalCoverTensorReturnAt S hGeom s z 0
      (actualTargetAffineScalar L full) = tr q := by
    apply ContinuousMultilinearMap.ext
    intro v
    have hEmpty : v = Fin.elim0 := Subsingleton.elim _ _
    rw [hEmpty]
    apply (C.fiberIsometry z).injective
    apply actualTargetColor.injective
    exact hReturn.1.trans hTrace.symm
  let e := L.trans (actualOriginalCoverNativeFrameEquiv S hGeom s z)
  let ret : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q :=
    (C.fiberIsometry z).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
      ((actualTargetTwoAlt full).compContinuousLinearMap e.symm.toContinuousLinearMap)
  have hRet : ret.toContinuousMultilinearMap =
      actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full) := by
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  have hAlt : ret = ASDClosedGraph.selfDualPart S.bundle S.metricData.metric A q := by
    let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.toLinearEquiv
    have hBasis (i : Fin 4) : basis i = dir i := by
      change e (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
      rw [EuclideanSpace.basisFun_apply]
      rfl
    apply same_six_actual_basis_pairs_determine_the_alternating_tensor basis
    intro l
    simp only [hBasis]
    change ret ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] = _
    apply (C.fiberIsometry z).injective
    apply actualTargetColor.injective
    exact ((congrArg (fun R => actualTargetColor (C.fiberIsometry z
      (R ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]))) hRet).trans
        (hReturn.2 l)).trans (hProjected l).symm
  have hTwo : actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full) =
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric A q).toContinuousMultilinearMap := by
    rw [←hRet,hAlt]
  rw [hScalar,hTwo]
  exact same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualCovariantNativeTargetRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualCovariantNativeTargetRows.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAffineTwelveRowsUnit.lean -/
section
section

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTwelveRows
universe u

local instance : NormedAddCommGroup CoverOneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ CoverOneTensor := ContinuousMultilinearMap.normedSpace

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private lowerCovariantMatrixRow colorBracketComponents euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

private def affineOneFormLinear : CoverOneTensor →L[ℝ]
    (Model 4 →L[ℝ] ASDAdjoint.AdjointModel) :=
  (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap

private theorem affineOneFormLinear_value (T : CoverOneTensor) (v : Model 4) :
    affineOneFormLinear T v = T ![v] := by
  change T (Fin.snoc 0 v) = _
  congr 1
  funext j
  fin_cases j
  rfl

/-- The original native rank-one row has the literal twelve coefficients in
both the retained affine base coordinates and the same covariant L slots.
The actual B, Christoffel map, rough tensor, and original weight are retained. -/
theorem same_actual_affine_covariant_row_has_its_literal_twelve_coordinates
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ s : Completion.Surface disk,
      let chart := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu chart.chart
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let e := EuclideanSpace.basisFun (Fin 4) ℝ
      let kappa := fun c d l : Fin 3 => b.repr
        (originalModelCommutatorBilinear (b (idx d)) (b (idx l))) (idx c)
      ∀ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
        ASDAdjoint.CoverConnectionCondition S.bundle chart S.adjoint
          S.reference.val.val S.nativeAdjoint B →
      ∀ (center : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
        (theta : Model 4 → CoverOneTensor) (x : Model 4),
        center + L x ∈ U → DifferentiableAt ℝ theta (center + L x) →
      ∀ (rough : CoverOneTensor) (f : Model 4 → ℝ),
        DifferentiableAt ℝ f (center + L x) →
      let coord := fun y : Model 4 => center + L y
      let pull := fun y => (theta (coord y)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap)
      let read := fun y => tensorBodyRead (pull y)
      let phi := fun y => f (coord y)
      let Aref := fun j : Fin 4 => originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))
      let A := fun (c : Fin 3) (j : Fin 4) =>
        b.repr (Aref j) (idx c) + b.repr (rough ![L (e j)]) (idx c)
      let Gamma := fun j i o : Fin 4 =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Y := fun j : Fin 4 => fderiv ℝ read x (e j) +
        referenceCovariantMatrix kappa Gamma A j (read x) +
        (fderiv ℝ phi x (e j) / phi x) • read x
      ∀ (j i : Fin 4) (c : Fin 3),
        (Y j).ofLp (c,i) = b.repr
          (actualOriginalCoverFirstJetTensor S hGeom s 1 B theta (coord x) ![L (e j),L (e i)] +
            originalModelCommutatorBilinear (rough ![L (e j)]) (theta (coord x) ![L (e i)]) +
            (f (coord x))⁻¹ • actualCoverFirstJetScalarSymbol 1
              (fderiv ℝ f (coord x)) (theta (coord x)) ![L (e j),L (e i)]) (idx c) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s chart U gc b idx e kappa B hB center L theta x hx htheta rough f hf
  intro coord pull read phi Aref A Gamma Y j i c
  have hPull (y : Model 4) (v : Model 4) : pull y ![v] = theta (coord y) ![L v] := by
    change theta (coord y) (fun j : Fin 1 => L (![v] j)) = _
    congr 1
    funext j
    fin_cases j
    rfl
  have hCoord : HasFDerivAt coord L.toContinuousLinearMap x := by
    exact L.toContinuousLinearMap.hasFDerivAt.const_add center
  let slot : CoverOneTensor →L[ℝ] CoverOneTensor :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin 1 => L.toContinuousLinearMap)
  have hPullDeriv : HasFDerivAt pull
      (slot.comp ((fderiv ℝ theta (coord x)).comp L.toContinuousLinearMap)) x := by
    exact slot.hasFDerivAt.comp x (htheta.hasFDerivAt.comp x hCoord)
  have hPhi : fderiv ℝ phi x (e j) = fderiv ℝ f (coord x) (L (e j)) := by
    have h := (hf.hasFDerivAt.comp x hCoord).fderiv
    change fderiv ℝ phi x = (fderiv ℝ f (coord x)).comp L.toContinuousLinearMap at h
    rw [h]
    rfl
  have hRead (T : CoverOneTensor) (c : Fin 3) (i : Fin 4) :
      (tensorBodyRead T).ofLp (c,i) = b.repr (T ![e i]) (idx c) := by
    rw [tensorBodyRead_has_all_twelve_literal_coordinates]
    change b.repr (T (fun _ : Fin 1 => e i)) (idx c) = b.repr (T ![e i]) (idx c)
    have hArgs : (fun _ : Fin 1 => e i) = ![e i] := by
      funext t
      fin_cases t
      rfl
    rw [hArgs]
  have hDerivative : fderiv ℝ read x = tensorBodyRead.comp (fderiv ℝ pull x) := by
    change fderiv ℝ ((tensorBodyRead : CoverOneTensor → BodyValue) ∘ pull) x =
      tensorBodyRead.comp (fderiv ℝ pull x)
    exact (tensorBodyRead.hasFDerivAt.comp x hPullDeriv.differentiableAt.hasFDerivAt).fderiv
  have hD : (fderiv ℝ read x (e j)).ofLp (c,i) =
      b.repr ((fderiv ℝ pull x (e j)) ![e i]) (idx c) := by
    rw [hDerivative]
    exact hRead _ c i
  have hRef : B (coord x) (L (e j)) = originalModelCommutatorBilinear (Aref j) :=
    same_original_model_skew_map_is_its_recovered_adjoint_action _ (hB.2.1 (coord x) hx (L (e j)))
  have hBracket : b.repr
      (B (coord x) (L (e j)) (pull x ![e i]) +
        originalModelCommutatorBilinear (rough ![L (e j)]) (pull x ![e i])) (idx c) =
        ∑ l : Fin 3, (∑ d : Fin 3, kappa c d l * A d j) *
          b.repr (pull x ![e i]) (idx l) := by
    rw [hRef]
    have hSum : originalModelCommutatorBilinear (Aref j) (pull x ![e i]) +
        originalModelCommutatorBilinear (rough ![L (e j)]) (pull x ![e i]) =
        originalModelCommutatorBilinear (Aref j + rough ![L (e j)]) (pull x ![e i]) := by
      simp only [map_add,ContinuousLinearMap.add_apply]
    rw [hSum]
    simpa only [A,kappa,idx,map_add,PiLp.add_apply] using
      colorBracketComponents color_dimension b (Aref j + rough ![L (e j)]) (pull x ![e i]) c
  have hMatrix := lowerCovariantMatrixRow
    (fun c l : Fin 3 => ∑ d : Fin 3, kappa c d l * A d j) (Gamma j) (read x) c i
  change (referenceCovariantMatrix kappa Gamma A j (read x)).ofLp (c,i) = _ at hMatrix
  have hFirst := same_actual_affine_rank_one_first_jet_has_its_pulled_connection_row
    S hGeom s B center L theta x htheta (e j) (e i)
  change actualOriginalCoverFirstJetTensor S hGeom s 1 B theta (coord x) ![L (e j),L (e i)] =
    (fderiv ℝ pull x (e j)) ![e i] + B (coord x) (L (e j)) (pull x ![e i]) -
      pull x ![L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))] at hFirst
  have hExpand : L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i))) =
      ∑ o : Fin 4, Gamma j i o • e o := by
    symm
    simpa only [Gamma,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i))))
  have hChristoffel :
      pull x ![L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))] =
        ∑ o : Fin 4, Gamma j i o • pull x ![e o] := by
    rw [←affineOneFormLinear_value,hExpand,map_sum]
    simp only [map_smul,affineOneFormLinear_value]
  rw [hChristoffel] at hFirst
  have hScalar : actualCoverFirstJetScalarSymbol 1 (fderiv ℝ f (coord x))
      (theta (coord x)) ![L (e j),L (e i)] =
        fderiv ℝ f (coord x) (L (e j)) • pull x ![e i] := by
    rw [hPull]
    unfold actualCoverFirstJetScalarSymbol
    rw [actual_original_cover_cutoff_jet_symbol_reconstruct]
    rfl
  simp only [map_add,PiLp.add_apply] at hBracket
  simp only [Y,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hD,hMatrix,read,hRead,
    hFirst,hScalar,←hPull,map_add,map_sub,map_sum,map_smul,PiLp.add_apply,PiLp.sub_apply,
    PiLp.smul_apply,euclidean_sum_apply,smul_eq_mul,hPhi,phi]
  rw [← hBracket]
  simp only [div_eq_mul_inv]
  ring

open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension

/-- The retained signed lower matrix is exactly the principal symbol applied
to the same reference, Christoffel and logarithmic-weight correction rows. -/
theorem same_signed_lower_matrix_is_the_literal_covariant_row_sum
    (kappa : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) (epsilon : ℝ)
    (Gamma : Model 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Aref : Model 4 → Fin 3 → Fin 4 → ℝ) (phi : Model 4 → ℝ)
    (x : Model 4) (v : BodyValue) (D : Fin 4 → BodyValue) :
    (∑ j : Fin 4, signedPrincipal (g x) epsilon j
      (D j + referenceCovariantMatrix kappa (Gamma x) (Aref x) j v +
        (fderiv ℝ phi x (EuclideanSpace.single j 1) / phi x) • v)) =
      (∑ j : Fin 4, signedPrincipal (g x) epsilon j (D j)) +
        signedLowerCoefficient kappa g epsilon Gamma Aref phi x v := by
  classical
  simp only [signedLowerCoefficient,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_add,
    Finset.sum_add_distrib]
  abel

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTwelveRows

end -- original noncomputable section
end -- isolated draft

end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAffineTwelveRowsUnit.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002ActualAffineTwelveRows
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualSignedCovariantTarget
open OriginalASDMeasuredPRO002ActualCovariantNativeTargetRows
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows
universe u
abbrev V := Model 4
local instance : NormedAddCommGroup CoverOneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ CoverOneTensor := ContinuousMultilinearMap.normedSpace

/-- A supplied actual normalized covariant tensor gives the same signed
reference differential row in the retained affine coordinates. The reference
connection B and weight lift f are caller supplied and are not selected again. -/
theorem same_given_normalized_tensor_has_the_literal_signed_affine_reference_target
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
    ∀ (f : V → ℝ) (theta : V → CoverOneTensor) (Tn : ASDAdjoint.CovariantTensor S.bundle 2)
      (center : V) (L : V ≃L[ℝ] V) (z : Z),
      DifferentiableAt ℝ theta z.val → DifferentiableAt ℝ f z.val →
      (∀ v : Fin 2 → V,
        C.fiberIsometry z (Tn (ASDAdjoint.coverPoint nu C.chart z)
          (fun i => ASDAdjoint.coverTangent nu C.chart z (v i))) =
          actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
            (f z.val)⁻¹ • actualCoverFirstJetScalarSymbol 1
              (fderiv ℝ f z.val) (theta z.val) v) →
      let x := L.symm (z.val-center)
      let coord := fun y : V => center+L y
      let read := fun y : V => tensorBodyRead ((theta (coord y)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap))
      let phi := fun y : V => f (coord y)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let kappa := fun c d l : Fin 3 => b.repr
        (originalModelCommutatorBilinear (b (idx d)) (b (idx l))) (idx c)
      let g := fun y : V => affineCoverGram (CovariantSobolev.metricGram gc (coord y)) L
      let Gamma := fun (y : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord y) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (y : V) (c : Fin 3) (j : Fin 4) =>
        b.repr (originalModelAdjointCoefficientRecovery (B (coord y) (L (e j)))) (idx c)
      let q := ASDAdjoint.coverPoint nu C.chart z
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z (L (e i))
    ∀ (epsilon : ℝ),
      (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) = epsilon →
      (g x).PosDef → (actualSignedTargetCrossBlock (g x) epsilon).det ≠ 0 →
      let row := (∑ j : Fin 4, signedPrincipal (g x) epsilon j (fderiv ℝ read x (e j))) +
        signedLowerCoefficient kappa g epsilon Gamma Aref phi x (read x)
      let full := actualSignedTargetRestore (g x) epsilon row
      nativeFirstRows (preferredOrientationSign S.completion q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis (Tn q)) =
        WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            q ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 0 (actualTargetAffineScalar L full)),
           CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            q ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s C U Z gc B hB f theta Tn center L z hTheta hF hNative
    x coord read phi e b idx kappa g Gamma Aref q dir epsilon hOrientation hPos hDet row full
  have hCoord : coord x = z.val := by
    change center+L (L.symm (z.val-center)) = z.val
    rw [L.apply_symm_apply]
    abel
  let Y : Fin 4 → BodyValue := fun j => fderiv ℝ read x (e j) +
    referenceCovariantMatrix kappa (Gamma x) (Aref x) j (read x) +
    (fderiv ℝ phi x (e j) / phi x) • read x
  let nativeRows : Fin 4 → TargetTwelve := fun j => WithLp.toLp 2
    (fun a : Fin 3 × Fin 4 => (actualTargetColor (C.fiberIsometry z
      (Tn q ![dir j,dir a.2]))).ofLp a.1)
  have hTwelve := same_actual_affine_covariant_row_has_its_literal_twelve_coordinates
    S hGeom s B hB center L theta x
    (by change coord x ∈ U; rw [hCoord]; exact z.property.1)
    (by change DifferentiableAt ℝ theta (coord x); rw [hCoord]; exact hTheta)
    (0 : CoverOneTensor) f
    (by change DifferentiableAt ℝ f (coord x); rw [hCoord]; exact hF)
  have hRows : nativeRows = Y := by
    funext j
    apply PiLp.ext
    rintro ⟨c,i⟩
    have hN := hNative ![L (e j),L (e i)]
    have hArgs : (fun t : Fin 2 => ASDAdjoint.coverTangent nu C.chart z
        (![L (e j),L (e i)] t)) = ![dir j,dir i] := by
      funext t
      fin_cases t <;> rfl
    rw [hArgs] at hN
    change (actualTargetColor (C.fiberIsometry z (Tn q ![dir j,dir i]))).ofLp c = _
    rw [hN]
    have h := hTwelve j i c
    change b.repr
      (actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val ![L (e j),L (e i)] +
        (f z.val)⁻¹ • actualCoverFirstJetScalarSymbol 1
          (fderiv ℝ f z.val) (theta z.val) ![L (e j),L (e i)]) (idx c) =
      (Y j).ofLp (c,i)
    have hExplicit : (Y j).ofLp (c,i) = b.repr
        (actualOriginalCoverFirstJetTensor S hGeom s 1 B theta (coord x) ![L (e j),L (e i)] +
          (f (coord x))⁻¹ • actualCoverFirstJetScalarSymbol 1
            (fderiv ℝ f (coord x)) (theta (coord x)) ![L (e j),L (e i)]) (idx c) := by
      simpa only [ContinuousMultilinearMap.zero_apply,map_zero,WithLp.ofLp_zero,
        Pi.zero_apply,zero_apply,add_zero,Y,kappa,Gamma,Aref,phi,read,e,b,idx,
        EuclideanSpace.basisFun_apply] using h
    rw [hCoord] at hExplicit
    exact hExplicit.symm
  have hGram : g x = affineCoverGram (CovariantSobolev.metricGram gc z.val) L := by
    dsimp only [g]
    rw [hCoord]
  have hSquare := same_actual_affine_cover_signed_hodge_is_an_involution S hGeom s z L
  change actualSignedHodge (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)
      (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) *
    actualSignedHodge (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)
      (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) = 1 at hSquare
  rw [←hGram,hOrientation] at hSquare
  have hRow : row = ∑ j : Fin 4, signedPrincipal (g x) epsilon j (Y j) := by
    exact (same_signed_lower_matrix_is_the_literal_covariant_row_sum
      kappa g epsilon Gamma Aref phi x (read x) (fun j => fderiv ℝ read x (e j))).symm
  have hFull : full = actualCovariantTarget (g x) epsilon nativeRows := by
    change actualSignedTargetRestore (g x) epsilon row = _
    rw [hRow,same_signed_principal_row_restores_its_actual_covariant_target
      (g x) epsilon hPos hDet hSquare,←hRows]
  have hProjection := same_actual_covariant_affine_target_has_the_original_native_first_rows
    S hGeom s Tn z L
  change nativeFirstRows (preferredOrientationSign S.completion q)
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        q ASDDomains.coefficientBasis (Tn q)) =
    WithLp.toLp 2
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        q ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 0
          (actualTargetAffineScalar L (actualCovariantTarget
            (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)
            (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) nativeRows))),
       CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        q ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2
          (actualTargetAffineTwo L (actualCovariantTarget
            (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)
            (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) nativeRows)))) at hProjection
  rw [←hGram,hOrientation,←hFull] at hProjection
  exact hProjection

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNormalizedCoverNullSets.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedCoverNullSets
universe u

/-- The actual normalized cover measure and flat volume have exactly the
same null sets on the original source window, after the null normal axis is
removed. This uses the positivity of that normalized density itself. -/
theorem same_actual_normalized_full_cover_has_its_flat_almost_everywhere_value
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (Q : Set (Model 4)) (hQ : MeasurableSet Q)
    (hQU : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart → Prop)
    (hP : ∀ᵐ z ∂(Measure.comap
      (Subtype.val : ASDAdjoint.OffAxisSource (G := S.completion) nu
        (S.atlas.charts s).chart → Model 4)
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z)))).restrict (Subtype.val ⁻¹' Q), P z) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q,
      ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        P ⟨z,hz⟩ := by
  classical
  let Off := ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let mu := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
  let cover := mu.comap (Subtype.val : Off → Model 4)
  have hOff : MeasurableSet Off :=
    (actual_original_off_axis_source_open S.completion nu (S.atlas.charts s).chart).measurableSet
  have hRho : Measurable (fun z : Model 4 => ENNReal.ofReal (rho z)) :=
    ENNReal.measurable_ofReal.comp
      (actual_normalized_cover_density_smooth nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)).continuous.measurable
  have hPositive (z : Model 4) : ENNReal.ofReal (rho z) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (actual_normalized_cover_density_pos nu hNu
      (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z))
  have hRaw : ∀ᵐ z ∂cover, z.val ∈ Q → P z :=
    (ae_restrict_iff' (hQ.preimage measurable_subtype_coe)).mp hP
  have hWeightedOff : ∀ᵐ z ∂mu.restrict Off,
      z ∈ Q → ∃ hz : z ∈ Off, P ⟨z,hz⟩ := by
    apply (ae_restrict_iff_subtype hOff).mpr
    filter_upwards [hRaw] with z hz hzQ
    exact ⟨z.property,hz hzQ⟩
  have hWeighted : ∀ᵐ z ∂mu, z ∈ Off → z ∈ Q → ∃ hz : z ∈ Off, P ⟨z,hz⟩ :=
    (ae_restrict_iff' hOff).mp hWeightedOff
  have hFlat : ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ Off → z ∈ Q → ∃ hz : z ∈ Off, P ⟨z,hz⟩ := by
    filter_upwards [(ae_withDensity_iff hRho).mp hWeighted] with z hz
    exact hz (hPositive z)
  have hOutsideAxis : ∀ᵐ z ∂(volume : Measure (Model 4)),
      ASDGeometry.normalProjection z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using original_normal_axis_volume_zero
  apply (ae_restrict_iff' hQ).mpr
  filter_upwards [hFlat,hOutsideAxis] with z hz hzAxis hzQ
  have hzOff : z ∈ Off := by
    change z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
    rw [same_actual_off_axis_source_is_the_original_source_minus_its_normal_axis]
    exact ⟨hQU hzQ,hzAxis⟩
  exact hz hzOff hzQ

/-- Any equality of coordinate representatives in the same actual normalized
cover measure holds in the same restricted flat window. No measurability of
an additional frame, sign or chosen coordinate representative is needed. -/
theorem same_actual_normalized_cover_equality_is_flat_equality
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (Q : Set (Model 4)) (hQ : MeasurableSet Q)
    (hQU : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    {F : Type*} (f g : Model 4 → F)
    (hfg : (fun z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart => f z.val)
      =ᵐ[(Measure.comap Subtype.val
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
          (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) z)))).restrict (Subtype.val ⁻¹' Q)]
        (fun z => g z.val)) :
    f =ᵐ[(volume : Measure (Model 4)).restrict Q] g := by
  filter_upwards [same_actual_normalized_full_cover_has_its_flat_almost_everywhere_value
    S hNu hGeom s Q hQ hQU (fun z => f z.val = g z.val) hfg] with z hz
  exact hz.choose_spec

/-- In particular, equality after the actual faithful point readout is
already equality of the underlying full flat coordinate fields. -/
theorem same_actual_faithful_cover_point_rows_identify_the_flat_coordinates
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (Q : Set (Model 4)) (hQ : MeasurableSet Q)
    (hQU : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    {F G : Type*} (f g : Model 4 → F)
    (read : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart → F → G)
    (hRead : ∀ z, Function.Injective (read z))
    (hfg : (fun z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart =>
        read z (f z.val)) =ᵐ[(Measure.comap Subtype.val
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
          (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) z)))).restrict (Subtype.val ⁻¹' Q)]
      (fun z => read z (g z.val))) :
    f =ᵐ[(volume : Measure (Model 4)).restrict Q] g := by
  apply same_actual_normalized_cover_equality_is_flat_equality S hNu hGeom s Q hQ hQU f g
  exact hfg.mono fun z hz => hRead z hz

/-- The boundary of the retained closed ball is null for its actual
normalized cover measure. Thus an actual orientation identity proved on the
open ball supplies exactly the same almost-everywhere row on the closed
support window, without shrinking or replacing any retained cutoff. -/
theorem same_actual_normalized_closed_ball_cover_is_almost_everywhere_in_its_open_ball
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
    (center : Model 4) (radius : ℝ) :
    let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let mu := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
    ∀ᵐ z ∂(mu.comap (Subtype.val : Z → Model 4)).restrict
      (Subtype.val ⁻¹' Metric.closedBall center radius),
      z.val ∈ Metric.ball center radius := by
  intro Z rho mu
  have hOff : MeasurableSet Z :=
    (actual_original_off_axis_source_open S.completion nu (S.atlas.charts s).chart).measurableSet
  have hSphere : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∉ Metric.sphere center radius := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure (Model 4)) center radius
  have hFlat : ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ Metric.closedBall center radius → z ∈ Metric.ball center radius := by
    filter_upwards [hSphere] with z hz hClosed
    rcases lt_or_eq_of_le (show dist z center ≤ radius from hClosed) with hlt | heq
    · exact hlt
    · exact (hz (show z ∈ Metric.sphere center radius from heq)).elim
  have hWeighted : ∀ᵐ z ∂mu,
      z ∈ Metric.closedBall center radius → z ∈ Metric.ball center radius :=
    (withDensity_absolutelyContinuous (volume : Measure (Model 4))
      (fun z => ENNReal.ofReal (rho z))).ae_le hFlat
  have hSubtype : ∀ᵐ z ∂mu.comap (Subtype.val : Z → Model 4),
      z.val ∈ Metric.closedBall center radius → z.val ∈ Metric.ball center radius :=
    (ae_restrict_iff_subtype hOff).mp (ae_restrict_of_ae hWeighted)
  exact (ae_restrict_iff'
    (Metric.isClosed_closedBall.measurableSet.preimage measurable_subtype_coe)).mpr hSubtype

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedCoverNullSets

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNormalizedCoverNullSets.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualPeriodicSupportedCoreRows.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open private compact_periodize_graph read0_injective periodicDifferential_value graphDerivative read0
  from KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualPeriodicSupportedCoreRows
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
abbrev End12 := BodyValue →L[ℝ] BodyValue

/-- The actual supported periodization formula fixes the whole original
periodic zero slot, including outside the physical window. -/
theorem same_given_supported_periodic_read_has_the_whole_original_smooth_zero
    (O : Set V)
    (periodize : Lp BodyValue 2 ((volume : Measure V).restrict O) →L[ℝ] PeriodicBodyL2)
    (hPeriod : ∀ f, (fun z => periodize f z) =ᵐ[volume]
      fun z => O.indicator (fun q => f q) (physicalBoxRead z))
    (J : Lp BodyValue 2 (volume : Measure V)) (f : V → BodyValue)
    (hJ : (fun x => J x) =ᵐ[volume] f) (hSupport : tsupport f ⊆ O)
    (u : actualRieszFirstBodyGraph)
    (hZero : actualRieszFirstBodyValue u = periodize (restrictBodyL2 O J)) :
    (fun z => actualRieszFirstBodyValue u z) =ᵐ[volume]
      fun z => f (physicalBoxRead z) := by
  have hBase := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  have hMP : Measure.QuasiMeasurePreserving physicalBoxRead
      (volume : Measure PeriodicBodyTorus) (volume : Measure V) :=
    hBase.2.1.quasiMeasurePreserving.mono_right
      (Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict)
  have hIndicator : (fun x => O.indicator (fun q => restrictBodyL2 O J q) x) =ᵐ[volume] f := by
    filter_upwards [ae_imp_of_ae_restrict (restrictBodyL2_value O J),hJ] with x hr hj
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx,hr hx,hj]
    · rw [Set.indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hSupport h))).symm
  rw [hZero]
  exact (hPeriod (restrictBodyL2 O J)).trans (hMP.ae hIndicator)

/-- The same original Riesz graph, once its whole zero slot is fixed, has
the literal physical first-order output. The parent's smooth graph is used
only to prove uniqueness of that already supplied graph vector. The output
uses the same actual principal and lower coefficients on the retained support. -/
theorem same_given_original_periodic_graph_has_its_literal_supported_operator_row
    (Aper : Fin 4 → V → End12) (hAper : ∀ j, Continuous (Aper j))
    (Bper : V → End12) (hBper : Continuous Bper)
    (Aphys : Fin 4 → V → End12) (Bphys : V → End12)
    (f : V → BodyValue) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hBox : tsupport f ⊆ physicalOpenBox)
    (hMatch : ∀ x ∈ tsupport f,
      (∀ j, Aper j x = Aphys j x) ∧ Bper x = Bphys x)
    (u : actualRieszFirstBodyGraph)
    (hZero : (fun z => actualRieszFirstBodyValue u z) =ᵐ[volume]
      fun z => f (physicalBoxRead z)) :
    (∀ j : Fin 4,
      (fun z => (u : ActualFirstBodySpace).ofLp (some j) z) =ᵐ[volume]
        fun z => fderiv ℝ f (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ))) ∧
    ((fun z => actualPeriodicFirstBodyOperator Aper hAper Bper hBper u z) =ᵐ[volume]
      fun z => (∑ j : Fin 4, Aphys j (physicalBoxRead z)
        (fderiv ℝ f (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ)))) +
          Bphys (physicalBoxRead z) (f (physicalBoxRead z))) := by
  obtain ⟨v,hv,hdv⟩ := compact_periodize_graph f hf hc hBox
  have hSame : u = v := read0_injective (Lp.ext (hZero.trans hv.symm))
  subst u
  refine ⟨hdv,?_⟩
  filter_upwards [periodicDifferential_value Aper hAper Bper hBper v,hv,
    ae_all_iff.mpr hdv] with z hp hz hd
  refine hp.trans ?_
  change (∑ j : Fin 4, Aper j (physicalBoxRead z) (graphDerivative j v z)) +
    Bper (physicalBoxRead z) (read0 v z) = _
  change ∀ j : Fin 4, graphDerivative j v z =
    fderiv ℝ f (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ)) at hd
  change read0 v z = f (physicalBoxRead z) at hz
  simp_rw [hd]
  rw [hz]
  by_cases hx : physicalBoxRead z ∈ tsupport f
  · simp only [(hMatch (physicalBoxRead z) hx).1,(hMatch (physicalBoxRead z) hx).2]
  · have hF : f (physicalBoxRead z) = 0 := image_eq_zero_of_notMem_tsupport hx
    have hD : fderiv ℝ f (physicalBoxRead z) = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp only [hF,hD,zero_apply,map_zero,Finset.sum_const_zero,add_zero]

/-- Direct consumption of the same supported forward map's exact core
reads. This yields the reference row on the entire original periodic target,
not merely on the smaller chart restriction. -/
theorem same_given_supported_forward_core_has_the_whole_literal_reference_row
    (O K : Set V) (hOBox : O ⊆ physicalOpenBox) (hKO : K ⊆ O)
    (periodize : Lp BodyValue 2 ((volume : Measure V).restrict O) →L[ℝ] PeriodicBodyL2)
    (hPeriod : ∀ f, (fun z => periodize f z) =ᵐ[volume]
      fun z => O.indicator (fun q => f q) (physicalBoxRead z))
    (Aper : Fin 4 → V → End12) (hAper : ∀ j, Continuous (Aper j))
    (Bper : V → End12) (hBper : Continuous Bper)
    (Aphys : Fin 4 → V → End12) (Bphys : V → End12)
    (hMatch : ∀ x ∈ K, (∀ j, Aper j x = Aphys j x) ∧ Bper x = Bphys x)
    (J : Lp BodyValue 2 (volume : Measure V)) (f : V → BodyValue)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hSupport : tsupport f ⊆ K)
    (hJ : (fun x => J x) =ᵐ[volume] f) (u : actualRieszFirstBodyGraph)
    (hZero : actualRieszFirstBodyValue u = periodize (restrictBodyL2 O J)) :
    (∀ j : Fin 4,
      (fun z => (u : ActualFirstBodySpace).ofLp (some j) z) =ᵐ[volume]
        fun z => fderiv ℝ f (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ))) ∧
    ((fun z => actualPeriodicFirstBodyOperator Aper hAper Bper hBper u z) =ᵐ[volume]
      fun z => (∑ j : Fin 4, Aphys j (physicalBoxRead z)
        (fderiv ℝ f (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ)))) +
          Bphys (physicalBoxRead z) (f (physicalBoxRead z))) := by
  apply same_given_original_periodic_graph_has_its_literal_supported_operator_row
    Aper hAper Bper hBper Aphys Bphys f hf hc ((hSupport.trans hKO).trans hOBox)
    (fun x hx => hMatch x (hSupport hx)) u
  exact same_given_supported_periodic_read_has_the_whole_original_smooth_zero
    O periodize hPeriod J f hJ (hSupport.trans hKO) u hZero

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualPeriodicSupportedCoreRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualPeriodicSupportedCoreRows.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNativeCutoffCoverTensor.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeCutoffCoverTensor
universe u

/-- On a single original core the coefficient tensor used by the actual
forward source read is that very native tensor, with no replacement witness. -/
theorem same_single_original_core_forward_tensor_is_its_native_tensor
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk)
      (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1),
      (actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s
        (Finsupp.single b 1)).val = b.val.val := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s b
  change (actualOriginalCoreCoefficientNativeSmoothTensor S 1 1
    (Finsupp.single b 1)).val = b.val.val
  simp only [actualOriginalCoreCoefficientNativeSmoothTensor,
    Finsupp.linearCombination_single,one_smul]

/-- The same affine source reader is precisely the coordinate read of the
cutoff tensor pulled through the original affine map. -/
theorem same_affine_forward_is_the_literal_cutoff_tensor_read
    (L : Model 4 ≃L[ℝ] Model 4) (a : ℝ) (T : CoverOneTensor) :
    let forward : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
    forward (a • tensorBodyRead T) = tensorBodyRead
      ((a • T).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap)) := by
  intro forward
  change tensorBodyRead ((tensorBodyReturn (a • tensorBodyRead T)).compContinuousLinearMap
    (fun _ : Fin 1 => L.toContinuousLinearMap)) = _
  rw [map_smul,tensorBodyReturn_read]

/-- The selected lift of the supplied native cutoff tensor is the literal
product of the supplied scalar and the selected lift of its original tensor.
The equality holds on the same full uniformizing source, including its axis.
The tensors and the source chart are retained, and no second core is chosen. -/
theorem same_native_cutoff_tensor_has_its_literal_original_cover_lift
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ)
      (T Tchi : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
      (hTchi : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p Tchi)
      (chi : ASDGeometry.Complement S.completion → ℝ) (ci : Model 4 → ℝ),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      ContDiffOn ℝ ∞ ci U →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        ci z.val = chi (ASDAdjoint.coverPoint nu C.chart z)) →
      (∀ q, Tchi q = chi q • T q) →
      EqOn (originalOrbifoldTensorLift S.bundle C p Tchi hTchi)
        (fun z => ci z • originalOrbifoldTensorLift S.bundle C p T hT z) U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p T Tchi hT hTchi chi ci C U hCi hPhysical hProduct
  have hSame : Tchi = fun q => chi q • T q := funext hProduct
  subst Tchi
  exact actual_original_selected_lift_of_scalar_product
    S s p chi T hT hTchi ci hCi hPhysical

/-- The same pointwise equality supplies the germ and therefore the actual
first derivative used in the reference row. -/
theorem same_native_cutoff_cover_lift_preserves_its_actual_germ
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (Model 4)) (hU : IsOpen U)
    (theta eta : Model 4 → F) (h : EqOn theta eta U)
    (z : Model 4) (hz : z ∈ U) :
    theta =ᶠ[𝓝 z] eta ∧ fderiv ℝ theta z = fderiv ℝ eta z := by
  have hNear : theta =ᶠ[𝓝 z] eta := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact h hy
  exact ⟨hNear,hNear.fderiv_eq⟩

/-- The caller's actual affine forward field is the same germ as the
literal affine read of the caller's cutoff core. Thus both zero and first
rows used in the native reference calculation stay on the same retained
source window and the same original affine map. -/
theorem same_affine_source_read_retains_the_cutoff_cover_germ
    (center : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (theta thetaChi : Model 4 → CoverOneTensor) (ci : Model 4 → ℝ)
    (hCutoff : EqOn thetaChi (fun z => ci z • theta z) U)
    (x : Model 4) (hx : center+L x ∈ U) :
    let forward : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
    let read := fun y : Model 4 => tensorBodyRead
      ((thetaChi (center+L y)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap))
    let f := fun y : Model 4 => forward (ci (center+L y) • tensorBodyRead (theta (center+L y)))
    read =ᶠ[𝓝 x] f ∧ fderiv ℝ read x = fderiv ℝ f x := by
  intro forward read f
  apply same_native_cutoff_cover_lift_preserves_its_actual_germ
    ((fun y : Model 4 => center+L y) ⁻¹' U)
    (hU.preimage (continuous_const.add L.continuous)) read f
  · intro y hy
    change tensorBodyRead ((thetaChi (center+L y)).compContinuousLinearMap
      (fun _ : Fin 1 => L.toContinuousLinearMap)) = _
    rw [hCutoff hy]
    exact (same_affine_forward_is_the_literal_cutoff_tensor_read
      L (ci (center+L y)) (theta (center+L y))).symm
  · exact hx

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeCutoffCoverTensor

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNativeCutoffCoverTensor.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisSourceCoreSpecifications.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDMeasuredPRO002ActualNativeCutoffCoverTensor
open OriginalASDMeasuredPRO002ActualPeriodicSupportedCoreRows
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisSourceCoreSpecifications
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4

/-- The already supplied finite-core forward reader has the literal
single-core values needed for the reference row. Its original periodizer
fixes the entire periodic zero slot. No second forward map is constructed. -/
theorem same_given_affine_source_maps_keep_their_literal_original_core_values
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (center : V) (L : V ≃L[ℝ] V) (Q O : Set V),
      (fun x : V => L.symm (x-center)) '' Q ⊆ O →
    ∀ (ci : V → ℝ)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX),
      let C := S.atlas.charts s
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1
      let dense := actualOriginalSourceCoefficientMap S 1 SX hSX X IX
      let sourceCore := fun b : Core => IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)
      let forward : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
        ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
      let coord := fun x : V => center+L x
      let Kc := (fun x : V => L.symm (x-center)) '' Q
    ∀ (J0 : X →L[ℝ] Lp BodyValue 2 (volume : Measure V))
      (B : X →L[ℝ] actualRieszFirstBodyGraph)
      (periodize : Lp BodyValue 2 ((volume : Measure V).restrict O) →L[ℝ] PeriodicBodyL2),
      (∀ f,(fun z => periodize f z) =ᵐ[volume]
        fun z => O.indicator (fun q => f q) (physicalBoxRead z)) →
      (∀ x,actualRieszFirstBodyValue (B x) = periodize (restrictBodyL2 O (J0 x))) →
      (∀ c : Core →₀ ℝ,
        let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
        let theta := originalOrbifoldTensorLift S.bundle C 1 T.val T.property
        let field := fun x : V => forward (ci (coord x) • tensorBodyRead (theta (coord x)))
        ContDiff ℝ ∞ field ∧ HasCompactSupport field ∧ tsupport field ⊆ Kc ∧
          ((fun x => J0 (dense c) x) =ᵐ[volume] field)) →
      ∀ b : Core,
        let theta := originalOrbifoldTensorLift S.bundle C 1 b.val.val (b.property s)
        let field := fun x : V => forward (ci (coord x) • tensorBodyRead (theta (coord x)))
        ContDiff ℝ ∞ field ∧ HasCompactSupport field ∧ tsupport field ⊆ Kc ∧
          ((fun z => actualRieszFirstBodyValue (B (sourceCore b)) z) =ᵐ[volume]
            fun z => field (physicalBoxRead z)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s center L Q O hKO ci SX hSX X _ _ IX C Core dense sourceCore forward coord Kc
    J0 B periodize hPeriod hZero hSource b theta field
  let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s
    (Finsupp.single b 1)
  have hT : T.val = b.val.val :=
    same_single_original_core_forward_tensor_is_its_native_tensor S hGeom hP s b
  have hTheta : originalOrbifoldTensorLift S.bundle C 1 T.val T.property = theta := by
    dsimp only [theta]
    have hLift : ∀ (T1 T2 : ASDAdjoint.CovariantTensor S.bundle 1)
        (h1 : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1 T1)
        (h2 : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1 T2),
        T1 = T2 → originalOrbifoldTensorLift S.bundle C 1 T1 h1 =
          originalOrbifoldTensorLift S.bundle C 1 T2 h2 := by
      intro T1 T2 h1 h2 heq
      subst T2
      rfl
    exact hLift T.val b.val.val T.property (b.property s) hT
  have h := hSource (Finsupp.single b 1)
  change ContDiff ℝ ∞ (fun x : V => forward (ci (coord x) • tensorBodyRead
      (originalOrbifoldTensorLift S.bundle C 1 T.val T.property (coord x)))) ∧
    HasCompactSupport (fun x : V => forward (ci (coord x) • tensorBodyRead
      (originalOrbifoldTensorLift S.bundle C 1 T.val T.property (coord x)))) ∧
    tsupport (fun x : V => forward (ci (coord x) • tensorBodyRead
      (originalOrbifoldTensorLift S.bundle C 1 T.val T.property (coord x)))) ⊆ Kc ∧
    ((fun x => J0 (dense (Finsupp.single b 1)) x) =ᵐ[volume]
      fun x => forward (ci (coord x) • tensorBodyRead
        (originalOrbifoldTensorLift S.bundle C 1 T.val T.property (coord x)))) at h
  rw [hTheta] at h
  have hDense : dense (Finsupp.single b 1) = sourceCore b :=
    actual_original_source_coefficient_single S 1 SX hSX X IX b
  rw [hDense] at h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  exact same_given_supported_periodic_read_has_the_whole_original_smooth_zero
    O periodize hPeriod (J0 (sourceCore b)) field h.2.2.2
    (h.2.2.1.trans hKO) (B (sourceCore b)) (hZero (sourceCore b))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisSourceCoreSpecifications

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisSourceCoreSpecifications.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002GivenAffineReferenceOperatorRows.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002ActualTargetFiberInverse
open OriginalASDMeasuredPRO002ActualNormalizedCoverNullSets
open OriginalASDMeasuredPRO002ActualPeriodicSupportedCoreRows
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenAffineReferenceOperatorRows
universe u
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
abbrev End12 := BodyValue →L[ℝ] BodyValue

/-- Equality with the actual signed restoration determines the original
target's twelve read coefficients at that very native point. -/
theorem same_actual_native_target_rows_recover_the_given_affine_operator_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : V ≃L[ℝ] V),
      let C := S.atlas.charts s
      let q := ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
        (L (EuclideanSpace.single i (1 : ℝ)))
      let epsilon := if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1
      let g := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
      g.PosDef → (actualSignedTargetCrossBlock g epsilon).det ≠ 0 →
    ∀ (theta0 : ScalarTensor) (theta2 : TwoTensor) (row : BodyValue),
      let full := actualSignedTargetRestore g epsilon row
      WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis (actualOriginalCoverTensorReturnAt S hGeom s z 0 theta0),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis (actualOriginalCoverTensorReturnAt S hGeom s z 2 theta2)) =
      WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 0 (actualTargetAffineScalar L full)),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full))) →
      actualScalarTargetEncode theta0 + actualAffineTwoTargetEncode L theta2 = row := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s z L C q gc dir epsilon g hPos hDet theta0 theta2 row full hNative
  have h0 := congrArg (fun x => (WithLp.ofLp x).1) hNative
  have h2 := congrArg (fun x => (WithLp.ofLp x).2) hNative
  have ht0 : theta0 = actualTargetAffineScalar L full :=
    same_actual_cover_point_return_is_faithful S hGeom s z 0
      (same_original_CFC_point_read_is_faithful_on_every_tensor_rank S q 0 h0)
  have ht2 : theta2 = actualTargetAffineTwo L full :=
    same_actual_cover_point_return_is_faithful S hGeom s z 2
      (same_original_CFC_point_read_is_faithful_on_every_tensor_rank S q 2 h2)
  rw [ht0,ht2,same_actual_affine_target_read_encodes_its_literal_restored_rows]
  have hSquare := same_actual_affine_cover_signed_hodge_is_an_involution S hGeom s z L
  have hInverse := (same_signed_target_has_its_exact_smooth_twelve_encode_restore
    (Set.univ : Set V) ∅ (fun _ : V => g) epsilon contDiffOn_const
    (fun _ _ => hPos) (fun _ _ => hDet) isCompact_empty (empty_subset _)).2.2.2
      (0 : V) (Set.mem_univ _) hSquare
  exact (hInverse.1 row).2

/-- The same target's rank-zero and rank-two flat reads recover the given
reference row from the actual normalized native tensor. The passage from
the normalized cover to flat volume uses its proved positive density. -/
theorem same_original_target_and_normalized_tensor_have_the_given_flat_reference_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (L : V ≃L[ℝ] V) (Q : Set V),
      MeasurableSet Q → Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let gram := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let eps := fun z : Z => if 0 < ASDGeometry.orientationForm S.completion (pc z)
        (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
          (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun x => ENNReal.ofReal (rho x)))).restrict
          (Subtype.val ⁻¹' Q)
      (∀ z : Z, z.val ∈ Q → (gram z.val).PosDef ∧
        (actualSignedTargetCrossBlock (gram z.val) (eps z)).det ≠ 0) →
    ∀ (y : ASDLinearization.TargetSpace S.measure 1)
      (Tn : ASDAdjoint.CovariantTensor S.bundle 2)
      (theta0 : V → ScalarTensor) (theta2 : V → TwoTensor) (row : V → BodyValue),
      ((fun z : Z => (WithLp.ofLp y).1 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 z.val))) →
      ((fun z : Z => (WithLp.ofLp y).2 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 z.val))) →
      ((fun z : Z => WithLp.toLp 2
          ((WithLp.ofLp y).1 0 (pc z),(WithLp.ofLp y).2 0 (pc z))) =ᵐ[cover] fun z =>
        nativeFirstRows (preferredOrientationSign S.completion (pc z))
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis (Tn (pc z)))) →
      (∀ z : Z, z.val ∈ Q →
        let full := actualSignedTargetRestore (gram z.val) (eps z) (row z.val)
        nativeFirstRows (preferredOrientationSign S.completion (pc z))
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis (Tn (pc z))) =
        WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 0 (actualTargetAffineScalar L full)),
           CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full)))) →
      (fun x => actualScalarTargetEncode (theta0 x) + actualAffineTwoTargetEncode L (theta2 x))
        =ᵐ[(volume : Measure V).restrict Q] row := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s L Q hQ hQU C Z pc gc gram eps rho cover hGram y Tn theta0 theta2 row
    h0 h2 hNative hProjection
  apply same_actual_normalized_cover_equality_is_flat_equality S hNu hGeom s Q hQ hQU
  filter_upwards [h0,h2,hNative,ae_restrict_mem (hQ.preimage measurable_subtype_coe)]
    with z hz0 hz2 hzN hzQ
  apply same_actual_native_target_rows_recover_the_given_affine_operator_row
    S hGeom s z L (hGram z hzQ).1 (hGram z hzQ).2
  exact (show WithLp.toLp 2
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 z.val)),
       CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 z.val))) =
      nativeFirstRows (preferredOrientationSign S.completion (pc z))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis (Tn (pc z))) from by
    have hPair :
        ((WithLp.ofLp y).1 0 (pc z),(WithLp.ofLp y).2 0 (pc z)) =
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 z.val)),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 z.val))) := by
      apply Prod.ext
      · exact hz0
      · exact hz2
    exact (congrArg (WithLp.toLp 2) hPair).symm.trans hzN).trans
      (hProjection z hzQ)

/-- The same reference target row only needs the actual orientation and
projection identities almost everywhere in the actual cover measure. This
retains the original closed window when its spherical boundary is null. -/
theorem same_original_target_and_normalized_tensor_have_the_given_flat_reference_row_almost_everywhere
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (L : V ≃L[ℝ] V) (Q : Set V),
      MeasurableSet Q → Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let gram := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let eps := fun z : Z => if 0 < ASDGeometry.orientationForm S.completion (pc z)
        (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
          (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun x => ENNReal.ofReal (rho x)))).restrict
          (Subtype.val ⁻¹' Q)
      (∀ᵐ z ∂cover, (gram z.val).PosDef ∧
        (actualSignedTargetCrossBlock (gram z.val) (eps z)).det ≠ 0) →
    ∀ (y : ASDLinearization.TargetSpace S.measure 1)
      (Tn : ASDAdjoint.CovariantTensor S.bundle 2)
      (theta0 : V → ScalarTensor) (theta2 : V → TwoTensor) (row : V → BodyValue),
      ((fun z : Z => (WithLp.ofLp y).1 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 z.val))) →
      ((fun z : Z => (WithLp.ofLp y).2 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 z.val))) →
      ((fun z : Z => WithLp.toLp 2
          ((WithLp.ofLp y).1 0 (pc z),(WithLp.ofLp y).2 0 (pc z))) =ᵐ[cover] fun z =>
        nativeFirstRows (preferredOrientationSign S.completion (pc z))
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis (Tn (pc z)))) →
      (∀ᵐ z ∂cover,
        let full := actualSignedTargetRestore (gram z.val) (eps z) (row z.val)
        nativeFirstRows (preferredOrientationSign S.completion (pc z))
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis (Tn (pc z))) =
        WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 0 (actualTargetAffineScalar L full)),
           CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full)))) →
      (fun x => actualScalarTargetEncode (theta0 x) + actualAffineTwoTargetEncode L (theta2 x))
        =ᵐ[(volume : Measure V).restrict Q] row := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s L Q hQ hQU C Z pc gc gram eps rho cover hGram y Tn theta0 theta2 row
    h0 h2 hNative hProjection
  apply same_actual_normalized_cover_equality_is_flat_equality S hNu hGeom s Q hQ hQU
  filter_upwards [h0,h2,hNative,hGram,hProjection]
    with z hz0 hz2 hzN hG hProj
  apply same_actual_native_target_rows_recover_the_given_affine_operator_row
    S hGeom s z L hG.1 hG.2
  exact (show WithLp.toLp 2
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 z.val)),
       CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 z.val))) =
      nativeFirstRows (preferredOrientationSign S.completion (pc z))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis (Tn (pc z))) from by
    have hPair :
        ((WithLp.ofLp y).1 0 (pc z),(WithLp.ofLp y).2 0 (pc z)) =
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 z.val)),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 z.val))) := by
      apply Prod.ext
      · exact hz0
      · exact hz2
    exact (congrArg (WithLp.toLp 2) hPair).symm.trans hzN).trans hProj

/-- The given target read on the original affine window determines its
whole periodic output, with its original zero extension. -/
theorem same_actual_affine_target_read_has_its_whole_given_cutoff_row
    (x0 : V) (L : V ≃L[ℝ] V)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : V => x0+L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set V) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : V => x0+L x) ''
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (eta : V → ℝ) (hEtaSupport : tsupport eta ⊆ Q)
    (out : PeriodicBodyL2) (row : V → BodyValue)
    (hRead : (fun x => out (physicalToTorus (L.symm (x-x0))))
      =ᵐ[(volume : Measure V).restrict Q] fun x => eta x • row x)
    (hOutside : ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus),
      x0+L (physicalBoxRead z) ∉ Q → out z = 0) :
    (fun z => out z) =ᵐ[volume]
      fun z => eta (x0+L (physicalBoxRead z)) • row (x0+L (physicalBoxRead z)) := by
  obtain ⟨_hEmb,hMP,hLeft,_hRight,_read,_ret,_hRead,_hRet,_hRetNorm,
      _hReadNorm,_hReadRet,_hRetRead⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      BodyValue x0 L hJac hMap Q hQ hBox
  have hPull := (hMP.quasiMeasurePreserving.mono_right Measure.smul_absolutelyContinuous).ae hRead
  have hOn : ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus),
      x0+L (physicalBoxRead z) ∈ Q →
        out z = eta (x0+L (physicalBoxRead z)) • row (x0+L (physicalBoxRead z)) := by
    filter_upwards [ae_imp_of_ae_restrict hPull] with z hz hzQ
    have h := hz hzQ
    have hBack : physicalToTorus (L.symm (x0+L (physicalBoxRead z)-x0)) = z := hLeft z
    change out (physicalToTorus (L.symm (x0+L (physicalBoxRead z)-x0))) =
      eta (x0+L (physicalBoxRead z)) • row (x0+L (physicalBoxRead z)) at h
    rw [hBack] at h
    exact h
  filter_upwards [hOn,hOutside] with z hz hzOut
  by_cases hzQ : x0+L (physicalBoxRead z) ∈ Q
  · exact hz hzQ
  · rw [hzOut hzQ,image_eq_zero_of_notMem_tsupport
      (fun h => hzQ (hEtaSupport h)),zero_smul]

/-- On a retained plateau, the same source graph and the same native
reference target read give one exact original periodic operator output.
This is the body identity Pper Bchi = Teta Pref Mchi on each original core;
the caller supplies the very graph and reference target already chosen. -/
theorem same_supported_core_and_given_reference_target_are_one_periodic_output
    (x0 : V) (L : V ≃L[ℝ] V)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : V => x0+L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set V) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : V => x0+L x) ''
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (eta : V → ℝ) (hEtaSupport : tsupport eta ⊆ Q)
    (Aper : Fin 4 → V → End12) (hAper : ∀ j, Continuous (Aper j))
    (Bper : V → End12) (hBper : Continuous Bper)
    (Aphys : Fin 4 → V → End12) (Bphys : V → End12)
    (f : V → BodyValue) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hfBox : tsupport f ⊆ physicalOpenBox)
    (hPlateau : ∀ x ∈ tsupport f, eta (x0+L x) = 1)
    (hMatch : ∀ x ∈ tsupport f,
      (∀ j, Aper j x = Aphys j x) ∧ Bper x = Bphys x)
    (u : actualRieszFirstBodyGraph)
    (hZero : (fun z => actualRieszFirstBodyValue u z) =ᵐ[volume]
      fun z => f (physicalBoxRead z))
    (out : PeriodicBodyL2)
    (hTargetRead : (fun x => out (physicalToTorus (L.symm (x-x0))))
      =ᵐ[(volume : Measure V).restrict Q]
        fun x => eta x • ((∑ j : Fin 4, Aphys j (L.symm (x-x0))
          (fderiv ℝ f (L.symm (x-x0)) (EuclideanSpace.single j (1 : ℝ)))) +
            Bphys (L.symm (x-x0)) (f (L.symm (x-x0)))))
    (hOutside : ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus),
      x0+L (physicalBoxRead z) ∉ Q → out z = 0) :
    actualPeriodicFirstBodyOperator Aper hAper Bper hBper u = out := by
  let row : V → BodyValue := fun x =>
    (∑ j : Fin 4, Aphys j x (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)))) +
      Bphys x (f x)
  have hOperator := (same_given_original_periodic_graph_has_its_literal_supported_operator_row
    Aper hAper Bper hBper Aphys Bphys f hf hc hfBox hMatch u hZero).2
  have hTarget := same_actual_affine_target_read_has_its_whole_given_cutoff_row
    x0 L hJac hMap Q hQ hBox eta hEtaSupport out
    (fun x => row (L.symm (x-x0))) hTargetRead hOutside
  apply Lp.ext
  filter_upwards [hOperator,hTarget] with z hzP hzT
  rw [hzP,hzT]
  have hBack : L.symm ((x0+L (physicalBoxRead z))-x0) = physicalBoxRead z := by
    rw [add_sub_cancel_left,L.symm_apply_apply]
  rw [hBack]
  by_cases hx : physicalBoxRead z ∈ tsupport f
  · rw [hPlateau _ hx,one_smul]
  · have hF : f (physicalBoxRead z) = 0 := image_eq_zero_of_notMem_tsupport hx
    have hD : fderiv ℝ f (physicalBoxRead z) = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp only [row,hF,hD,zero_apply,map_zero,Finset.sum_const_zero,add_zero,smul_zero]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenAffineReferenceOperatorRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002GivenAffineReferenceOperatorRows.lean -/
