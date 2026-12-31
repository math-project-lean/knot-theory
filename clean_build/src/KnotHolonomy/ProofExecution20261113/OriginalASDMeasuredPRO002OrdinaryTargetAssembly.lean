import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyTargetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeTargetProjection
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryChartL2Return
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LocalTensorFrameReads
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisTensorL2Assembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetFiberInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeBoundsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTargetFiber -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002Higher
open OriginalASDRegularSourcePRO002HigherNativeFrame
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDMeasuredPRO002TargetFrameReturn
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002SignedOrdinaryCoreRows
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 150000

open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTargetFiber
universe u
abbrev V := Model 4

/-- Return the actual signed full row through the given physical ordinary
frame and its given adjoint trivialization. The metric and volume identity
are those of that exact frame in the original native Hodge operator. -/
theorem same_given_ordinary_frame_returns_the_signed_row_to_the_original_native_selfdual_fiber
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (q : ASDGeometry.Complement S.completion)
      (e : V ≃L[ℝ] TangentSpace (𝓡 4) q)
      (fiber : ASDAdjoint.Fiber S.bundle q ≃L[ℝ] ASDAdjoint.AdjointModel),
      let dir := fun i : Fin 4 => e (EuclideanSpace.single i (1 : ℝ))
      let g : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
        S.metricData.metric.tensor q (dir i) (dir j)
      let frameMat : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
        (ASDGeometry.tangentCoordinates S.completion q (dir j)).ofLp i
      ∀ epsilon : ℝ, g.PosDef →
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric q * frameMat.det =
        epsilon * Real.sqrt g.det →
      ∀ y : TargetFull, ActualSignedSelfDual g epsilon y →
      let F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q :=
        fiber.symm.toContinuousLinearMap.compContinuousAlternatingMap
          ((actualTargetTwoAlt y).compContinuousLinearMap e.symm.toContinuousLinearMap)
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        q ASDDomains.coefficientBasis F.toContinuousMultilinearMap ∈ nativeSelfDualValues S q := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro q e fiber dir g frameMat epsilon hPos hVolume y hy F
  have hPair (l : Fin 6) :
      actualTargetColor (fiber
        (F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)])) =
          actualTargetColumn l y := by
    change actualTargetColor (fiber (fiber.symm
      (actualTargetTwoAlt y (fun i => e.symm
        (![e (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          e (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i))))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have heq : (fun i : Fin 2 => e.symm
        (![e (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          e (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i)) =
        ![EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ),
          EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ)] := by
      funext i
      fin_cases i <;> simp
    rw [heq]
    exact (same_full_target_restores_its_literal_scalar_and_two_tensor_values y).2 l
  have hSelf : ASDGeometry.hodgeAt S.completion S.metricData.metric q F = F := by
    let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.toLinearEquiv
    have hBasis (i : Fin 4) : basis i = dir i := by
      change e (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
      rw [EuclideanSpace.basisFun_apply]
    apply same_six_actual_basis_pairs_determine_the_alternating_tensor basis
      (ASDGeometry.hodgeAt S.completion S.metricData.metric q F) F
    intro l
    simp only [hBasis]
    change ASDGeometry.hodgeAt S.completion S.metricData.metric q F
        ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
      F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]
    apply fiber.injective
    apply actualTargetColor.injective
    have hHodge := same_actual_hodge_preserves_the_retained_orientation_in_every_ordinary_frame
      S.completion S.metricData.metric q e F epsilon hPos hVolume l
    change ASDGeometry.hodgeAt S.completion S.metricData.metric q F
        ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
      ∑ j : Fin 6, (epsilon *
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j) •
          F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] at hHodge
    rw [hHodge]
    simp only [map_sum,map_smul]
    have hPairSum :
        (∑ j : Fin 6, (epsilon *
          FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j) •
            actualTargetColor (fiber
              (F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)]))) =
        ∑ j : Fin 6, (epsilon *
          FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j) •
            actualTargetColumn j y := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg ((epsilon *
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g l j) • ·) (hPair j)
    rw [hPairSum,hPair l]
    apply PiLp.ext
    intro i
    have hi := congrFun (hy i) l
    simp only [PiLp.smul_apply,euclidean_sum_apply,actualTargetColumn_value,smul_eq_mul]
    simpa only [actualSignedHodge,Matrix.mulVec,dotProduct,Matrix.smul_apply,
      smul_eq_mul] using hi
  refine ⟨F,?_,rfl⟩
  change ASDGeometry.hodgeAt S.completion S.metricData.metric q F - F = 0
  exact sub_eq_zero.mpr hSelf


/-- The given original target frame returns any actual bounded scalar and
self-dual two-row maps. Its column measurability and its full native range
are obtained from the very same IY and original TargetSet. -/
theorem same_original_target_frame_returns_the_actual_selfdual_L2_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let H := EuclideanSpace ℝ (Fin 12)
    let Y := Lp H 2 S.measure
    let V0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let V2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    let NV := WithLp 2 (V0 × V2)
    let nativeRead := fun (y : ASDLinearization.TargetSpace S.measure 1) (q : P) =>
      WithLp.toLp 2 ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : Y ≃L[ℝ] TY) (targetFrame : P → H →ₗᵢ[ℝ] NV),
      (∀ y : Y,nativeRead (IY y) =ᵐ[S.measure] fun q => targetFrame q (y q)) →
    ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
      (J0 : W →L[ℝ] Lp V0 2 S.measure) (J2 : W →L[ℝ] Lp V2 2 S.measure),
      (∀ w : W,∀ᵐ q ∂S.measure,J2 w q ∈ nativeSelfDualValues S q) →
      ∃ N : W →L[ℝ] Y,
        (∀ w : W,nativeRead (IY (N w)) =ᵐ[S.measure]
          fun q => WithLp.toLp 2 (J0 w q,J2 w q)) ∧
        (∀ w : W,(fun q => N w q) =ᵐ[S.measure]
          fun q => ∑ i : Fin 12,
            inner ℝ (targetFrame q (EuclideanSpace.basisFun (Fin 12) ℝ i))
              (WithLp.toLp 2 (J0 w q,J2 w q)) • EuclideanSpace.basisFun (Fin 12) ℝ i) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro H Y V0 V2 NV nativeRead TY hTY IY targetFrame hIY W _ _ J0 J2 hSelf
  let basis := EuclideanSpace.basisFun (Fin 12) ℝ
  obtain ⟨J,hJ⟩ := same_two_L2_returns_have_the_literal_product_row S.measure J0 J2
  have hColumns := original_target_frame_columns_are_aestronglyMeasurable
    S hGeom TY IY targetFrame hIY
  have hFiber := original_target_frame_range_is_in_same_selfdual_fiber_ae S targetFrame
    (original_target_frame_columns_have_same_selfdual_two_row S hGeom TY hTY IY targetFrame hIY)
  obtain ⟨N,hN,_hNorm,hExact⟩ := same_actual_target_frame_has_its_bounded_coefficient_return
    S.measure basis targetFrame (fun i => hColumns (basis i)) J
  have hRange (w : W) : ∀ᵐ q ∂S.measure,J w q ∈ Set.range (targetFrame q) := by
    filter_upwards [hJ w,hSelf w,hFiber] with q hj hs hf
    rw [hj,same_twelve_frame_range_is_the_native_target_fiber S q (targetFrame q) hf]
    exact hs
  refine ⟨N,?_,?_⟩
  · intro w
    exact (hIY (N w)).trans ((hExact w (hRange w)).trans (hJ w))
  · intro w
    filter_upwards [hN w,hJ w] with q hn hj
    rw [hn,hj]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTargetFiber

end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTensorChartReturn -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002OrdinaryChartL2Return
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open OriginalASDMeasuredPRO002LocalTensorFrameReads
open OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
universe u
abbrev V4 := Model 4
abbrev Ad := ASDAdjoint.AdjointModel
abbrev TensorModel (p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p => V4) Ad
abbrev MetricRows (p : ℕ) := EuclideanSpace ℝ
  (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p)
local instance (p : ℕ) : NormedAddCommGroup (TensorModel p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (TensorModel p) :=
  ContinuousMultilinearMap.normedSpace

/-- The actual full anchored tensor is determined by its finite basis values. -/
instance actualOrdinaryTensorModelFinite (p : ℕ) : FiniteDimensional ℝ (TensorModel p) := by
  classical
  let read : TensorModel p →ₗ[ℝ] ((Fin p → Fin 4) → Ad) :=
    { toFun theta sigma := theta (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (sigma j))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective read
  intro theta eta h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
  intro sigma
  exact congrFun h sigma

/-- The actual anchored tangent and adjoint inverse, at every tensor rank.
No preferred frame is replaced in this pointwise tensor. -/
def actualOrdinaryTensorReturn
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (p : ℕ)
    (anchor : ASDGeometry.Complement S.completion) (theta : TensorModel p) :
    ASDAdjoint.CovariantTensor S.bundle p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact fun q =>
    ((trivializationAt Ad (ASDAdjoint.Fiber S.bundle) anchor).symmL ℝ q).compContinuousMultilinearMap
      (theta.compContinuousLinearMap (fun _ =>
        (trivializationAt V4 (TangentSpace (𝓡 4)) anchor).continuousLinearMapAt ℝ q))

/-- The same original metric frame gives a smooth finite matrix from the
anchored full tensor to the original metric coordinate norm. -/
def actualOrdinaryTensorMetricRead
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (p : ℕ)
    (anchor : ASDGeometry.Complement G) (z : V4) : TensorModel p →L[ℝ] MetricRows p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact LinearMap.toContinuousLinearMap
    { toFun theta := WithLp.toLp 2 (fun i => inner ℝ
        (theta (fun j => ChartSmoothMetricFrame.frameCoeff g anchor z (i.1 j)))
          ((stdOrthonormalBasis ℝ Ad) i.2))
      map_add' theta eta := by
        apply PiLp.ext
        intro i
        simp only [ContinuousMultilinearMap.add_apply,inner_add_left,PiLp.add_apply]
      map_smul' c theta := by
        apply PiLp.ext
        intro i
        simp only [ContinuousMultilinearMap.smul_apply,real_inner_smul_left,
          PiLp.smul_apply,RingHom.id_apply,smul_eq_mul] }

theorem actualOrdinaryTensorMetricRead_smooth
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (p : ℕ)
    (anchor : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContDiffOn ℝ ∞ (actualOrdinaryTensorMetricRead G g p anchor)
      (extChartAt (𝓡 4) anchor).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply contDiffOn_clm_apply.mpr
  intro theta
  apply contDiffOn_euclidean.mpr
  intro i
  change ContDiffOn ℝ ∞ (fun z => inner ℝ
    (theta (fun j => ChartSmoothMetricFrame.frameCoeff g anchor z (i.1 j)))
      ((stdOrthonormalBasis ℝ Ad) i.2)) _
  apply ContDiffOn.inner (𝕜 := ℝ) _ contDiffOn_const
  exact theta.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun j => ChartSmoothMetricFrame.frameCoeff_smooth g anchor (i.1 j))

/-- The actual inverse chart tensor has exactly the expected metric rows
at the same original point. This is a pointwise identity, without any
smoothness assumption on the tensor value. -/
theorem same_actual_ordinary_tensor_return_has_its_literal_metric_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (anchor : ASDGeometry.Complement S.completion)
      (theta : TensorModel p) (z : V4),
      z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ Ad) (actualOrdinaryTensorReturn S p anchor theta) z =
          actualOrdinaryTensorMetricRead S.completion S.metricData.metric p anchor z theta := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p anchor theta z hz
  let e := extChartAt (𝓡 4) anchor
  let q := e.symm z
  let tF := trivializationAt Ad (ASDAdjoint.Fiber S.bundle) anchor
  let tT := trivializationAt V4 (TangentSpace (𝓡 4)) anchor
  have hF : q ∈ tF.baseSet := hz.2
  have hT : q ∈ tT.baseSet := by
    simpa only [q,tT,e,TangentBundle.trivializationAt_baseSet,extChartAt_source]
      using e.map_target hz.1
  apply PiLp.ext
  intro i
  rw [AdjointTensorChartReadout.localReadout_full_value]
  change inner ℝ (tF.continuousLinearMapAt ℝ q
    (tF.symmL ℝ q (theta (fun j => tT.continuousLinearMapAt ℝ q
      (ChartSmoothMetricFrame.nativeFrame S.metricData.metric anchor z (i.1 j))))))
      ((stdOrthonormalBasis ℝ Ad) i.2) = _
  rw [tF.continuousLinearMapAt_symmL (R := ℝ) hF]
  have hFrame (j : Fin p) :
      tT.continuousLinearMapAt ℝ q
        (ChartSmoothMetricFrame.nativeFrame S.metricData.metric anchor z (i.1 j)) =
          ChartSmoothMetricFrame.frameCoeff S.metricData.metric anchor z (i.1 j) := by
    rw [same_metric_frame_is_its_anchored_tangent_return S.metricData.metric anchor z hz.1]
    exact tT.continuousLinearMapAt_symmL (R := ℝ) hT _
  simp only [hFrame]
  rfl

/-- The original CFC native return is one continuous linear map of the
full anchored tensor value at each original point. -/
def actualOrdinaryNativeReturn
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (p : ℕ)
    (anchor q : ASDGeometry.Complement S.completion) : TensorModel p →L[ℝ] MetricRows p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact LinearMap.toContinuousLinearMap
    { toFun theta := CFCMetricReadout.originalTensorReadout Ad S.metricData.metric q
        ASDDomains.coefficientBasis (actualOrdinaryTensorReturn S p anchor theta q)
      map_add' theta eta := by
        have hAdd : actualOrdinaryTensorReturn S p anchor (theta+eta) q =
            actualOrdinaryTensorReturn S p anchor theta q + actualOrdinaryTensorReturn S p anchor eta q := by
          apply ContinuousMultilinearMap.ext
          intro v
          let A := (trivializationAt Ad (ASDAdjoint.Fiber S.bundle) anchor).symmL ℝ q
          let v' := fun j => (trivializationAt V4 (TangentSpace (𝓡 4)) anchor).continuousLinearMapAt ℝ q (v j)
          change A (theta v' + eta v') = A (theta v') + A (eta v')
          exact A.map_add _ _
        rw [hAdd,map_add]
      map_smul' c theta := by
        have hSmul : actualOrdinaryTensorReturn S p anchor (c • theta) q =
            c • actualOrdinaryTensorReturn S p anchor theta q := by
          apply ContinuousMultilinearMap.ext
          intro v
          let A := (trivializationAt Ad (ASDAdjoint.Fiber S.bundle) anchor).symmL ℝ q
          let v' := fun j => (trivializationAt V4 (TangentSpace (𝓡 4)) anchor).continuousLinearMapAt ℝ q (v j)
          change A (c • theta v') = c • A (theta v')
          exact A.map_smul c _
        simp only [hSmul,map_smul,RingHom.id_apply] }

private theorem finite_columns_measure_the_same_operator
    {P E F : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : P → E →L[ℝ] F)
    (hColumns : ∀ v : E, AEStronglyMeasurable (fun q => R q v) mu) :
    AEStronglyMeasurable R mu := by
  classical
  let b := Module.finBasis ℝ E
  let term (i : Fin (Module.finrank ℝ E)) : F →L[ℝ] E →L[ℝ] F :=
    ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have hExpansion (q : P) : R q = ∑ i, term i (R q (b i)) := by
    ext x
    change R q x = (∑ i, term i (R q (b i))) x
    rw [ContinuousLinearMap.sum_apply]
    change R q x = ∑ i, b.repr x i • R q (b i)
    calc
      R q x = R q (∑ i, b.repr x i • b i) := congrArg (R q) (b.sum_repr x).symm
      _ = ∑ i, b.repr x i • R q (b i) := by simp only [map_sum,map_smul]
  have hSum : AEStronglyMeasurable (fun q => ∑ i, term i (R q (b i))) mu :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun i _ =>
      (term i).continuous.comp_aestronglyMeasurable (hColumns (b i)))
  exact hSum.congr (Filter.Eventually.of_forall fun q => (hExpansion q).symm)

/-- Every full tensor L2 row in the same compact ordinary chart returns
through the original selected CFC frame. Both measurability and the norm
bound are proved for these actual columns, at arbitrary tensor rank. -/
theorem actual_frames_return_the_same_ordinary_tensor_L2_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p : ℕ) (anchor : P) (Q : Set V4), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure V4).restrict Q
    ∃ R : Lp (TensorModel p) 2 flat →L[ℝ] Lp (MetricRows p) 2 S.measure,
      ∀ u, (fun q => R u q) =ᵐ[S.measure]
        V.indicator (fun q => CFCMetricReadout.originalTensorReadout Ad
          S.metricData.metric q ASDDomains.coefficientBasis
          (actualOrdinaryTensorReturn S p anchor (u (e q)) q)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro p anchor Q hQ hQU e V flat
  letI : MeasurableSpace Ad := borel Ad
  letI : BorelSpace Ad := ⟨rfl⟩
  let tF := trivializationAt Ad (ASDAdjoint.Fiber S.bundle) anchor
  let tT := trivializationAt V4 (TangentSpace (𝓡 4) (M := P)) anchor
  have hQt : Q ⊆ e.target := fun z hz => (hQU hz).1
  have hVCompact : IsCompact V :=
    (same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor Q hQ hQt).1
  have hVB : V ⊆ tF.baseSet ∩ tT.baseSet := by
    intro q hq
    have hF := (hQU hq.2).2
    change e.symm (e q) ∈ tF.baseSet at hF
    rw [e.left_inv hq.1] at hF
    refine ⟨hF,?_⟩
    simpa only [tT,e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq.1
  let ret := actualOrdinaryNativeReturn S p anchor
  have hColumns (theta : TensorModel p) : Measurable (fun q : V => ret q.val theta) := by
    change Measurable (fun q : V => CFCMetricReadout.originalTensorReadout Ad
      S.metricData.metric q.val ASDDomains.coefficientBasis
      (actualOrdinaryTensorReturn S p anchor theta q.val))
    apply actual_frames_measure_the_same_local_tensor_from_its_fixed_coefficients
      S hFrame anchor V hVB p (actualOrdinaryTensorReturn S p anchor theta)
    intro sigma
    have hConst (q : V) :
        (tF (⟨q.val,actualOrdinaryTensorReturn S p anchor theta q.val
          (fun j => tT.symmL ℝ q.val (EuclideanSpace.basisFun (Fin 4) ℝ (sigma j)))⟩ :
            TotalSpace Ad (ASDAdjoint.Fiber S.bundle))).2 =
          theta (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (sigma j)) := by
      rw [← tF.continuousLinearMapAt_apply_of_mem ℝ (hVB q.property).1]
      change tF.continuousLinearMapAt ℝ q.val (tF.symmL ℝ q.val
        (theta (fun j => tT.continuousLinearMapAt ℝ q.val
          (tT.symmL ℝ q.val (EuclideanSpace.basisFun (Fin 4) ℝ (sigma j)))))) = _
      rw [tF.continuousLinearMapAt_symmL (R := ℝ) (hVB q.property).1]
      simp only [tT.continuousLinearMapAt_symmL (R := ℝ) (hVB q.property).2]
    convert (measurable_const : Measurable (fun _ : V =>
      theta (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (sigma j)))) using 1
    funext q
    exact hConst q
  obtain ⟨C0,hC0⟩ := hQ.exists_bound_of_continuousOn
    ((actualOrdinaryTensorMetricRead_smooth S.completion S.metricData.metric p anchor).continuousOn.mono hQt)
  let C := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hNorm (q : P) (hq : q ∈ V) : ‖ret q‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro theta
    have hEqual := AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint
      S.metricData.metric anchor (stdOrthonormalBasis ℝ Ad) ASDDomains.coefficientBasis
      (actualOrdinaryTensorReturn S p anchor theta) (e q) (hQU hq.2)
    rw [same_actual_ordinary_tensor_return_has_its_literal_metric_rows S p anchor theta
      (e q) (hQU hq.2),e.left_inv hq.1] at hEqual
    change ‖CFCMetricReadout.originalTensorReadout Ad S.metricData.metric q
      ASDDomains.coefficientBasis (actualOrdinaryTensorReturn S p anchor theta q)‖ ≤ _
    rw [← hEqual]
    exact ((actualOrdinaryTensorMetricRead S.completion S.metricData.metric p anchor (e q)).le_opNorm theta).trans
      (mul_le_mul_of_nonneg_right ((hC0 (e q) hq.2).trans (le_max_left _ _)) (norm_nonneg theta))
  let field : P → TensorModel p →L[ℝ] MetricRows p := V.indicator ret
  have hFieldColumns (theta : TensorModel p) :
      AEStronglyMeasurable (fun q => field q theta) S.measure := by
    have hMeas : Measurable (V.indicator (fun q => ret q theta)) := by
      apply measurable_of_restrict_of_restrict_compl hVCompact.measurableSet
      · change Measurable (fun q : V => V.indicator (fun q => ret q theta) q.val)
        have heq : (fun q : V => V.indicator (fun q => ret q theta) q.val) =
            (fun q : V => ret q.val theta) := by
          funext q
          exact Set.indicator_of_mem q.property _
        rw [heq]
        exact hColumns theta
      · change Measurable (fun q : (Vᶜ : Set P) => V.indicator (fun q => ret q theta) q.val)
        have heq : (fun q : (Vᶜ : Set P) => V.indicator (fun q => ret q theta) q.val) =
            (fun _ : (Vᶜ : Set P) => (0 : MetricRows p)) := by
          funext q
          exact Set.indicator_of_notMem q.property _
        rw [heq]
        exact measurable_const
    have hSame : (fun q => field q theta) = V.indicator (fun q => ret q theta) := by
      funext q
      by_cases hq : q ∈ V
      · simp only [field,Set.indicator_of_mem hq]
      · simp only [field,Set.indicator_of_notMem hq,zero_apply]
    rw [hSame]
    exact hMeas.aestronglyMeasurable
  have hField : AEStronglyMeasurable field S.measure :=
    finite_columns_measure_the_same_operator S.measure field hFieldColumns
  have hFieldBound : ∀ᵐ q ∂S.measure, ‖field q‖ ≤ C := Filter.Eventually.of_forall fun q => by
    by_cases hq : q ∈ V
    · simpa only [field,Set.indicator_of_mem hq] using hNorm q hq
    · simpa only [field,Set.indicator_of_notMem hq,norm_zero] using hC
  have hFieldLp := memLp_top_of_bound hField C hFieldBound
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let app : (TensorModel p →L[ℝ] MetricRows p) →L[ℝ] TensorModel p →L[ℝ] MetricRows p :=
    (ContinuousLinearMap.apply ℝ (MetricRows p)).flip
  let mul : Lp (TensorModel p) 2 S.measure →L[ℝ] Lp (MetricRows p) 2 S.measure :=
    app.holderL S.measure ∞ 2 2 (hFieldLp.toLp field)
  obtain ⟨chart,hChart⟩ := same_compact_original_ordinary_chart_has_its_literal_bounded_L2_return
    S hGeom anchor Q hQ hQt (TensorModel p)
  let R := mul.comp chart
  refine ⟨R,?_⟩
  intro u
  filter_upwards [app.coeFn_holder (r := 2) (hFieldLp.toLp field) (chart u),
    hFieldLp.coeFn_toLp,hChart u] with q hm hf hc
  change app.holderL S.measure ∞ 2 2 (hFieldLp.toLp field) (chart u) q = _
  rw [ContinuousLinearMap.holderL_apply_apply]
  change app.holder 2 (hFieldLp.toLp field) (chart u) q =
    app (hFieldLp.toLp field q) (chart u q) at hm
  rw [hm,hf,hc]
  change (app (field q)) (V.indicator (fun q => u (e q)) q) =
    V.indicator (fun q => CFCMetricReadout.originalTensorReadout Ad
      S.metricData.metric q ASDDomains.coefficientBasis
      (actualOrdinaryTensorReturn S p anchor (u (e q)) q)) q
  by_cases hq : q ∈ V
  · simp only [field,Set.indicator_of_mem hq]
    rfl
  · simp only [field,Set.indicator_of_notMem hq,zero_apply]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTensorL2Return -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open OriginalASDMeasuredPRO002AffineBodyZeroReads
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTensorL2Return
universe u
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance (p : ℕ) : NormedAddCommGroup (TensorModel p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (TensorModel p) :=
  ContinuousMultilinearMap.normedSpace

/-- The original affine Haar pullback and the same original ordinary tensor
frame return every periodic L2 row through its given compact smooth matrix.
The exact physical coefficients, support and native measure are preserved. -/
theorem actual_frames_return_the_same_affine_ordinary_tensor_L2_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (p : ℕ) (anchor : P) (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4),
      0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
      Measure.map (fun x : Model 4 => x0 + L x) (volume : Measure (Model 4)) =
        ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
    ∀ (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      Q ⊆ (fun x : Model 4 => x0 + L x) ''
        {x : Model 4 | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    ∀ (matrix : Model 4 → BodyValue →L[ℝ] TensorModel p),
      ContDiff ℝ ∞ matrix → HasCompactSupport matrix → tsupport matrix ⊆ Q →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    ∃ R : PeriodicBodyL2 →L[ℝ] Lp (MetricRows p) 2 S.measure,
      ∀ u, (fun q => R u q) =ᵐ[S.measure]
        V.indicator (fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
          (actualOrdinaryTensorReturn S p anchor
            (matrix (e q) (u (physicalToTorus (L.symm (e q-x0))))) q)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro p anchor x0 L hJac hMap Q hQ hQU hBox matrix hMatrix hMatrixCompact hMatrixSupport e V
  let flat := (volume : Measure (Model 4)).restrict Q
  obtain ⟨J,_hSmooth,_hSupport,_hDense,hLiteral⟩ :=
    same_actual_affine_matrix_has_bounded_dense_zero_reads x0 L hJac hMap Q hQ hBox
      matrix hMatrix hMatrixCompact hMatrixSupport
  obtain ⟨native,hNative⟩ := actual_frames_return_the_same_ordinary_tensor_L2_rows
    S hFrame hGeom p anchor Q hQ hQU
  obtain ⟨hV,eLocal,hLocalEq,hNonsing⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor Q hQ (fun z hz => (hQU hz).1)
  let R := native.comp J
  refine ⟨R,?_⟩
  intro u
  have hChart : ∀ᵐ q ∂S.measure.restrict V,
      J u (e q) = matrix (e q) (u (physicalToTorus (L.symm (e q-x0)))) := by
    filter_upwards [hNonsing.ae_eq_comp (hLiteral u),hLocalEq] with q hq he
    change J u (eLocal q) = matrix (eLocal q)
      (u (physicalToTorus (L.symm (eLocal q-x0)))) at hq
    change eLocal q = e q at he
    rw [he] at hq
    exact hq
  filter_upwards [hNative (J u),(ae_restrict_iff' hV.measurableSet).mp hChart] with q hn hc
  change native (J u) q = _
  rw [hn]
  change V.indicator (fun q => CFCMetricReadout.originalTensorReadout Ad
    S.metricData.metric q ASDDomains.coefficientBasis
    (actualOrdinaryTensorReturn S p anchor (J u (e q)) q)) q = _
  by_cases hq : q ∈ V
  · simp only [Set.indicator_of_mem hq]
    rw [hc hq]
  · simp only [Set.indicator_of_notMem hq]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTensorL2Return
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryAnchoredTargetFiber -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002SignedOrdinaryCoreRows
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualOrdinaryTargetFiber
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open scoped Topology ContDiff Manifold Matrix BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryAnchoredTargetFiber
universe u
open private wedge_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private native_hodge_twice from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates

/-- The signed matrix in any retained actual ordinary frame is an
involution because it is the original native Hodge operator in that frame. -/
theorem same_actual_ordinary_signed_hodge_is_an_involution
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q),
    let dir := fun i : Fin 4 => e (EuclideanSpace.single i (1 : ℝ))
    let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (dir i) (dir j)
    let frameMat : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (dir j)).ofLp i
    ∀ epsilon : ℝ, gram.PosDef →
      ASDGeometry.volumeCoefficient G g q * frameMat.det = epsilon * Real.sqrt gram.det →
      actualSignedHodge gram epsilon * actualSignedHodge gram epsilon = 1 := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e dir gram frameMat epsilon hPos hVolume
  let T2 := TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
  let pair := fun l : Fin 6 => ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]
  let read := fun (T : T2) (l : Fin 6) => T (pair l)
  let cov : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).comp e.symm.toContinuousLinearMap
  have hc (i j : Fin 4) : cov i (dir j) = if i = j then 1 else 0 := by
    change (e.symm (e (EuclideanSpace.single j (1 : ℝ)))).ofLp i = _
    rw [e.symm_apply_apply]
    simp [PiLp.single_apply]
  let wedge (k : Fin 6) : T2 :=
    KnotHolonomy.Dots.Development.ImmersedCobordism.realCovectorWedge
      (cov (ASDGeometry.pairFirst k)) (cov (ASDGeometry.pairSecond k))
  have hw (j k : Fin 6) : read (wedge k) j = if j = k then 1 else 0 := by
    change KnotHolonomy.Dots.Development.ImmersedCobordism.realCovectorWedge
      (cov (ASDGeometry.pairFirst k)) (cov (ASDGeometry.pairSecond k))
      ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] = _
    rw [wedge_value]
    simp only [hc]
    fin_cases j <;> fin_cases k <;> norm_num [ASDGeometry.pairFirst,ASDGeometry.pairSecond]
  have hSurj : Surjective read := by
    intro a
    refine ⟨∑ k : Fin 6, a k • wedge k,?_⟩
    funext j
    change (∑ k : Fin 6, a k • wedge k) (pair j) = a j
    calc
      _ = ∑ k : Fin 6, (a k • wedge k) (pair j) :=
        ContinuousAlternatingMap.sum_apply (fun k : Fin 6 => a k • wedge k) (pair j)
      _ = ∑ k : Fin 6, a k * read (wedge k) j := rfl
      _ = _ := by simp [hw,mul_ite]
  have hRead (T : T2) : read (ASDGeometry.hodgeAt G g q T) =
      actualSignedHodge gram epsilon *ᵥ read T := by
    funext l
    have h := same_actual_hodge_preserves_the_retained_orientation_in_every_ordinary_frame
      G g q e T epsilon hPos hVolume l
    change ASDGeometry.hodgeAt G g q T (pair l) =
      ∑ j : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l j) • T (pair j) at h
    rw [show read (ASDGeometry.hodgeAt G g q T) l = ASDGeometry.hodgeAt G g q T (pair l) from rfl,h]
    simp only [actualSignedHodge,Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,read]
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨T,hT⟩ := hSurj (Pi.single j 1)
  rw [← hT,Matrix.one_mulVec,← Matrix.mulVec_mulVec,← hRead,← hRead,native_hodge_twice]


/-- The same actual anchored affine ordinary axes retain their original
signed Hodge involution. -/
theorem same_actual_anchored_ordinary_signed_hodge_is_an_involution
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor q : P) (L : Model 4 ≃L[ℝ] Model 4),
    let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) anchor
    q ∈ tT.baseSet →
    let dir := fun i : Fin 4 => tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ)))
    let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => S.metricData.metric.tensor q (dir i) (dir j)
    let frameMat : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion q (dir j)).ofLp i
    ∀ epsilon : ℝ, gram.PosDef →
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric q * frameMat.det =
        epsilon * Real.sqrt gram.det →
      actualSignedHodge gram epsilon * actualSignedHodge gram epsilon = 1 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P anchor q L tT hT dir gram frameMat epsilon hPos hVolume
  let e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q :=
    L.trans (tT.continuousLinearEquivAt ℝ q hT).symm
  have he (v : Model 4) : e v = tT.symmL ℝ q (L v) := by
    change (tT.continuousLinearEquivAt ℝ q hT).symm (L v) = _
    rw [tT.symm_continuousLinearEquivAt_eq (R := ℝ) hT]
  have h : gram.PosDef →
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric q * frameMat.det =
        epsilon * Real.sqrt gram.det →
      actualSignedHodge gram epsilon * actualSignedHodge gram epsilon = 1 := by
    simpa only [he] using same_actual_ordinary_signed_hodge_is_an_involution
      S.completion S.metricData.metric q e epsilon
  exact h hPos hVolume

/-- Signed physical two rows returned by the same anchored tensor chart
belong to the original native self-dual fiber. The same affine tangent
map and actual oriented volume occur in this exact membership statement. -/
theorem same_actual_anchored_ordinary_target_return_is_in_the_original_native_fiber
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor q : P) (L : Model 4 ≃L[ℝ] Model 4),
    let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) anchor
    let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
    q ∈ tT.baseSet → q ∈ tF.baseSet →
    let dir := fun i : Fin 4 => tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ)))
    let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      S.metricData.metric.tensor q (dir i) (dir j)
    let frameMat : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion q (dir j)).ofLp i
    ∀ epsilon : ℝ, gram.PosDef →
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric q * frameMat.det =
        epsilon * Real.sqrt gram.det →
    ∀ y : TargetFull, ActualSignedSelfDual gram epsilon y →
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis
        (actualOrdinaryTensorReturn S 2 anchor (actualTargetAffineTwo L y) q) ∈ nativeSelfDualValues S q := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor q L tT tF hT hF dir gram frameMat epsilon hPos hVolume y hy
  let e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q :=
    L.trans (tT.continuousLinearEquivAt ℝ q hT).symm
  let fiber : ASDAdjoint.Fiber S.bundle q ≃L[ℝ] ASDAdjoint.AdjointModel :=
    tF.continuousLinearEquivAt ℝ q hF
  have he (v : Model 4) : e v = tT.symmL ℝ q (L v) := by
    change (tT.continuousLinearEquivAt ℝ q hT).symm (L v) = _
    rw [tT.symm_continuousLinearEquivAt_eq (R := ℝ) hT]
  have hpos : Matrix.PosDef (fun i j : Fin 4 => S.metricData.metric.tensor q
      (e (EuclideanSpace.single i (1 : ℝ))) (e (EuclideanSpace.single j (1 : ℝ)))) := by
    simpa only [he] using hPos
  have hvol : ASDGeometry.volumeCoefficient S.completion S.metricData.metric q *
      Matrix.det (fun i j : Fin 4 => (ASDGeometry.tangentCoordinates S.completion q
        (e (EuclideanSpace.single j (1 : ℝ)))).ofLp i) =
        epsilon * Real.sqrt (Matrix.det (fun i j : Fin 4 => S.metricData.metric.tensor q
          (e (EuclideanSpace.single i (1 : ℝ))) (e (EuclideanSpace.single j (1 : ℝ))))) := by
    simpa only [he] using hVolume
  have hself : ActualSignedSelfDual
      (fun i j : Fin 4 => S.metricData.metric.tensor q
        (e (EuclideanSpace.single i (1 : ℝ))) (e (EuclideanSpace.single j (1 : ℝ)))) epsilon y := by
    simpa only [he] using hy
  have h := same_given_ordinary_frame_returns_the_signed_row_to_the_original_native_selfdual_fiber
    S q e fiber epsilon hpos hvol y hself
  have hBack (v : TangentSpace (𝓡 4) q) :
      e.symm v = L.symm (tT.continuousLinearMapAt ℝ q v) := by
    change L.symm (tT.continuousLinearEquivAt ℝ q hT v) = _
    rw [tT.coe_continuousLinearEquivAt_eq (R := ℝ) hT]
  have hFiber (v : ASDAdjoint.AdjointModel) : fiber.symm v = tF.symmL ℝ q v := by
    change (tF.continuousLinearEquivAt ℝ q hF).symm v = _
    rw [tF.symm_continuousLinearEquivAt_eq (R := ℝ) hF]
  have hTensor :
      (fiber.symm.toContinuousLinearMap.compContinuousAlternatingMap
        ((actualTargetTwoAlt y).compContinuousLinearMap e.symm.toContinuousLinearMap)).toContinuousMultilinearMap =
      actualOrdinaryTensorReturn S 2 anchor (actualTargetAffineTwo L y) q := by
    apply ContinuousMultilinearMap.ext
    intro v
    change fiber.symm (actualTargetTwoAlt y (fun i => e.symm (v i))) =
      tF.symmL ℝ q (actualTargetTwoAlt y
        (fun i => L.symm (tT.continuousLinearMapAt ℝ q (v i))))
    simp only [hBack,hFiber]
  dsimp only at h
  rw [hTensor] at h
  exact h

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryAnchoredTargetFiber
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySignedTargetReturn -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualOrdinaryTargetFiber
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002ActualOrdinaryTensorL2Return
open OriginalASDMeasuredPRO002ActualOrdinaryAnchoredTargetFiber
open scoped Topology ContDiff Manifold Matrix BigOperators ENNReal Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySignedTargetReturn
universe u
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance (p : ℕ) : NormedAddCommGroup (TensorModel p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (TensorModel p) :=
  ContinuousMultilinearMap.normedSpace

/-- The actual signed scalar and two-form restoration returns through the
same original ordinary chart and the same published IY. Its native target
membership is derived from the unchanged Hodge operator and actual frames. -/
theorem actual_measured_signed_ordinary_targets_return_through_the_same_original_IY
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let H := EuclideanSpace ℝ (Fin 12)
    let Y := Lp H 2 S.measure
    let NV := WithLp 2 (MetricRows 0 × MetricRows 2)
    let nativeRead := fun (y : ASDLinearization.TargetSpace S.measure 1) (q : P) =>
      WithLp.toLp 2 ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : Y ≃L[ℝ] TY) (targetFrame : P → H →ₗᵢ[ℝ] NV),
      (∀ y,nativeRead (IY y) =ᵐ[S.measure] fun q => targetFrame q (y q)) →
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let x0 := e anchor
    let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) anchor
    let dir := fun (z : Model 4) (i : Fin 4) =>
      tT.symmL ℝ (e.symm z) (L (EuclideanSpace.single i (1 : ℝ)))
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      S.metricData.metric.tensor (e.symm z) (dir z i) (dir z j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (e.symm z) (dir z j)).ofLp i
    ∀ (W Q : Set (Model 4)), IsOpen W → IsCompact Q → Q ⊆ W →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      Q ⊆ (fun x : Model 4 => x0 + L x) ''
        {x : Model 4 | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    ∀ (epsilon : ℝ), ContDiffOn ℝ ∞ gram W → (∀ z ∈ W,(gram z).PosDef) →
      (∀ z ∈ W,(actualSignedTargetCrossBlock (gram z) epsilon).det ≠ 0) →
      (∀ z ∈ Q,ASDGeometry.volumeCoefficient S.completion S.metricData.metric (e.symm z) *
        (frameMat z).det = epsilon * Real.sqrt (gram z).det) →
    ∀ (eta : Model 4 → ℝ), ContDiff ℝ ∞ eta → tsupport eta ⊆ Q →
    let V := e.source ∩ e ⁻¹' Q
    let full := fun (u : PeriodicBodyL2) (q : P) =>
      eta (e q) • actualSignedTargetRestore (gram (e q)) epsilon
        (u (physicalToTorus (L.symm (e q-x0))))
    ∃ N : PeriodicBodyL2 →L[ℝ] Y,
      ∀ u,nativeRead (IY (N u)) =ᵐ[S.measure]
        V.indicator (fun q => WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis
            (actualOrdinaryTensorReturn S 0 anchor (actualTargetAffineScalar L (full u q)) q),
           CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis
            (actualOrdinaryTensorReturn S 2 anchor (actualTargetAffineTwo L (full u q)) q))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro H Y NV nativeRead TY hTY IY targetFrame hIY anchor L e x0 tT dir gram frameMat
    W Q hW hQ hQW hQU hBox epsilon hG hPos hDet hVolume eta hEta hEtaQ V full
  let matrix0 : Model 4 → BodyValue →L[ℝ] TensorModel 0 := fun z =>
    eta z • ((actualTargetAffineScalar L).comp (actualSignedTargetRestore (gram z) epsilon))
  let matrix2 : Model 4 → BodyValue →L[ℝ] TensorModel 2 := fun z =>
    eta z • ((actualTargetAffineTwo L).comp (actualSignedTargetRestore (gram z) epsilon))
  obtain ⟨hM0,hM0Compact,hM0Support,_hM0⟩ :=
    same_signed_target_cutoff_has_its_smooth_compact_matrix
      W Q gram epsilon hW hG hPos hDet hQ hQW eta hEta hEtaQ (actualTargetAffineScalar L)
  obtain ⟨hM2,hM2Compact,hM2Support,_hM2⟩ :=
    same_signed_target_cutoff_has_its_smooth_compact_matrix
      W Q gram epsilon hW hG hPos hDet hQ hQW eta hEta hEtaQ (actualTargetAffineTwo L)
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap := same_affine_coordinate_pushes_volume_by_its_original_determinant x0 L
  obtain ⟨R0,hR0⟩ := actual_frames_return_the_same_affine_ordinary_tensor_L2_rows
    S hFrame hGeom 0 anchor x0 L hJac hMap Q hQ hQU hBox matrix0 hM0 hM0Compact hM0Support
  obtain ⟨R2,hR2⟩ := actual_frames_return_the_same_affine_ordinary_tensor_L2_rows
    S hFrame hGeom 2 anchor x0 L hJac hMap Q hQ hQU hBox matrix2 hM2 hM2Compact hM2Support
  have hPoint (u : PeriodicBodyL2) (q : P) (hq : q ∈ V) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis
        (actualOrdinaryTensorReturn S 2 anchor
          (matrix2 (e q) (u (physicalToTorus (L.symm (e q-x0))))) q) ∈ nativeSelfDualValues S q := by
    let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
    have hT : q ∈ tT.baseSet := by
      simpa only [tT,e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq.1
    have hF : q ∈ tF.baseSet := by
      have h := (hQU hq.2).2
      change e.symm (e q) ∈ tF.baseSet at h
      simpa only [e.left_inv hq.1] using h
    have hGram : gram (e q) = fun i j : Fin 4 => S.metricData.metric.tensor q
        (tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ))))
        (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ)))) := by
      exact congrArg (fun p : P => fun i j : Fin 4 => S.metricData.metric.tensor p
        (tT.symmL ℝ p (L (EuclideanSpace.single i (1 : ℝ))))
        (tT.symmL ℝ p (L (EuclideanSpace.single j (1 : ℝ))))) (e.left_inv hq.1)
    have hNativeVolume : ASDGeometry.volumeCoefficient S.completion S.metricData.metric q *
        Matrix.det (fun i j : Fin 4 => (ASDGeometry.tangentCoordinates S.completion q
          (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ))))).ofLp i) =
        epsilon * Real.sqrt (gram (e q)).det := by
      have hFrame : frameMat (e q) = (fun i j : Fin 4 =>
          (ASDGeometry.tangentCoordinates S.completion q
            (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ))))).ofLp i) :=
        congrArg (fun p : P => fun i j : Fin 4 =>
          (ASDGeometry.tangentCoordinates S.completion p
            (tT.symmL ℝ p (L (EuclideanSpace.single j (1 : ℝ))))).ofLp i) (e.left_inv hq.1)
      simpa only [hFrame,e.left_inv hq.1] using hVolume (e q) hq.2
    have hSquare : actualSignedHodge (gram (e q)) epsilon * actualSignedHodge (gram (e q)) epsilon = 1 := by
      rw [hGram] at ⊢
      apply same_actual_anchored_ordinary_signed_hodge_is_an_involution S anchor q L hT epsilon
      · change Matrix.PosDef (fun i j : Fin 4 => S.metricData.metric.tensor q
          (tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ))))
          (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ)))))
        rw [← hGram]
        exact hPos (e q) (hQW hq.2)
      · change ASDGeometry.volumeCoefficient S.completion S.metricData.metric q *
          Matrix.det (fun i j : Fin 4 => (ASDGeometry.tangentCoordinates S.completion q
            (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ))))).ofLp i) = _
        rw [← hGram]
        exact hNativeVolume
    obtain ⟨_hEncode,_hSmooth,_hBound,hInverse⟩ :=
      same_signed_target_has_its_exact_smooth_twelve_encode_restore W Q gram epsilon hG hPos hDet hQ hQW
    let y := actualSignedTargetRestore (gram (e q)) epsilon
      (u (physicalToTorus (L.symm (e q-x0))))
    have hSelf : ActualSignedSelfDual (gram (e q)) epsilon y :=
      ((hInverse (e q) (hQW hq.2) hSquare).1 _).1
    have hNative := same_actual_anchored_ordinary_target_return_is_in_the_original_native_fiber
      S anchor q L hT hF epsilon
      (by change Matrix.PosDef (fun i j : Fin 4 => S.metricData.metric.tensor q
            (tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ))))
            (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ)))))
          rw [← hGram]
          exact hPos (e q) (hQW hq.2))
      (by change ASDGeometry.volumeCoefficient S.completion S.metricData.metric q *
            Matrix.det (fun i j : Fin 4 => (ASDGeometry.tangentCoordinates S.completion q
              (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ))))).ofLp i) = _
          rw [← hGram]
          exact hNativeVolume) y
      (by change ActualSignedSelfDual (fun i j : Fin 4 => S.metricData.metric.tensor q
            (tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ))))
            (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ))))) epsilon y
          rw [← hGram]
          exact hSelf)
    have hScaled := (nativeSelfDualValues S q).smul_mem (eta (e q)) hNative
    change actualOrdinaryNativeReturn S 2 anchor q
      (eta (e q) • actualTargetAffineTwo L y) ∈ nativeSelfDualValues S q
    rw [map_smul]
    exact hScaled
  have hSelf (u : PeriodicBodyL2) : ∀ᵐ q ∂S.measure,R2 u q ∈ nativeSelfDualValues S q := by
    filter_upwards [hR2 u] with q hq
    rw [hq]
    change V.indicator (fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis
      (actualOrdinaryTensorReturn S 2 anchor
        (matrix2 (e q) (u (physicalToTorus (L.symm (e q-x0))))) q)) q ∈ nativeSelfDualValues S q
    by_cases hV : q ∈ V
    · simp only [Set.indicator_of_mem hV]
      exact hPoint u q hV
    · simp only [Set.indicator_of_notMem hV]
      exact (nativeSelfDualValues S q).zero_mem
  obtain ⟨N,hN,_hCoefficients⟩ :=
    same_original_target_frame_returns_the_actual_selfdual_L2_rows
      S hGeom TY hTY IY targetFrame hIY PeriodicBodyL2 R0 R2 hSelf
  refine ⟨N,?_⟩
  intro u
  filter_upwards [hN u,hR0 u,hR2 u] with q hn hr0 hr2
  change nativeRead (IY (N u)) q = WithLp.toLp 2 (R0 u q,R2 u q) at hn
  rw [hn,hr0,hr2]
  change WithLp.toLp 2
    (V.indicator (fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis
      (actualOrdinaryTensorReturn S 0 anchor
        (matrix0 (e q) (u (physicalToTorus (L.symm (e q-x0))))) q)) q,
     V.indicator (fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis
      (actualOrdinaryTensorReturn S 2 anchor
        (matrix2 (e q) (u (physicalToTorus (L.symm (e q-x0))))) q)) q) = _
  by_cases hq : q ∈ V
  · simp only [Set.indicator_of_mem hq]
    congr 2 <;> simp only [full,map_smul] <;> rfl
  · simp only [Set.indicator_of_notMem hq]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySignedTargetReturn
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTargetInverse -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002SignedOrdinaryCoreRows
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002ActualTargetFiberInverse
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002ActualOrdinaryAnchoredTargetFiber
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTargetInverse
universe u

/-- The ordinary target encode and actual signed restoration are inverse
on the very same original native self-dual fiber, retaining all sixteen
ordered two-tensor coordinates before taking the six alternating pairs. -/
theorem same_native_selfdual_rows_are_recovered_by_their_actual_ordinary_target_read
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor q : P) (L : Model 4 ≃L[ℝ] Model 4),
    let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) anchor
    let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
    q ∈ tT.baseSet → q ∈ tF.baseSet →
    let dir := fun i : Fin 4 => tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ)))
    let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => S.metricData.metric.tensor q (dir i) (dir j)
    let frameMat : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion q (dir j)).ofLp i
    ∀ epsilon : ℝ, gram.PosDef →
      (actualSignedTargetCrossBlock gram epsilon).det ≠ 0 →
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric q * frameMat.det =
        epsilon * Real.sqrt gram.det →
    ∀ (theta0 : ScalarTensor) (theta2 : TwoTensor),
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (actualOrdinaryTensorReturn S 2 anchor theta2 q) ∈ nativeSelfDualValues S q →
    let v := actualScalarTargetEncode theta0 + actualAffineTwoTargetEncode L theta2
    let restored := actualSignedTargetRestore gram epsilon v
    actualTargetAffineScalar L restored = theta0 ∧ actualTargetAffineTwo L restored = theta2 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor q L tT tF hT hF dir gram frameMat epsilon hPos hDet hVolume theta0 theta2 hNative v restored
  obtain ⟨F,hFStar,hRead⟩ := hNative
  have hFValue : ASDGeometry.hodgeAt S.completion S.metricData.metric q F = F := by
    change ASDGeometry.hodgeAt S.completion S.metricData.metric q F - F = 0 at hFStar
    exact sub_eq_zero.mp hFStar
  have hReturn : actualOrdinaryTensorReturn S 2 anchor theta2 q = F.toContinuousMultilinearMap := by
    apply same_original_CFC_point_read_is_faithful_on_every_tensor_rank S q 2
    exact hRead.symm
  let A : Model 4 [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointModel :=
    (tF.continuousLinearMapAt ℝ q).compContinuousAlternatingMap
      (F.compContinuousLinearMap (tT.symmL ℝ q))
  have hTheta : theta2 = A.toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro w
    have h := congrArg (fun T => tF.continuousLinearMapAt ℝ q
      (T (fun i => tT.symmL ℝ q (w i)))) hReturn
    change tF.continuousLinearMapAt ℝ q (tF.symmL ℝ q
      (theta2 (fun i => tT.continuousLinearMapAt ℝ q (tT.symmL ℝ q (w i))))) = A w at h
    simpa only [tF.continuousLinearMapAt_symmL (R := ℝ) hF,
      tT.continuousLinearMapAt_symmL (R := ℝ) hT,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using h
  let y : TargetFull := WithLp.toLp 2
    (actualTargetColor (theta0 Fin.elim0),WithLp.toLp 2 (fun a : Fin 3 × Fin 6 =>
      (actualTargetColor (theta2
        ![L (EuclideanSpace.single (ASDGeometry.pairFirst a.2) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond a.2) (1 : ℝ))])).ofLp a.1))
  have hPair (l : Fin 6) : actualTargetColumn l y = actualTargetColor
      (theta2 ![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
        L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))]) := by
    apply PiLp.ext
    intro a
    rfl
  have hFPair (l : Fin 6) : actualTargetColor
      (tF.continuousLinearMapAt ℝ q
        (F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)])) =
        actualTargetColumn l y := by
    rw [hPair,hTheta]
    change actualTargetColor (tF.continuousLinearMapAt ℝ q
      (F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)])) =
      actualTargetColor (tF.continuousLinearMapAt ℝ q
        (F (fun i => tT.symmL ℝ q
          (![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
            L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i))))
    have hArgs : (fun i : Fin 2 => tT.symmL ℝ q
        (![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))] i)) =
        ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hScalar : actualTargetAffineScalar L y = theta0 := by
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    rw [hw]
    apply actualTargetColor.injective
    exact (same_actual_affine_target_restoration_has_the_original_pair_values L y).1
  have hTwo : actualTargetAffineTwo L y = theta2 := by
    let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map L.toLinearEquiv
    have hBasis (i : Fin 4) : basis i = L (EuclideanSpace.single i (1 : ℝ)) := by
      change L (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
      rw [EuclideanSpace.basisFun_apply]
    have hAlt : (actualTargetTwoAlt y).compContinuousLinearMap L.symm.toContinuousLinearMap = A := by
      apply same_six_actual_basis_pairs_determine_the_alternating_tensor basis
      intro l
      simp only [hBasis]
      apply actualTargetColor.injective
      change actualTargetColor (actualTargetAffineTwo L y
        ![L (EuclideanSpace.single (ASDGeometry.pairFirst l) (1 : ℝ)),
          L (EuclideanSpace.single (ASDGeometry.pairSecond l) (1 : ℝ))]) = _
      rw [(same_actual_affine_target_restoration_has_the_original_pair_values L y).2,hPair,hTheta]
      rfl
    rw [hTheta]
    exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hAlt
  let e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q :=
    L.trans (tT.continuousLinearEquivAt ℝ q hT).symm
  have he (w : Model 4) : e w = tT.symmL ℝ q (L w) := by
    change (tT.continuousLinearEquivAt ℝ q hT).symm (L w) = _
    rw [tT.symm_continuousLinearEquivAt_eq (R := ℝ) hT]
  have hHodge (l : Fin 6) : F ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
      ∑ j : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l j) •
        F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] := by
    have h : gram.PosDef →
        ASDGeometry.volumeCoefficient S.completion S.metricData.metric q * frameMat.det =
          epsilon * Real.sqrt gram.det →
        ASDGeometry.hodgeAt S.completion S.metricData.metric q F
          ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
          ∑ j : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l j) •
            F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] := by
      simpa only [he] using fun hp hv =>
        same_actual_hodge_preserves_the_retained_orientation_in_every_ordinary_frame
          S.completion S.metricData.metric q e F epsilon hp hv l
    simpa only [hFValue] using h hPos hVolume
  have hSelf : ActualSignedSelfDual gram epsilon y := by
    intro a
    funext l
    have h := congrArg (fun w => actualTargetColor (tF.continuousLinearMapAt ℝ q w)) (hHodge l)
    simp only [map_smul,map_sum] at h
    have hPairSum :
        (∑ j : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l j) •
          actualTargetColor (tF.continuousLinearMapAt ℝ q
            (F ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)]))) =
        ∑ j : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l j) •
          actualTargetColumn j y := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg ((epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gram l j) • ·) (hFPair j)
    rw [hFPair l,hPairSum] at h
    have ha := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w.ofLp a) h
    simp only [PiLp.smul_apply,euclidean_sum_apply,actualTargetColumn_value,smul_eq_mul] at ha
    simpa only [actualSignedHodge,Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul] using ha.symm
  have hSquare := same_actual_anchored_ordinary_signed_hodge_is_an_involution
    S anchor q L hT epsilon hPos hVolume
  have hInverse := (same_signed_target_has_its_exact_smooth_twelve_encode_restore
    (Set.univ : Set (Model 4)) ∅ (fun _ : Model 4 => gram) epsilon contDiffOn_const
    (fun _ _ => hPos) (fun _ _ => hDet) isCompact_empty (empty_subset _)).2.2.2
      (0 : Model 4) (Set.mem_univ _) hSquare
  have hInput : v = actualSignedTargetEncode y := by
    dsimp only [v]
    rw [← hScalar,← hTwo]
    exact same_actual_affine_target_read_encodes_its_literal_restored_rows L y
  have hRestored : restored = y := by
    change actualSignedTargetRestore gram epsilon v = y
    rw [hInput]
    exact hInverse.2 y hSelf
  rw [hRestored]
  exact ⟨hScalar,hTwo⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryTargetInverse
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetCompositions -/
section
noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetCompositions

/-- The actual published native target frame is faithful on its L2 model.
This equality test uses the supplied original frame read in both directions. -/
theorem same_published_native_target_read_is_faithful
    {P H V : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (frame : P → H →ₗᵢ[ℝ] V) (native : Lp H 2 mu → P → V)
    (hNative : ∀ y,native y =ᵐ[mu] fun q => frame q (y q))
    {x y : Lp H 2 mu} (h : native x =ᵐ[mu] native y) : x = y := by
  apply Lp.ext
  filter_upwards [h,hNative x,hNative y] with q he hx hy
  apply (frame q).injective
  exact hx.symm.trans (he.trans hy)

/-- A literal original plateau-square target return gives both exact
cutoff compositions with the same T and N. -/
theorem same_actual_ordinary_plateau_square_gives_both_target_cutoff_compositions
    {P H V Z : Type*} [MeasurableSpace P] (mu : Measure P)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (frame : P → H →ₗᵢ[ℝ] V) (native : Lp H 2 mu → P → V)
    (hNative : ∀ y,native y =ᵐ[mu] fun q => frame q (y q))
    (chi eta : P → ℝ) (hPlateau : ∀ q,eta q * chi q = chi q)
    (T : Lp H 2 mu →L[ℝ] Z) (N : Z →L[ℝ] Lp H 2 mu)
    (M : Lp H 2 mu →L[ℝ] Lp H 2 mu)
    (hSquare : ∀ y,native (N (T y)) =ᵐ[mu] fun q => (eta q)^2 • native y q)
    (hM : ∀ y,native (M y) =ᵐ[mu] fun q => chi q • native y q) :
    (M.comp N).comp T = M ∧ N.comp (T.comp M) = M := by
  have hProduct (q : P) : (eta q)^2 * chi q = chi q := by
    calc
      (eta q)^2 * chi q = eta q * (eta q * chi q) := by ring
      _ = eta q * chi q := congrArg (fun t : ℝ => eta q * t) (hPlateau q)
      _ = chi q := hPlateau q
  constructor
  · ext y : 1
    apply same_published_native_target_read_is_faithful mu frame native hNative
    filter_upwards [hM (N (T y)),hSquare y,hM y] with q hleft hs hright
    change native (M (N (T y))) q = native (M y) q
    rw [hleft,hs,hright,smul_smul,mul_comm (chi q),hProduct q]
  · ext y : 1
    apply same_published_native_target_read_is_faithful mu frame native hNative
    filter_upwards [hSquare (M y),hM y] with q hs hm
    change native (N (T (M y))) q = native (M y) q
    rw [hs,hm,smul_smul,hProduct q]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetCompositions
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetPhysicalRead -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002ActualOrdinaryTargetInverse
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetPhysicalRead
universe u

/-- The actual ordinary full tensor read uses the same anchored tangent and
adjoint trivializations, in every ordered tensor slot. -/
def actualOrdinaryTensorRead
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (p : ℕ)
    (anchor : ASDGeometry.Complement S.completion)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) : TensorModel p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).continuousLinearMapAt
    ℝ q).compContinuousMultilinearMap
      ((T q).compContinuousLinearMap (fun _ =>
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor).symmL ℝ q))

/-- Reading and returning in the actual ordinary tensor chart is the
identity on the original physical tensor, at the same original point. -/
theorem same_actual_ordinary_tensor_read_returns_its_original_physical_tensor
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (anchor q : ASDGeometry.Complement S.completion)
      (T : ASDAdjoint.CovariantTensor S.bundle p),
      q ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor).baseSet →
      q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).baseSet →
      actualOrdinaryTensorReturn S p anchor (actualOrdinaryTensorRead S p anchor T q) q = T q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p anchor q T hT hF
  let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor
  let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
  apply ContinuousMultilinearMap.ext
  intro v
  change tF.symmL ℝ q (tF.continuousLinearMapAt ℝ q
    (T q (fun i => tT.symmL ℝ q (tT.continuousLinearMapAt ℝ q (v i))))) = T q v
  simp only [tF.symmL_continuousLinearMapAt (R := ℝ) hF,
    tT.symmL_continuousLinearMapAt (R := ℝ) hT]

/-- The original scalar and all ordered two-tensor affine rows have the
same twelve-coordinate encode as the actual anchored tensor read. -/
theorem same_original_ordinary_target_has_its_literal_anchored_affine_encode
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (anchor : ASDGeometry.Complement S.completion) (L : Model 4 ≃L[ℝ] Model 4)
      (T0 : ASDAdjoint.CovariantTensor S.bundle 0)
      (T2 : ASDAdjoint.CovariantTensor S.bundle 2) (x : Model 4),
    let e := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => e anchor + L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    let dir := fun (z : Model 4) (i : Fin 4) =>
      mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
    let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
    let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (z : Model 4) =>
      (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4
        (Module.finrank ℝ ASDAdjoint.AdjointModel) p =>
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
          (tF.continuousLinearMapAt ℝ (qMap z)
            (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p)
    ∀ hcolor : Module.finrank ℝ ASDAdjoint.AdjointModel = 3,
      coord x ∈ e.target →
      scalarReadTwelve hcolor (lit 0 T0 x) + twoReadTwelve hcolor (lit 2 T2 x) =
        actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 (qMap x)) +
          actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 (qMap x)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro anchor L T0 T2 x e coord qMap dir tF lit hcolor hx
  let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor
  have hT : qMap x ∈ tT.baseSet := by
    simpa only [qMap,tT,e,TangentBundle.trivializationAt_baseSet,extChartAt_source]
      using e.map_target hx
  have hDir (i : Fin 4) : tT.symmL ℝ (qMap x) (L (EuclideanSpace.single i (1 : ℝ))) = dir x i := by
    have h := actual_affine_chart_tangent_has_its_same_anchored_read
      anchor L x hx (EuclideanSpace.single i (1 : ℝ))
    exact (congrArg (tT.symmL ℝ (qMap x)) h).symm.trans
      (tT.symmL_continuousLinearMapAt (R := ℝ) hT _)
  have hRead0 : actualOrdinaryTensorRead S 0 anchor T0 (qMap x) Fin.elim0 =
      tF.continuousLinearMapAt ℝ (qMap x) (T0 (qMap x) Fin.elim0) := by
    change tF.continuousLinearMapAt ℝ (qMap x)
      (T0 (qMap x) (fun i => tT.symmL ℝ (qMap x) (Fin.elim0 i))) = _
    congr 2
    exact Subsingleton.elim _ _
  have hRead2 (i j : Fin 4) :
      actualOrdinaryTensorRead S 2 anchor T2 (qMap x)
        ![L (EuclideanSpace.single i (1 : ℝ)),L (EuclideanSpace.single j (1 : ℝ))] =
      tF.continuousLinearMapAt ℝ (qMap x) (T2 (qMap x) ![dir x i,dir x j]) := by
    change tF.continuousLinearMapAt ℝ (qMap x) (T2 (qMap x)
      (fun k => tT.symmL ℝ (qMap x)
        (![L (EuclideanSpace.single i (1 : ℝ)),L (EuclideanSpace.single j (1 : ℝ))] k))) = _
    congr 2
    funext k
    fin_cases k <;> exact hDir _
  have hLit0 : (fun j : Fin 0 => dir x (Fin.elim0 j)) = Fin.elim0 := Subsingleton.elim _ _
  have hLit2 (i j : Fin 4) : (fun k : Fin 2 => dir x (![i,j] k)) = ![dir x i,dir x j] := by
    funext k
    fin_cases k <;> rfl
  apply PiLp.ext
  rintro ⟨a,i⟩
  fin_cases i <;>
    simp [scalarReadTwelve,twoReadTwelve,twoReadTwelveValues,
      actualScalarTargetEncode,actualAffineTwoTargetEncode,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,
      euclidean_sum_apply,colorInsertion,actualFixedTensorEvaluation,
      Fin.sum_univ_succ,Fin.cases,Fin.induction,Fin.induction.go,
      hRead0,hRead2,lit,hLit0,hLit2] <;> rfl


/-- The actual signed ordinary encode and restore preserve the same original
physical target tensors whenever their original two-form value is self-dual. -/
theorem same_original_ordinary_target_survives_its_signed_read_and_return
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor q : P) (L : Model 4 ≃L[ℝ] Model 4),
    let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) anchor
    let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
    q ∈ tT.baseSet → q ∈ tF.baseSet →
    let dir := fun i : Fin 4 => tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ)))
    let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => S.metricData.metric.tensor q (dir i) (dir j)
    let frameMat : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion q (dir j)).ofLp i
    ∀ epsilon : ℝ, gram.PosDef →
      (OriginalASDMeasuredPRO002SignedTargetCoordinates.actualSignedTargetCrossBlock gram epsilon).det ≠ 0 →
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric q * frameMat.det =
        epsilon * Real.sqrt gram.det →
    ∀ (T0 : ASDAdjoint.CovariantTensor S.bundle 0) (T2 : ASDAdjoint.CovariantTensor S.bundle 2),
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T2 q) ∈
          OriginalASDRegularSourcePRO002HigherNativeTarget.nativeSelfDualValues S q →
    let v := actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 q) +
      actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 q)
    let full := OriginalASDMeasuredPRO002SignedTargetCoordinates.actualSignedTargetRestore gram epsilon v
    actualOrdinaryTensorReturn S 0 anchor (actualTargetAffineScalar L full) q = T0 q ∧
      actualOrdinaryTensorReturn S 2 anchor (actualTargetAffineTwo L full) q = T2 q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor q L tT tF hT hF dir gram frameMat epsilon hPos hDet hVolume T0 T2 hNative v full
  have h0 := same_actual_ordinary_tensor_read_returns_its_original_physical_tensor
    S 0 anchor q T0 hT hF
  have h2 := same_actual_ordinary_tensor_read_returns_its_original_physical_tensor
    S 2 anchor q T2 hT hF
  have hN : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis
        (actualOrdinaryTensorReturn S 2 anchor (actualOrdinaryTensorRead S 2 anchor T2 q) q) ∈
      OriginalASDRegularSourcePRO002HigherNativeTarget.nativeSelfDualValues S q := by
    rw [h2]
    exact hNative
  have h := same_native_selfdual_rows_are_recovered_by_their_actual_ordinary_target_read
    S anchor q L hT hF epsilon hPos hDet hVolume
    (actualOrdinaryTensorRead S 0 anchor T0 q) (actualOrdinaryTensorRead S 2 anchor T2 q) hN
  change actualTargetAffineScalar L full = actualOrdinaryTensorRead S 0 anchor T0 q ∧
    actualTargetAffineTwo L full = actualOrdinaryTensorRead S 2 anchor T2 q at h
  rw [h.1,h.2]
  exact ⟨h0,h2⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetPhysicalRead
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetPeriodization -/
section
noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetPeriodization
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The same bounded original target row is periodized through exactly the
source packet's Haar read and return, after its actual scalar cutoff. -/
theorem same_given_ordinary_target_row_has_its_cutoff_periodic_read
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (O : Set (Model 4))
    (periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2)
    (restrictBody : PeriodicBodyL2 →L[ℝ] OrdinaryWindowL2 O)
    (hRestrict : ∀ u, (fun q => restrictBody u q) =ᵐ[(volume : Measure (Model 4)).restrict O]
      fun q => u (physicalToTorus q))
    (hLeft : restrictBody.comp periodize = ContinuousLinearMap.id ℝ (OrdinaryWindowL2 O))
    (R : Y →L[ℝ] OrdinaryWindowL2 O)
    (eta : Model 4 → ℝ) (hEta : Continuous eta) (hCompact : HasCompactSupport eta) :
    ∃ T : Y →L[ℝ] PeriodicBodyL2,
      T = periodize.comp ((compactScalarL2 (F := BodyValue)
        ((volume : Measure (Model 4)).restrict O) eta hEta hCompact).comp R) ∧
      (∀ y, (fun z => T y (physicalToTorus z)) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun z => eta z • R y z) := by
  let flat := (volume : Measure (Model 4)).restrict O
  let M := compactScalarL2 (F := BodyValue) flat eta hEta hCompact
  let T := periodize.comp (M.comp R)
  refine ⟨T,rfl,?_⟩
  intro y
  have hBack : restrictBody (T y) = M (R y) := DFunLike.congr_fun hLeft (M (R y))
  filter_upwards [hRestrict (T y),compactScalarL2_value flat eta hEta hCompact (R y)]
    with z hr hm
  calc
    T y (physicalToTorus z) = restrictBody (T y) z := hr.symm
    _ = M (R y) z := congrArg (fun f : OrdinaryWindowL2 O => f z) hBack
    _ = eta z • R y z := hm

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetPeriodization
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetSquareProduct -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002OrdinaryTargetPhysicalRead
open OriginalASDMeasuredPRO002OrdinaryTargetPeriodization
open OriginalASDMeasuredPRO002SameNativePhysicalRepresentative
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetSquareProduct
universe u
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The actual original target row, source Haar periodizer and native signed
return have the exact outer-cutoff square product. Native membership is
the unchanged TargetSet, and the point inverse uses its actual self-dual
fiber. No inverse-on-target or target roundtrip is assumed here. -/
theorem same_actual_ordinary_target_read_and_return_have_their_outer_cutoff_square
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let YT := ASDLinearization.TargetSpace S.measure 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (TY : Submodule ℝ YT),
      (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : H ≃L[ℝ] TY) (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let x0 := e anchor
    let coord := fun z : Model 4 => x0+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) anchor
    let dir := fun (z : Model 4) (i : Fin 4) =>
      tT.symmL ℝ (e.symm z) (L (EuclideanSpace.single i (1 : ℝ)))
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      S.metricData.metric.tensor (e.symm z) (dir z i) (dir z j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (e.symm z) (dir z j)).ofLp i
    ∀ (O Q : Set (Model 4)), IsCompact Q → Q ⊆ O →
      coord '' O ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    ∀ (epsilon : ℝ),
      (∀ z ∈ coord '' Q,(gram z).PosDef) →
      (∀ z ∈ coord '' Q,(actualSignedTargetCrossBlock (gram z) epsilon).det ≠ 0) →
      (∀ z ∈ coord '' Q,ASDGeometry.volumeCoefficient S.completion S.metricData.metric (e.symm z) *
        (frameMat z).det = epsilon * Real.sqrt (gram z).det) →
    ∀ (eta : Model 4 → ℝ), Continuous eta → tsupport eta ⊆ coord '' Q →
    ∀ (periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2)
      (restrictBody : PeriodicBodyL2 →L[ℝ] OrdinaryWindowL2 O),
      (∀ u,(fun z => restrictBody u z) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun z => u (physicalToTorus z)) →
      restrictBody.comp periodize = ContinuousLinearMap.id ℝ (OrdinaryWindowL2 O) →
    ∀ (R : TY →L[ℝ] OrdinaryWindowL2 O),
      (∀ (y : TY)
        (u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0)
        (u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 0),
        y.val = WithLp.toLp 2 (u0.val,u2.val) →
        ∀ (T0 : ASDAdjoint.CovariantTensor S.bundle 0) (T2 : ASDAdjoint.CovariantTensor S.bundle 2),
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1) u0 T0 →
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) u2 T2 →
          (fun z => R y z) =ᵐ[(volume : Measure (Model 4)).restrict O] fun z =>
            actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 (qMap z)) +
              actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 (qMap z))) →
    let V := e.source ∩ e ⁻¹' (coord '' Q)
    let full := fun (u : PeriodicBodyL2) (q : P) => eta (e q) •
      actualSignedTargetRestore (gram (e q)) epsilon
        (u (physicalToTorus (L.symm (e q-x0))))
    ∀ (N : PeriodicBodyL2 →L[ℝ] H),
      (∀ u,nativeRead (IY (N u)) =ᵐ[S.measure]
        V.indicator (fun q => WithLp.toLp 2
          (actualOrdinaryNativeReturn S 0 anchor q (actualTargetAffineScalar L (full u q)),
           actualOrdinaryNativeReturn S 2 anchor q (actualTargetAffineTwo L (full u q))))) →
    let outer := V.indicator (fun q => eta (e q))
    ∃ (T : H →L[ℝ] PeriodicBodyL2) (Reta : H →L[ℝ] OrdinaryWindowL2 O),
      T = periodize.comp Reta ∧
      (∀ y,(fun z => Reta y z) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun z => eta (coord z) • R (IY y) z) ∧
      (∀ y,(fun z => T y (physicalToTorus z)) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun z => eta (coord z) • R (IY y) z) ∧
      (∀ y,nativeRead (IY (N (T y))) =ᵐ[S.measure]
        fun q => (outer q)^2 • nativeRead (IY y) q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro H YT nativeRead TY hTY IY anchor L e x0 coord qMap tT dir gram frameMat
    O Q hQ hQO hOU epsilon hPos hDet hVolume eta hEta hEtaQ
    periodize restrictBody hRestrict hLeft R hR V full N hN outer
  have hCoordInj : Injective coord := by
    intro x y h
    exact L.injective (add_left_cancel h)
  have hRawQ : IsCompact (coord '' Q) := hQ.image (continuous_const.add L.continuous)
  have hRawQU : coord '' Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor :=
    (Set.image_mono hQO).trans hOU
  have hEtaBack : Continuous (eta ∘ coord) := hEta.comp (continuous_const.add L.continuous)
  have hEtaBackCompact : HasCompactSupport (eta ∘ coord) := by
    apply hQ.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hQ.isClosed
    intro x hx
    obtain ⟨z,hz,heq⟩ := hEtaQ (subset_tsupport eta (by exact hx))
    exact (hCoordInj heq) ▸ hz
  obtain ⟨T,hDefinition,hT⟩ := same_given_ordinary_target_row_has_its_cutoff_periodic_read
    O periodize restrictBody hRestrict hLeft (R.comp IY.toContinuousLinearMap)
      (eta ∘ coord) hEtaBack hEtaBackCompact
  obtain ⟨hV,eLocal,hLocalEq,hELocal⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor (coord '' Q) hRawQ (fun z hz => (hRawQU hz).1)
  let back := actualAffineCoordinateEquiv (-L.symm x0) L.symm
  have hBack (z : Model 4) : back z = L.symm (z-x0) := by
    change -L.symm x0+L.symm z = _
    rw [map_sub]
    abel
  have hCoordBack (z : Model 4) : coord (back z) = z := by
    change x0+L (back z) = z
    rw [hBack,L.apply_symm_apply]
    abel
  have hBackCoord (z : Model 4) : back (coord z) = z := by
    rw [hBack]
    change L.symm (x0+L z-x0) = z
    rw [add_sub_cancel_left,L.symm_apply_apply]
  have hPre : back ⁻¹' Q = coord '' Q := by
    ext z
    constructor
    · intro hz
      exact ⟨back z,hz,hCoordBack z⟩
    · rintro ⟨x,hx,rfl⟩
      change back (coord x) ∈ Q
      rw [hBackCoord]
      exact hx
  have hBackMeasure : Measure.QuasiMeasurePreserving back
      ((volume : Measure (Model 4)).restrict (coord '' Q))
      ((volume : Measure (Model 4)).restrict Q) := by
    have h := same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions
      (-L.symm x0) L.symm Q
    change Measure.QuasiMeasurePreserving back
      ((volume : Measure (Model 4)).restrict (back ⁻¹' Q))
      ((volume : Measure (Model 4)).restrict Q) at h
    rw [hPre] at h
    exact h
  have hQOmeas : (volume : Measure (Model 4)).restrict Q ≤ volume.restrict O :=
    Measure.restrict_mono hQO le_rfl
  let Reta : H →L[ℝ] OrdinaryWindowL2 O :=
    (OriginalASDMeasuredPRO002AffineBodyFirstReads.compactScalarL2 (F := BodyValue)
      ((volume : Measure (Model 4)).restrict O) (eta ∘ coord) hEtaBack hEtaBackCompact).comp
        (R.comp IY.toContinuousLinearMap)
  have hReta (y : H) : (fun z => Reta y z) =ᵐ[(volume : Measure (Model 4)).restrict O]
      fun z => eta (coord z) • R (IY y) z :=
    OriginalASDMeasuredPRO002AffineBodyFirstReads.compactScalarL2_value
      ((volume : Measure (Model 4)).restrict O) (eta ∘ coord) hEtaBack hEtaBackCompact (R (IY y))
  refine ⟨T,Reta,hDefinition,hReta,hT,?_⟩
  intro y
  have hyNative : (IY y).val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1 := by
    rw [←hTY]
    exact (IY y).property
  let u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 :=
    ⟨(WithLp.ofLp (IY y).val).1,actual_original_target_scalar_jet_mem_sobolev_set S 1 _ hyNative⟩
  let u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 :=
    ⟨(WithLp.ofLp (IY y).val).2,actual_original_target_two_form_jet_mem_sobolev_set S 1 _ hyNative⟩
  obtain ⟨T0,hPhysical0,hZero0⟩ := same_original_native_vector_has_its_literal_physical_tensor
    S 0 0 (fun _ => 1) u0
  obtain ⟨T2,hPhysical2,hZero2⟩ := same_original_native_vector_has_its_literal_physical_tensor
    S 2 0 (fun _ => 1) u2
  have hLiteral := hR (IY y) u0 u2 rfl T0 T2 hPhysical0 hPhysical2
  have hTLocal := hELocal.ae (hBackMeasure.ae (ae_mono hQOmeas (hT y)))
  have hRLocal := hELocal.ae (hBackMeasure.ae (ae_mono hQOmeas hLiteral))
  have hSelf := original_low_target_has_same_selfdual_zero_row S (IY y).val hyNative
  have hProduct : nativeRead (IY (N (T y))) =ᵐ[S.measure.restrict V]
      fun q => (outer q)^2 • nativeRead (IY y) q := by
    filter_upwards [ae_restrict_of_ae (hN (T y)),hTLocal,hRLocal,hLocalEq,
      ae_restrict_of_ae hSelf,ae_restrict_mem hV.measurableSet] with q hn ht hr he hs hq
    have hqT : q ∈ tT.baseSet := by
      simpa only [tT,e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq.1
    have hqF : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).baseSet := by
      have hF := (hRawQU hq.2).2
      change e.symm (e q) ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).baseSet at hF
      rw [e.left_inv hq.1] at hF
      exact hF
    have hQMap : qMap (back (e q)) = q := by
      change e.symm (coord (back (e q))) = q
      rw [hCoordBack,e.left_inv hq.1]
    change eLocal q = e q at he
    change T y (physicalToTorus (back (eLocal q))) =
      eta (coord (back (eLocal q))) • R (IY y) (back (eLocal q)) at ht
    change R (IY y) (back (eLocal q)) =
      actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 (qMap (back (eLocal q)))) +
        actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 (qMap (back (eLocal q)))) at hr
    rw [he,hQMap] at hr
    rw [he,hCoordBack,hr,hBack] at ht
    have hNative2 : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T2 q) ∈ nativeSelfDualValues S q := by
      rw [hZero2,one_smul]
      exact hs
    have hReturn :
        actualOrdinaryTensorReturn S 0 anchor
          (actualTargetAffineScalar L (actualSignedTargetRestore (gram (e q)) epsilon
            (actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 q) +
              actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 q)))) q = T0 q ∧
        actualOrdinaryTensorReturn S 2 anchor
          (actualTargetAffineTwo L (actualSignedTargetRestore (gram (e q)) epsilon
            (actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 q) +
              actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 q)))) q = T2 q := by
      let gramQ : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
        S.metricData.metric.tensor q
          (tT.symmL ℝ q (L (EuclideanSpace.single i (1 : ℝ))))
          (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ))))
      let frameQ : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
        (ASDGeometry.tangentCoordinates S.completion q
          (tT.symmL ℝ q (L (EuclideanSpace.single j (1 : ℝ))))).ofLp i
      have hPoint : e.symm (e q) = q := e.left_inv hq.1
      have hGramEq : gram (e q) = gramQ := by
        exact congrArg (fun p : P => fun i j : Fin 4 =>
          S.metricData.metric.tensor p
            (tT.symmL ℝ p (L (EuclideanSpace.single i (1 : ℝ))))
            (tT.symmL ℝ p (L (EuclideanSpace.single j (1 : ℝ))))) hPoint
      have hFrameEq : frameMat (e q) = frameQ := by
        exact congrArg (fun p : P => fun i j : Fin 4 =>
          (ASDGeometry.tangentCoordinates S.completion p
            (tT.symmL ℝ p (L (EuclideanSpace.single j (1 : ℝ))))).ofLp i) hPoint
      have hPosQ : Matrix.PosDef gramQ := by
        rw [← hGramEq]
        exact hPos (e q) hq.2
      have hDetQ : Matrix.det (actualSignedTargetCrossBlock gramQ epsilon) ≠ 0 := by
        rw [← hGramEq]
        exact hDet (e q) hq.2
      have hVolumeQ : ASDGeometry.volumeCoefficient S.completion S.metricData.metric q *
          Matrix.det frameQ = epsilon * Real.sqrt (Matrix.det gramQ) := by
        have hv := hVolume (e q) hq.2
        change ASDGeometry.volumeCoefficient S.completion S.metricData.metric (e.symm (e q)) *
          Matrix.det (frameMat (e q)) = epsilon * Real.sqrt (Matrix.det (gram (e q))) at hv
        rw [hGramEq,hFrameEq,hPoint] at hv
        exact hv
      rw [hGramEq]
      exact same_original_ordinary_target_survives_its_signed_read_and_return
        S anchor q L hqT hqF epsilon hPosQ hDetQ hVolumeQ T0 T2 hNative2
    rw [hn,Set.indicator_of_mem hq]
    change WithLp.toLp 2 (_,_) = _
    simp only [full,ht,map_smul,smul_smul]
    change WithLp.toLp 2
      ((eta (e q) * eta (e q)) • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
          (actualOrdinaryTensorReturn S 0 anchor _ q),
       (eta (e q) * eta (e q)) • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
          (actualOrdinaryTensorReturn S 2 anchor _ q)) = _
    rw [hReturn.1,hReturn.2,hZero0,hZero2]
    simp only [one_smul,outer,Set.indicator_of_mem hq,pow_two,nativeRead,u0,u2] <;>
      apply WithLp.ofLp_injective <;>
      exact Prod.ext rfl rfl
  filter_upwards [hN (T y),(ae_restrict_iff' hV.measurableSet).mp hProduct] with q hn hp
  by_cases hq : q ∈ V
  · exact hp hq
  · rw [hn,Set.indicator_of_notMem hq]
    simp only [outer,Set.indicator_of_notMem hq,zero_pow (by decide : 2 ≠ 0),zero_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetSquareProduct
end
end -- isolated ordinary target source
/- END prepared source -/

/- BEGIN prepared source KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeScalarExtension -/
section
noncomputable section
open Set Function Filter Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeScalarExtension

/-- A compact smooth scalar in the actual chart extends by zero to the
original manifold. Its native and chart values, support and plateau are
literal; this supplies the same outer cutoff for source and target returns. -/
theorem same_original_ordinary_chart_scalar_has_its_smooth_native_zero_extension
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∀ (anchor : P) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ (extChartAt (𝓡 4) anchor).target →
    ∀ (eta : Model 4 → ℝ), ContDiff ℝ ∞ eta → tsupport eta ⊆ Q →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    ∃ outer : P → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ outer ∧ HasCompactSupport outer ∧ tsupport outer ⊆ V ∧
      (∀ q,outer q = V.indicator (fun p => eta (e p)) q) ∧
      (∀ z ∈ Q,outer (e.symm z) = eta z) ∧
      ∀ (chi : P → ℝ),
        (∀ q ∈ tsupport chi,q ∈ e.source ∧ e q ∈ interior {z | eta z = 1}) →
        (∀ q,outer q * chi q = chi q) ∧
        (∀ q ∈ tsupport chi,outer =ᶠ[𝓝 q] fun _ => 1) := by
  classical
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P anchor Q hQ hQt eta hEta hEtaQ e V
  let outer : P → ℝ := e.source.indicator (fun q => eta (e q))
  have hVImage : V = e.symm '' Q := by
    ext q
    constructor
    · rintro ⟨hq,hQq⟩
      exact ⟨e q,hQq,e.left_inv hq⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.map_target (hQt hz),?_⟩
      change e (e.symm z) ∈ Q
      rw [e.right_inv (hQt hz)]
      exact hz
  have hV : IsCompact V := by
    rw [hVImage]
    exact hQ.image_of_continuousOn ((continuousOn_extChartAt_symm anchor).mono hQt)
  have hOuterSupport : tsupport outer ⊆ V := by
    apply closure_minimal _ hV.isClosed
    intro q hq
    change outer q ≠ 0 at hq
    have hSource : q ∈ e.source := by
      by_contra hn
      exact hq (Set.indicator_of_notMem hn _)
    refine ⟨hSource,?_⟩
    have hEtaNonzero : eta (e q) ≠ 0 := by
      simpa only [outer,Set.indicator_of_mem hSource] using hq
    exact hEtaQ (subset_tsupport eta hEtaNonzero)
  have hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ outer := by
    apply contMDiff_of_tsupport
    intro q hq
    have hSource := (hOuterSupport hq).1
    have hChart : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e q :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hSource)
    apply (hEta.contMDiff.contMDiffAt.comp q hChart).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source anchor).mem_nhds hSource] with p hp
    exact Set.indicator_of_mem hp _
  have hWhole (q : P) : outer q = V.indicator (fun p => eta (e p)) q := by
    by_cases hq : q ∈ V
    · simp only [outer,Set.indicator_of_mem hq,Set.indicator_of_mem hq.1]
    · rw [Set.indicator_of_notMem hq]
      by_cases hs : q ∈ e.source
      · rw [show outer q = eta (e q) from Set.indicator_of_mem hs _]
        apply image_eq_zero_of_notMem_tsupport
        exact fun he => hq ⟨hs,hEtaQ he⟩
      · exact Set.indicator_of_notMem hs _
  refine ⟨outer,hSmooth,hV.of_isClosed_subset (isClosed_tsupport outer) hOuterSupport,
    hOuterSupport,hWhole,?_,?_⟩
  · intro z hz
    change e.source.indicator (fun q => eta (e q)) (e.symm z) = eta z
    rw [Set.indicator_of_mem (e.map_target (hQt hz)),e.right_inv (hQt hz)]
  · intro chi hPlateau
    have hOne (q : P) (hq : q ∈ tsupport chi) : outer =ᶠ[𝓝 q] fun _ => 1 := by
      obtain ⟨hs,he⟩ := hPlateau q hq
      have hc : ContinuousAt e q :=
        (continuousOn_extChartAt anchor).continuousAt
          (by simpa only [e,extChartAt_source] using (isOpen_extChartAt_source anchor).mem_nhds hs)
      filter_upwards [(isOpen_extChartAt_source anchor).mem_nhds hs,
        hc.preimage_mem_nhds (isOpen_interior.mem_nhds he)] with p hp hEtaOne
      change e.source.indicator (fun t => eta (e t)) p = 1
      rw [Set.indicator_of_mem hp]
      have hMem : e p ∈ interior {z | eta z = 1} := hEtaOne
      have hValue : e p ∈ {z | eta z = 1} := interior_subset hMem
      exact hValue
    refine ⟨?_,hOne⟩
    intro q
    by_cases hq : chi q = 0
    · simp only [hq,mul_zero]
    · rw [(hOne q (subset_tsupport chi hq)).eq_of_nhds,one_mul]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeScalarExtension
end
end -- isolated ordinary target source
/- END prepared source -/
