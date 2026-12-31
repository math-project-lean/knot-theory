import Pro002V004.OriginalSignedEndCoefficientAlgebra
import Pro002V004.OriginalCylinderWeakProductRow
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Pro002V004.OriginalEndPhysicalForward
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianCoordinateExpression
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCoreDominatedL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndActualCoreProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCore
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import Pro002V004.OriginalFixedStripNativeHessianAssembly
import Pro002V004.OriginalGlobalAndEndReferenceFoundation

section
/- Actual full-cylinder forward proof units, with unchanged original public statements. -/

/- Original namespace unit: OriginalSignedEndHessianFirstJetNorm -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndSpatialDivergenceRow Pro002Resume.OriginalEndRaisedTrace
open Pro002V004.OriginalEndSpatialCurlRow Pro002V004.OriginalEndTemporalComponentSpatialRow
open Pro002V004.OriginalSignedEndSlices
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
open OriginalASDRegularSourcePRO002RealizationFiniteJetBound
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology Manifold ContDiff BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private bframe raisedEntries from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002V004.OriginalSignedEndHessianFirstJetNorm
universe u

/-- Temporal signing by either actual end sign preserves the uniform bound
for the actual smooth boundary Hessian by the same
original rank-two CFC jet. Both read premises are the literal conclusions
of the original smooth extended end-slice supplier. The cone frame is used
only through its actual product metric and the original Hodge convention. -/
theorem original_signed_end_hessian_is_bounded_by_the_same_native_first_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime),
      1 < tm.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      ∀ (f : FixedCone.SmoothExtended Kb),
        (∀ b, f.1 b = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (0,1))))) →
        (∀ b v, f.2 b v = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0))))) →
        ∀ y : B,
          let H := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
            (S.boundary side).val (S.boundary side).property.1
              (S.boundary side).property.2
          ‖FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
              (FixedCone.smoothNativeField Kb (H (signedBoundarySlice σ f))) y‖ ≤
            12 * ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
              S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
              (fun _ => 1) a 1 (q y)‖ := by
  classical
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side z₀ tm ht Kb B q f hφ hα y H
  let JT := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1
  let J := JT (q y)
  have hJ (w) : J w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val a 1 (q y) w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1 (q y)) w
  let p := (y.val,tm)
  let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
  let frame := actualEndMetricFrame S side p hp z₀
  let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
  let read := CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) (p := 2) ASDAdjoint.AdjointModel
    S.metricData.metric (q y) ASDDomains.coefficientBasis J
  have hRead : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) a 1 (q y) = read := by
    ext idx
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis (q y)
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val a 1 (q y) (fun j =>
          CovariantSobolev.metricFrame S.metricData.metric (q y) (idx.1 j))) idx.2 =
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis (q y)
        (J (fun j => CovariantSobolev.metricFrame S.metricData.metric (q y) (idx.1 j))) idx.2
    rw [one_mul]
    exact congrArg (fun v : ASDAdjoint.Fiber S.bundle (q y) =>
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis (q y) v idx.2) (hJ _).symm
  rw [hRead]
  let e := SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y
  let V := fun v : TangentSpace (𝓡 3) y =>
    ASDGeometry.endVector S.completion side p hp (v,0)
  let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1
  let hD := GaugeGeometry.hilbertNativeAdjointConnection_contMDiff (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  have hFrame (i : Fin 3) : frame i.succ = V (e i) := rfl
  have hZero : frame 0 = ASDGeometry.endVector S.completion side p hp (0,1) := rfl
  have hNorm := same_original_first_jet_colors_and_spatial_trace_use_the_native_norm
    S hGeom hν side p ht hp z₀ J
  change (∀ i j : Fin 4, ‖R (J ![frame i,frame j])‖ ≤ ‖read‖) ∧
    ‖∑ l : Fin 3, R (J ![frame l.succ,frame l.succ])‖ ≤ 3 * ‖read‖ at hNorm
  let L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 4) (q y) :=
    mfderiv (𝓡 3) (𝓡 4) (actualEndSlice S.completion side tm) y
  have hL (v : TangentSpace (𝓡 3) y) : L v = V v :=
    actualEndSlice_derivative_is_original_endVector S.completion side tm y v
  let Rlin : ASDAdjoint.Fiber S.bundle (q y) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    (AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (originalActualAdjointEndCoefficientLinear S.bundle side (q y))
  let C : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 3) y) SU2HilbertTrace.HilbertSU2 :=
    Rlin.compContinuousMultilinearMap
      (J.compContinuousLinearMap (fun _ : Fin 2 => L))
  have hC (u v : TangentSpace (𝓡 3) y) : C ![u,v] = R (J ![V u,V v]) := by
    change R (J (fun i : Fin 2 => L (![u,v] i))) = _
    have hArgs : (fun i : Fin 2 => L (![u,v] i)) = ![V u,V v] := by
      funext i
      fin_cases i
      · exact hL u
      · exact hL v
    rw [hArgs]
  have hDiv : SphereIntegration.coneSmoothCoordinateDivergence Kb hν.ne' z₀ D hD f.2 y =
      ∑ l : Fin 3, R (J ![frame l.succ,frame l.succ]) := by
    rw [original_spatial_divergence_is_the_same_first_jet_contraction
      S hGeom hν.ne' a ha side z₀ tm ht f.2 hα y]
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 3, raisedEntries Kb (ν : ℝ) z₀ y i j •
          C ![bframe Kb z₀ y i,bframe Kb z₀ y j] := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hC,hJ]
      _ = ∑ l : Fin 3, C ![e l,e l] :=
        original_raised_coordinate_contraction_is_the_same_cone_frame_trace
          Kb hν.ne' z₀ y C.toMultilinearMap
      _ = _ := by simp only [hC,hFrame]
  have hDφ (i : Fin 3) : D f.1 y (e i) = R (J ![frame i.succ,frame 0]) := by
    have h := original_temporal_component_spatial_derivative_is_the_same_first_jet
      S hGeom a ha side z₀ tm ht f.1 hφ y (e i)
    simpa only [hFrame,hZero,hJ] using h
  have hDσ (i : Fin 3) : D (signedBoundarySlice σ f).1 y (e i) =
      σ • R (J ![frame i.succ,frame 0]) := by
    rw [original_signed_temporal_slice_has_its_same_boundary_covariant_derivative
      S side σ f y (e i),hDφ]
  have hσnorm : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hCurl := (original_native_spatial_D1_and_hodge_are_the_same_first_jet_rows
    S hGeom hν.ne' a ha side z₀ tm ht f.2 hα y).2
  have hCurlRead (i : Fin 3) :
      SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i) =
        R (J ![V (e (SphereIntegration.coneHodgeFirst i)),V (e (SphereIntegration.coneHodgeSecond i))]) -
        R (J ![V (e (SphereIntegration.coneHodgeSecond i)),V (e (SphereIntegration.coneHodgeFirst i))]) := by
    rw [hJ,hJ]
    exact hCurl i
  have hSpatial (i : Fin 3) :
      ‖(H (signedBoundarySlice σ f)).2 y (e i)‖ ≤ 3 * ‖read‖ := by
    change ‖-D (signedBoundarySlice σ f).1 y (e i) + SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i)‖ ≤ _
    rw [hDσ,hCurlRead]
    have hA := hNorm.1 i.succ 0
    have hB := hNorm.1 (SphereIntegration.coneHodgeFirst i).succ
      (SphereIntegration.coneHodgeSecond i).succ
    have hC' := hNorm.1 (SphereIntegration.coneHodgeSecond i).succ
      (SphereIntegration.coneHodgeFirst i).succ
    simp only [hFrame] at hB hC'
    exact (norm_add_le _ _).trans (by
      rw [norm_neg,norm_smul,hσnorm,one_mul]
      have hSub := norm_sub_le
        (R (J ![V (e (SphereIntegration.coneHodgeFirst i)),V (e (SphereIntegration.coneHodgeSecond i))]))
        (R (J ![V (e (SphereIntegration.coneHodgeSecond i)),V (e (SphereIntegration.coneHodgeFirst i))]))
      linarith)
  have hScalar : ‖(H (signedBoundarySlice σ f)).1 y‖ ≤ 3 * ‖read‖ := by
    change ‖SphereIntegration.coneSmoothCoordinateDivergence Kb hν.ne' z₀ D hD f.2 y‖ ≤ _
    rw [hDiv]
    exact hNorm.2
  let out := FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
    (FixedCone.smoothNativeField Kb (H (signedBoundarySlice σ f))) y
  have hComponent : ∀ i : Fin 4, ‖out i‖ ≤ 3 * ‖read‖ := by
    intro i
    fin_cases i
    · exact hScalar
    · exact hSpatial 0
    · exact hSpatial 1
    · exact hSpatial 2
  calc
    ‖out‖ ≤ ∑ i : Fin 4, ‖out i‖ := same_finite_native_tuple_norm_le_sum out
    _ ≤ ∑ _i : Fin 4, 3 * ‖read‖ := Finset.sum_le_sum fun i _ => hComponent i
    _ = 12 * ‖read‖ := by simp; ring

end Pro002V004.OriginalSignedEndHessianFirstJetNorm

end -- noncomputable section for OriginalSignedEndHessianFirstJetNorm


/- Original namespace unit: OriginalSignedEndHessianMeasurability -/
noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndJointNativeDirections
open Pro002V004.OriginalEndJointCoefficientDerivatives
open Pro002V004.OriginalEndJointPartialDerivatives
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace Pro002V004.OriginalSignedEndHessianMeasurability
universe u

/-- A fixed continuous linear coefficient map of the same original joint
read preserves measurability of the actual boundary Hessian. The actual
boundary Hessian. The proof uses the proved physical first-order formula,
three literal cone-direction derivatives and the original smooth zeroth
coefficient. The selected smooth slices need no measurability as a family. -/
theorem original_smooth_end_slices_have_measurable_hessian_after_the_same_constant_coordinate_map
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : (ν : ℝ) ≠ 0)
    (side : Bool) (z₀ : Circle)
    (L : SU2OneForm.RealForm →L[ℝ] SU2OneForm.RealForm) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let Kb := ASDGeometry.endKnot (K := K) side
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb
  ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (bf : ↥Completion.PositiveTime → FixedCone.SmoothExtended Kb),
      (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (bf t)) b =
          L (actualEndRankOneCoefficients S.bundle side (ν : ℝ) z₀ T (b,t))) →
      Measurable (fun p : B × ↥Completion.PositiveTime =>
        FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb
            (SphereIntegration.nativeConeExtendedHessian Kb hν z₀
              (S.boundary side).val (S.boundary side).property.1
                (S.boundary side).property.2 (bf p.2))) p.1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro Kb B T hT bf hbf
  let c := actualEndRankOneCoefficients S.bundle side (ν : ℝ) z₀ T
  let D := actualEndRankOneDirectionalDerivative S.bundle side (ν : ℝ) z₀ T
  let Z := FixedConeBridge.nativeHessianZerothCoefficient Kb hν z₀
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let g := fun p : B × ↥Completion.PositiveTime =>
    (∑ j : Fin 3, SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (L (D j.succ p))) + Z p.1 (L (c p))
  have hc := original_rank_one_end_coefficients_are_jointly_smooth
    S.bundle S.adjoint side hν z₀ T hT
  have hD (j : Fin 3) : Continuous (D j.succ) :=
    (original_rank_one_directional_coefficients_are_jointly_smooth
      S.bundle S.adjoint side hν z₀ T hT j.succ).continuous
  have hZ : Continuous (fun p : B × ↥Completion.PositiveTime => Z p.1) :=
    (FixedConeBridge.nativeHessianZerothCoefficient_contMDiff Kb hν z₀
      (S.boundary side).val (S.boundary side).property.1
        (S.boundary side).property.2).continuous.comp continuous_fst
  have hg : Continuous g :=
    (continuous_finset_sum Finset.univ (fun j _ =>
      (SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)).continuous.comp
        (L.continuous.comp (hD j)))).add (hZ.clm_apply (L.continuous.comp hc.continuous))
  have hSlice (t : ↥Completion.PositiveTime) :
      FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (bf t)) = fun b => L (c (b,t)) :=
    funext (hbf t)
  have hOut (p : B × ↥Completion.PositiveTime) :
      FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb
          (SphereIntegration.nativeConeExtendedHessian Kb hν z₀
            (S.boundary side).val (S.boundary side).property.1
              (S.boundary side).property.2 (bf p.2))) p.1 = g p := by
    rw [FixedConeBridge.nativeHessian_physical_coordinates Kb hν z₀
      (S.boundary side).val (S.boundary side).property.1
        (S.boundary side).property.2 (bf p.2) p.1,hSlice p.2]
    change (∑ j : Fin 3, SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (mvfderiv (𝓡 3) (fun b => L (c (b,p.2))) p.1
        (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ p.1 j))) + Z p.1 (L (c p)) = _
    apply congrArg (fun x => x + Z p.1 (L (c p)))
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (SpatialHessian.clifford (EuclideanSpace.basisFun (Fin 3) ℝ j))
    let v := SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ p.1 j
    have hPair : MDifferentiableAt (𝓡 3) Completion.ambientEndModel
        (fun b : B => (b,p.2)) p.1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hcSlice : MDifferentiableAt (𝓡 3) 𝓘(ℝ,SU2OneForm.RealForm)
        (fun b => c (b,p.2)) p.1 :=
      MDifferentiableAt.comp (f := fun b : B => (b,p.2)) (g := c)
        p.1 ((hc p).mdifferentiableAt (by simp)) hPair
    have hL : MDifferentiableAt 𝓘(ℝ,SU2OneForm.RealForm) 𝓘(ℝ,SU2OneForm.RealForm)
        L (c p) := (L.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
    calc
      mvfderiv (𝓡 3) (fun b => L (c (b,p.2))) p.1 v =
          L (mvfderiv (𝓡 3) (fun b => c (b,p.2)) p.1 v) := by
        change mvfderiv (𝓡 3) (L ∘ fun b => c (b,p.2)) p.1 v = _
        rw [mvfderiv_comp_apply p.1 hL hcSlice,mvfderiv_eq_fderiv,L.fderiv]
        rfl
      _ = L (D j.succ p) := congrArg L
        (same_joint_spatial_derivative_is_the_fixed_time_slice_derivative c p.1 p.2
          ((hc p).mdifferentiableAt (by simp)) v)
  have hFun := funext hOut
  rw [hFun]
  exact hg.measurable

end Pro002V004.OriginalSignedEndHessianMeasurability

end -- noncomputable section for OriginalSignedEndHessianMeasurability


/- Original namespace unit: OriginalSignedEndCoreLiteralGraph -/
noncomputable section
open Set Function Bundle Filter MeasureTheory Manifold
open scoped Manifold BigOperators Matrix ENNReal Topology ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002V004.OriginalSignedEndHessianFirstJetNorm
open Pro002V004.OriginalSignedEndSlices
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalSignedEndHessianMeasurability
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalSignedEndCoreLiteralGraph
universe u

set_option maxHeartbeats 3200000
open OriginalASDRegularSourcePRO002NativeEndMetricFrame

/-- Every original admitted rank-one core has its actual boundary Hessian
in product L2, with the same native first-jet bound. Its literal boundary
Hilbert profiles lie in the same minimal Hessian graph almost everywhere.
The output measurability is derived from the actual smooth end coefficients,
and the norm is the original moving CFC norm. -/
theorem same_original_InputCore_supplies_its_literal_signed_boundary_hessian_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (e : Bool) (z₀ : Circle)
      (a : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1),
      let Kb := ASDGeometry.endKnot (K := K) e
      let μ : Measure (E e) := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
      let τ : Measure Time := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
      let Bop := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
        (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2
      let T : Lp SU2OneForm.RealForm 2 μ →ₗ.[ℝ] Lp SU2OneForm.RealForm 2 μ :=
        FixedCone.minimalHessian Kb hν z₀ (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2
      T.adjoint = T →
      let c := fun p : E e × Time => temporalSignedRead σ
        (actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀
          a.val.val (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩))
      let jet := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 1
      let first := fun p : E e × Time =>
        let pos : ↥Completion.PositiveTime :=
          ⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩
        let q := actualEndMap S.completion e (p.1,pos)
        let frame := actualEndMetricFrame S e (p.1.val,pos)
          (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos)) z₀
        (WithLp.toLp 2 (fun α : Fin 2 → Fin 4 =>
          AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear S.bundle e q
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val a.val.val 1 q (fun j => frame (α j))))) :
                  PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2))
      ∃ bf : Time → FixedCone.SmoothExtended Kb,
        (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (bf t)) b = c (b,t)) ∧
        let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
        (∀ p, g p = Pro002V004.OriginalEndJetCoefficientMaps.hessianMap σ hσ (first p)) ∧
        MemLp c 2 (μ.prod τ) ∧ MemLp g 2 (μ.prod τ) ∧
        eLpNorm g 2 (μ.prod τ) ≤ 12 * eLpNorm jet 2 (S.measure.restrict (endRegion e)) ∧
        MemLp (Pro002Resume.ProductL2Profile.boundaryProfile μ c) 2 τ ∧
        MemLp (Pro002Resume.ProductL2Profile.boundaryProfile μ g) 2 τ ∧
        (∀ᵐ t ∂τ,
          ((Pro002Resume.ProductL2Profile.boundaryProfile μ c t : Lp SU2OneForm.RealForm 2 μ),
            (Pro002Resume.ProductL2Profile.boundaryProfile μ g t : Lp SU2OneForm.RealForm 2 μ)) ∈
            (T.graph : Submodule ℝ (Lp SU2OneForm.RealForm 2 μ × Lp SU2OneForm.RealForm 2 μ))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time E μCyl endMap endRegion readTime hOpen hMembership hTimeRead
  have hDominated :=
    (OriginalASDRegularSourcePRO002NativeEndCoreDominatedL2.same_original_InputCore_jets_control_their_actual_measured_end_reads
      (F := KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm)
        S hGeom endRegion readTime hOpen hMembership hTimeRead).choose_spec.2.2
  have hProfiles :=
    (OriginalASDRegularSourcePRO002NativeEndActualCoreProfile.same_original_InputCore_has_its_literal_end_L2_and_boundary_Hilbert_profile
      S hGeom hν endRegion readTime hOpen hMembership hTimeRead).choose_spec.2.2
  intro e z₀ a Kb μ τ Bop T hSelf c jet first
  let pos : Time → ↥Completion.PositiveTime := fun t =>
    ⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩
  have hSlices (t : ↥Completion.PositiveTime) :=
    original_smooth_rank_one_end_slice_has_its_same_smooth_extended_field
      S.bundle S.adjoint e t a.val.val a.val.property.1
  choose bf0 hTemporal hSpatial hCoordinates using hSlices
  let L := (temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) σ hσ).toContinuousLinearEquiv.toContinuousLinearMap
  let bf : Time → FixedCone.SmoothExtended Kb := fun t => signedBoundarySlice σ (bf0 (pos t))
  have hC (t : Time) (b : E e) :
      FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (bf t)) b = c (b,t) :=
    (original_boundary_slice_has_its_literal_signed_coordinates
      (ν : ℝ) z₀ σ (bf0 (pos t)) b).trans
        (congrArg (temporalSignedRead σ) (hCoordinates (pos t) (ν : ℝ) z₀ b))
  let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
    (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
  have hLiteral (p : E e × Time) : g p =
      Pro002V004.OriginalEndJetCoefficientMaps.hessianMap σ hσ (first p) := by
    have hRows :=
      Pro002V004.OriginalSignedEndLiteralHessianRow.original_signed_end_hessian_has_its_literal_native_first_jet_rows
        S hGeom hν σ a.val.val a.val.property.1 e z₀ (pos p.2) p.2.property
          (bf0 (pos p.2)) (hTemporal (pos p.2)) (hSpatial (pos p.2)) p.1
    let q := actualEndMap S.completion e (p.1,pos p.2)
    let frame := actualEndMetricFrame S e (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
    let color := fun v : ASDAdjoint.Fiber S.bundle q =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle e q v)
    let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val a.val.val 1 q
    have hFirstPair (i j : Fin 4) : first p ![i,j] =
        color (J ![frame i,frame j]) := by
      change color (J (fun z => frame (![i,j] z))) = _
      apply congrArg color
      apply congrArg J
      funext z
      fin_cases z <;> rfl
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (g p) 0 = ∑ l : Fin 3,first p ![l.succ,l.succ]
      have hRow := hRows.1
      change (g p) 0 = ∑ l : Fin 3,
        color (J ![frame l.succ,frame l.succ]) at hRow
      simpa only [hFirstPair] using hRow
    · change (g p) j.succ = -(σ • first p ![j.succ,0]) +
        (first p ![(SphereIntegration.coneHodgeFirst j).succ,
            (SphereIntegration.coneHodgeSecond j).succ] -
          first p ![(SphereIntegration.coneHodgeSecond j).succ,
            (SphereIntegration.coneHodgeFirst j).succ])
      have hSpatialCoordinate : (g p) j.succ =
          (Bop (bf p.2)).2 p.1
            (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ p.1 j) := by
        fin_cases j <;> rfl
      rw [hSpatialCoordinate]
      have hRow := hRows.2 j
      change (Bop (bf p.2)).2 p.1
          (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ p.1 j) =
        -(σ • color (J ![frame j.succ,frame 0])) +
        (color (J ![frame (SphereIntegration.coneHodgeFirst j).succ,
            frame (SphereIntegration.coneHodgeSecond j).succ]) -
          color (J ![frame (SphereIntegration.coneHodgeSecond j).succ,
            frame (SphereIntegration.coneHodgeFirst j).succ])) at hRow
      simpa only [hFirstPair] using hRow
  have hJoint := original_smooth_end_slices_have_measurable_hessian_after_the_same_constant_coordinate_map
    S hν.ne' e z₀ L a.val.val a.val.property.1
      (fun t => signedBoundarySlice σ (bf0 t))
      (fun t b => (original_boundary_slice_has_its_literal_signed_coordinates
        (ν : ℝ) z₀ σ (bf0 t) b).trans
          (congrArg (temporalSignedRead σ) (hCoordinates t (ν : ℝ) z₀ b)))
  have hPosMeas : Measurable pos := by
    exact (show Measurable (fun t : Time => (t : ℝ)) from
      measurable_subtype_coe).subtype_mk
  have hIncludeMeas : Measurable (fun p : E e × Time => (p.1,pos p.2)) :=
    measurable_fst.prodMk (hPosMeas.comp measurable_snd)
  have hgPullback := hJoint.comp
    (f := fun p : E e × Time => (p.1,pos p.2)) hIncludeMeas
  have hgMeas : Measurable g := hgPullback
  have hPointBound (p : E e × Time) :
      ‖g p‖ ≤ 12 * ‖jet (actualEndMap S.completion e (p.1,pos p.2))‖ := by
    have h := original_signed_end_hessian_is_bounded_by_the_same_native_first_jet
      S hGeom hν σ hσ a.val.val a.val.property.1 e z₀ (pos p.2) p.2.property
        (bf0 (pos p.2)) (hTemporal (pos p.2)) (hSpatial (pos p.2)) p.1
    exact h
  have hL2 := hDominated e 1 a (⟨1, by decide⟩ : Fin 2) 12 g
    hgMeas.aestronglyMeasurable hPointBound
  have hc : MemLp c 2 (μ.prod τ) := L.comp_memLp' (hProfiles e z₀ a).1
  have hg : MemLp g 2 (μ.prod τ) := hL2.1
  have hTimeEmbedding : MeasurableEmbedding (fun t : Time => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  letI : SigmaFinite τ := by
    apply SigmaFinite.of_map τ hTimeEmbedding.measurable.aemeasurable
    have hmap : Measure.map (fun t : Time => (t : ℝ)) τ =
        (volume : Measure ℝ).restrict (Set.Ioi 1) := by
      dsimp [τ]
      rw [hTimeEmbedding.map_comap,Subtype.range_coe]
    rw [hmap]
    infer_instance
  letI : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
  obtain ⟨hcSlices,_,_⟩ := Pro002Resume.ProductL2Slices.literal_product_L2_has_boundary_slices hc
  obtain ⟨hgSlices,_,_⟩ := Pro002Resume.ProductL2Slices.literal_product_L2_has_boundary_slices hg
  obtain ⟨hcProfile,_,_⟩ := Pro002Resume.ProductL2Profile.literal_product_L2_has_its_same_boundary_profile hc
  obtain ⟨hgProfile,_,_⟩ := Pro002Resume.ProductL2Profile.literal_product_L2_has_its_same_boundary_profile hg
  refine ⟨bf,hC,hLiteral,hc,hg,?_,hcProfile,hgProfile,?_⟩
  · simpa only [ENNReal.ofReal_ofNat] using hL2.2
  · filter_upwards [hcSlices,hgSlices] with t hct hgt
    have hf : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (bf t)) := by
      change MemLp (FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (bf t))) 2 μ
      exact MemLp.ae_eq (Eventually.of_forall fun b => (hC t b).symm) hct
    have hBf : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (Bop (bf t))) := hgt
    have hv : FixedCone.toH Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (bf t)) hf =
          Pro002Resume.ProductL2Profile.boundaryProfile μ c t := by
      change hf.toLp _ = _
      rw [Pro002Resume.ProductL2Profile.boundaryProfile,dif_pos hct]
      apply Lp.ext
      filter_upwards [hf.coeFn_toLp,hct.coeFn_toLp] with b hfb htb
      exact hfb.trans ((hC t b).trans htb.symm)
    have hOut : FixedCone.toH Kb (ν : ℝ) z₀
        (FixedCone.smoothNativeField Kb (Bop (bf t))) hBf =
          Pro002Resume.ProductL2Profile.boundaryProfile μ g t := by
      change hBf.toLp _ = _
      rw [Pro002Resume.ProductL2Profile.boundaryProfile,dif_pos hgt]
    have hGraph :=
      OriginalASDRegularSourcePRO002NativeEndCore.same_original_native_smooth_boundary_field_enters_its_same_minimal_hessian
        S hν (fun _ => z₀) e hSelf (bf t) hf hBf
    rw [hv,hOut] at hGraph
    exact hGraph

end Pro002V004.OriginalSignedEndCoreLiteralGraph

end -- noncomputable section for OriginalSignedEndCoreLiteralGraph


/- Original namespace unit: OriginalSignedEndCoreHessianGraph -/
noncomputable section
open Set Function Bundle Filter MeasureTheory Manifold
open scoped Manifold BigOperators Matrix ENNReal Topology ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002V004.OriginalSignedEndHessianFirstJetNorm
open Pro002V004.OriginalSignedEndSlices
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalSignedEndHessianMeasurability
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalSignedEndCoreHessianGraph
universe u


/-- Every original admitted rank-one core has its actual boundary Hessian
in product L2, with the same native first-jet bound. Its literal boundary
Hilbert profiles lie in the same minimal Hessian graph almost everywhere.
The output measurability is derived from the actual smooth end coefficients,
and the norm is the original moving CFC norm. -/
theorem same_original_InputCore_supplies_its_actual_signed_boundary_hessian_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (e : Bool) (z₀ : Circle)
      (a : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1),
      let Kb := ASDGeometry.endKnot (K := K) e
      let μ : Measure (E e) := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
      let τ : Measure Time := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
      let Bop := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
        (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2
      let T : Lp SU2OneForm.RealForm 2 μ →ₗ.[ℝ] Lp SU2OneForm.RealForm 2 μ :=
        FixedCone.minimalHessian Kb hν z₀ (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2
      T.adjoint = T →
      let c := fun p : E e × Time => temporalSignedRead σ
        (actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀
          a.val.val (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩))
      let jet := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 1
      ∃ bf : Time → FixedCone.SmoothExtended Kb,
        (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (bf t)) b = c (b,t)) ∧
        let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
        MemLp c 2 (μ.prod τ) ∧ MemLp g 2 (μ.prod τ) ∧
        eLpNorm g 2 (μ.prod τ) ≤ 12 * eLpNorm jet 2 (S.measure.restrict (endRegion e)) ∧
        MemLp (Pro002Resume.ProductL2Profile.boundaryProfile μ c) 2 τ ∧
        MemLp (Pro002Resume.ProductL2Profile.boundaryProfile μ g) 2 τ ∧
        (∀ᵐ t ∂τ,
          ((Pro002Resume.ProductL2Profile.boundaryProfile μ c t : Lp SU2OneForm.RealForm 2 μ),
            (Pro002Resume.ProductL2Profile.boundaryProfile μ g t : Lp SU2OneForm.RealForm 2 μ)) ∈
            (T.graph : Submodule ℝ (Lp SU2OneForm.RealForm 2 μ × Lp SU2OneForm.RealForm 2 μ))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time E μCyl endMap endRegion readTime hOpen hMembership hTimeRead
  intro e z₀ a Kb μ τ Bop T hSelf c jet
  have hLiteral :=
    Pro002V004.OriginalSignedEndCoreLiteralGraph.same_original_InputCore_supplies_its_literal_signed_boundary_hessian_graph
      S hGeom hν σ hσ endRegion readTime hOpen hMembership hTimeRead e z₀ a hSelf
  exact ⟨hLiteral.choose,hLiteral.choose_spec.1,hLiteral.choose_spec.2.2⟩

end Pro002V004.OriginalSignedEndCoreHessianGraph

end -- noncomputable section for OriginalSignedEndCoreHessianGraph


/- Original namespace unit: OriginalSignedEndCoreWeakTimeGraph -/
noncomputable section
open Set Function Bundle Filter MeasureTheory Manifold
open scoped Manifold BigOperators Matrix ENNReal Topology ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002V004.OriginalEndTimeFirstJetRow
open Pro002V004.OriginalEndCoreTimeDerivativeL2
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalEndJointCoefficientDerivatives
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalSignedEndCoreWeakTimeGraph
universe u

/-- The literal end read of every original admitted core, with a genuine
end cutoff, belongs to the original full-cylinder weak time graph. The two
coefficient functions and the boundary Hilbert space are exactly the original
ones; only the mandated zero extension across the unused halfline is taken. -/
theorem same_original_InputCore_signed_cutoff_supplies_its_actual_full_time_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (e : Bool) (z₀ : Circle)
      (a : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
      (χ : ℝ → ℝ), ContDiff ℝ 1 χ →
      (∀ t : ℝ, t ≤ 2 → χ t = 0) →
      ∀ (C D : ℝ), (∀ t : ℝ, ‖χ t‖ ≤ C) → (∀ t : ℝ, ‖deriv χ t‖ ≤ D) →
      let Kb := ASDGeometry.endKnot (K := K) e
      let μ : Measure (E e) := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
      let pos := fun t : Time =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ :
          ↥Completion.PositiveTime)
      let c := fun p : E e × Time =>
        temporalSignedRead σ
          (Pro002Resume.OriginalEndJointRankOneCoefficients.actualEndRankOneCoefficients
            S.bundle e (ν : ℝ) z₀ a.val.val (p.1,pos p.2))
      let d := fun p : E e × Time =>
        temporalSignedRead σ
          (actualEndRankOneDirectionalDerivative S.bundle e (ν : ℝ) z₀ a.val.val 0
            (p.1,pos p.2))
      let F := fun p : E e × Time => χ p.2.val • c p
      let DF := fun p : E e × Time => deriv χ p.2.val • c p + χ p.2.val • d p
      ∃ (U DU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
        (U =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension F)) ∧
        (DU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension DF)) ∧
        KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) U DU := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time E μCyl endMap endRegion readTime hOpen hMembership hTimeRead
  have hProfiles :=
    (OriginalASDRegularSourcePRO002NativeEndActualCoreProfile.same_original_InputCore_has_its_literal_end_L2_and_boundary_Hilbert_profile
      S hGeom hν endRegion readTime hOpen hMembership hTimeRead).choose_spec.2.2
  have hTimeL2 := same_original_InputCore_supplies_its_actual_time_coefficient_L2
    S hGeom hν endRegion readTime hOpen hMembership hTimeRead
  intro e z₀ a χ hχ hχzero C D hχbound hχdbound Kb μ pos c d F DF
  let L := (temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) σ hσ).toContinuousLinearEquiv.toContinuousLinearMap
  have hc : MemLp c 2 (μ.prod halfTimeMeasure) := L.comp_memLp' (hProfiles e z₀ a).1
  have hd : MemLp d 2 (μ.prod halfTimeMeasure) := L.comp_memLp' (hTimeL2 e z₀ a).1
  letI : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
  have hDeriv : ∀ᵐ b ∂μ, ∀ t : HalfTime,
      HasDerivAt (fun r => c (b,halfTimeCurve t r)) (d (b,t)) t.val := by
    exact Eventually.of_forall fun b t => L.hasFDerivAt.comp_hasDerivAt t.val
      (original_joint_rank_one_coefficients_have_their_literal_halfline_time_derivative
        S.bundle S.adjoint e hν.ne' z₀ a.val.val a.val.property.1 b t)
  exact same_cutoff_halfline_coefficients_have_their_actual_full_time_graph
    hc hd hDeriv χ hχ hχzero C D hχbound hχdbound

end Pro002V004.OriginalSignedEndCoreWeakTimeGraph

end -- noncomputable section for OriginalSignedEndCoreWeakTimeGraph


/- Original namespace unit: OriginalSignedEndCoreCylinderGraph -/
noncomputable section
open Set Function Bundle Filter MeasureTheory Manifold
open scoped Manifold BigOperators Matrix ENNReal Topology ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002V004.OriginalEndTimeFirstJetRow
open Pro002V004.OriginalSignedEndCoreWeakTimeGraph
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalSignedEndCoreHessianGraph
open Pro002V004.OriginalHalfLineSpatialGraph
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalEndJointCoefficientDerivatives
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalSignedEndCoreCylinderGraph
universe u

/-- The same original InputCore supplies both actual first cylinder graph
relations after the retained end cutoff: the weak time derivative and the
original minimalHessian graph. This is the forward native-core admission;
the inverse-output native return is a separate, still required construction. -/
theorem same_original_InputCore_signed_cutoff_supplies_both_actual_cylinder_graph_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (e : Bool) (z₀ : Circle)
      (a : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
      (χ : ℝ → ℝ), ContDiff ℝ 1 χ →
      (∀ t : ℝ, t ≤ 2 → χ t = 0) →
      ∀ (C D : ℝ), (∀ t : ℝ, ‖χ t‖ ≤ C) → (∀ t : ℝ, ‖deriv χ t‖ ≤ D) →
      let Kb := ASDGeometry.endKnot (K := K) e
      let μ : Measure (E e) := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
      let Bop := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
        (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2
      let T : Lp SU2OneForm.RealForm 2 μ →ₗ.[ℝ] Lp SU2OneForm.RealForm 2 μ :=
        FixedCone.minimalHessian Kb hν z₀ (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2
      T.adjoint = T →
      let pos := fun t : Time =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ :
          ↥Completion.PositiveTime)
      let c := fun p : E e × Time =>
        temporalSignedRead σ
          (Pro002Resume.OriginalEndJointRankOneCoefficients.actualEndRankOneCoefficients
            S.bundle e (ν : ℝ) z₀ a.val.val (p.1,pos p.2))
      let d := fun p : E e × Time =>
        temporalSignedRead σ
          (actualEndRankOneDirectionalDerivative S.bundle e (ν : ℝ) z₀ a.val.val 0
            (p.1,pos p.2))
      let F := fun p : E e × Time => χ p.2.val • c p
      let DF := fun p : E e × Time => deriv χ p.2.val • c p + χ p.2.val • d p
      ∃ bf : Time → FixedCone.SmoothExtended Kb,
        (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (bf t)) b = c (b,t)) ∧
        let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
        ∃ (U DU BU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
          (U =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension F)) ∧
          (DU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension DF)) ∧
          (BU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ
            (literalZeroExtension (fun p : E e × Time => χ p.2.val • g p))) ∧
          KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
            (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) U DU ∧
          (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (U t,BU t) ∈ T.graph) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time E μCyl endMap endRegion readTime hOpen hMembership hTimeRead
  intro e z₀ a χ hχ hχzero C D hχbound hχdbound Kb μ Bop T hSelf pos c d F DF
  change ∃ bf : Time → FixedCone.SmoothExtended Kb,
    (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
      (FixedCone.smoothNativeField Kb (bf t)) b = c (b,t)) ∧
    let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
      (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
    ∃ (U DU BU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
      (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
      (U =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension F)) ∧
      (DU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension DF)) ∧
      (BU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ
        (literalZeroExtension (fun p : E e × Time => χ p.2.val • g p))) ∧
      KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
        (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) U DU ∧
      (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (U t,BU t) ∈ T.graph)
  have hBoundaryGraph :=
    same_original_InputCore_supplies_its_actual_signed_boundary_hessian_graph
      S hGeom hν σ hσ endRegion readTime hOpen hMembership hTimeRead e z₀ a hSelf
  let bf : Time → FixedCone.SmoothExtended Kb := hBoundaryGraph.choose
  have hCoordinates := hBoundaryGraph.choose_spec.1
  have hc := hBoundaryGraph.choose_spec.2.1
  have hg := hBoundaryGraph.choose_spec.2.2.1
  have hGraph := hBoundaryGraph.choose_spec.2.2.2.2.2.2
  let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
    (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
  have hFullTime :=
    same_original_InputCore_signed_cutoff_supplies_its_actual_full_time_graph
      S hGeom hν σ hσ endRegion readTime hOpen hMembership hTimeRead
        e z₀ a χ hχ hχzero C D hχbound hχdbound
  let U : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
      (Lp SU2OneForm.RealForm 2 μ) := hFullTime.choose
  let DU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
      (Lp SU2OneForm.RealForm 2 μ) := hFullTime.choose_spec.choose
  have hFullTimeRows := hFullTime.choose_spec.choose_spec
  have hU := hFullTimeRows.1
  have hDU := hFullTimeRows.2.1
  have hWeak := hFullTimeRows.2.2
  letI : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
  have hSpatialExtension :=
    same_halfline_spatial_graph_survives_its_literal_cutoff_extension
      T hc hg hGraph χ hχ.continuous.measurable C hχbound U hU
  let BU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
      (Lp SU2OneForm.RealForm 2 μ) := hSpatialExtension.choose
  have hBU := hSpatialExtension.choose_spec.1
  have hSpatial := hSpatialExtension.choose_spec.2
  exact Exists.intro bf (And.intro hCoordinates
    (Exists.intro U (Exists.intro DU (Exists.intro BU
      (And.intro hU (And.intro hDU (And.intro hBU (And.intro hWeak hSpatial))))))))

end Pro002V004.OriginalSignedEndCoreCylinderGraph

end -- noncomputable section for OriginalSignedEndCoreCylinderGraph


/- Original namespace unit: OriginalMeasuredCompactEndTests -/
noncomputable section
open Set Function Bundle Filter MeasureTheory Manifold
open scoped Manifold BigOperators Matrix ENNReal Topology ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002V004.OriginalEndTimeFirstJetRow
open Pro002V004.OriginalSignedEndCoreCylinderGraph
open Pro002V004.OriginalCylinderGraphGreenIdentity
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open Pro002V004.OriginalSignedEndCoreWeakTimeGraph
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalSignedEndCoreHessianGraph
open Pro002V004.OriginalHalfLineSpatialGraph
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalEndJointCoefficientDerivatives
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalMeasuredCompactEndTests
universe u

/-- Every same smooth compactly supported physical tensor supplies an actual
original native test, both signed cylinder graph rows, and the weak pairing
against every solution of that same full-cylinder equation. The mandated
frame condition belongs to this exact Raw. Native core membership is derived
from it, rather than added as a test-class premise. Compactness here is in the
complement; axis-touching cover tests require the separate finite-deck return. -/
theorem actual_source_frames_supply_same_compact_end_tests_and_their_weak_pairing
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (e : Bool) (z₀ : Circle)
      (a : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      ∀ L : Set P, IsCompact L → (∀ q ∉ L, a q = 0) →
      ∀ (χ : ℝ → ℝ), ContDiff ℝ 1 χ →
      (∀ t : ℝ, t ≤ 2 → χ t = 0) →
      ∀ (C D : ℝ), (∀ t : ℝ, ‖χ t‖ ≤ C) → (∀ t : ℝ, ‖deriv χ t‖ ≤ D) →
      let Kb := ASDGeometry.endKnot (K := K) e
      let μ : Measure (E e) := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
      let Bop := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
        (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2
      let T : Lp SU2OneForm.RealForm 2 μ →ₗ.[ℝ] Lp SU2OneForm.RealForm 2 μ :=
        FixedCone.minimalHessian Kb hν z₀ (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2
      T.adjoint = T →
      let pos := fun t : Time =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ :
          ↥Completion.PositiveTime)
      let c := fun p : E e × Time =>
        temporalSignedRead σ
          (Pro002Resume.OriginalEndJointRankOneCoefficients.actualEndRankOneCoefficients
            S.bundle e (ν : ℝ) z₀ a (p.1,pos p.2))
      let d := fun p : E e × Time =>
        temporalSignedRead σ
          (actualEndRankOneDirectionalDerivative S.bundle e (ν : ℝ) z₀ a 0
            (p.1,pos p.2))
      let F := fun p : E e × Time => χ p.2.val • c p
      let DF := fun p : E e × Time => deriv χ p.2.val • c p + χ p.2.val • d p
      ∃ bf : Time → FixedCone.SmoothExtended Kb,
        (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (bf t)) b = c (b,t)) ∧
        let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
        ∃ (U DU BU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
          (U =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension F)) ∧
          (DU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension DF)) ∧
          (BU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ
            (literalZeroExtension (fun p : E e × Time => χ p.2.val • g p))) ∧
          KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
            (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) U DU ∧
          (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (U t,BU t) ∈ T.graph) ∧
          ∀ (shift : ℝ)
            (u du bu f : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
              (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
            KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
              (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) u du →
            (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (u t,bu t) ∈ T.graph) →
            σ • du + bu + shift • u = f →
            inner ℝ f U = inner ℝ u ((-σ) • DU + BU + shift • U) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time E μCyl endMap endRegion readTime hOpen hMembership hTimeRead
  intro e z₀ a ha L hL hZero χ hχ hχzero C D hχbound hχdbound
  intro Kb μ Bop T hSelf pos c d F DF
  have hνnat : ν ≠ 0 := by exact_mod_cast hν.ne'
  have hCompactReturn := actual_source_frames_return_every_same_compact_smooth_native_tensor
    S hFrame hGeom hνnat 1 1 a ha L hL hZero
  let b := hCompactReturn.choose
  have hb : b.val.val = a := hCompactReturn.choose_spec
  have hCore := same_original_InputCore_signed_cutoff_supplies_both_actual_cylinder_graph_rows
    S hGeom hν σ hσ endRegion readTime hOpen hMembership hTimeRead e z₀ b
      χ hχ hχzero C D hχbound hχdbound hSelf
  simp only [hb] at hCore
  let bf : Time → FixedCone.SmoothExtended Kb := hCore.choose
  have hCoordinates := hCore.choose_spec.1
  have hProfiles := hCore.choose_spec.2
  let U : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
      (Lp SU2OneForm.RealForm 2 μ) := hProfiles.choose
  let DU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
      (Lp SU2OneForm.RealForm 2 μ) := hProfiles.choose_spec.choose
  let BU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
      (Lp SU2OneForm.RealForm 2 μ) := hProfiles.choose_spec.choose_spec.choose
  have hRows := hProfiles.choose_spec.choose_spec.choose_spec
  have hU := hRows.1
  have hDU := hRows.2.1
  have hBU := hRows.2.2.1
  have hWeak := hRows.2.2.2.1
  have hSpatial := hRows.2.2.2.2
  change ∃ bf : Time → FixedCone.SmoothExtended Kb,
    (∀ t b, FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
      (FixedCone.smoothNativeField Kb (bf t)) b = c (b,t)) ∧
    let g := fun p : E e × Time => FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
      (FixedCone.smoothNativeField Kb (Bop (bf p.2))) p.1
    ∃ (U DU BU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
      (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
      (U =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension F)) ∧
      (DU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension DF)) ∧
      (BU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ
        (literalZeroExtension (fun p : E e × Time => χ p.2.val • g p))) ∧
      KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
        (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) U DU ∧
      (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (U t,BU t) ∈ T.graph) ∧
      ∀ (shift : ℝ)
        (u du bu f : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
        KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) u du →
        (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (u t,bu t) ∈ T.graph) →
        σ • du + bu + shift • u = f →
        inner ℝ f U = inner ℝ u ((-σ) • DU + BU + shift • U)
  refine Exists.intro bf (And.intro hCoordinates
    (Exists.intro U (Exists.intro DU (Exists.intro BU
      (And.intro hU (And.intro hDU (And.intro hBU
        (And.intro hWeak (And.intro hSpatial ?_)))))))))
  intro shift u du bu f hu hbu hEq
  exact same_cylinder_solution_supplies_its_actual_weak_test_pairing
    (Lp SU2OneForm.RealForm 2 μ) T hSelf σ shift
      u du bu f hu hbu hEq U DU BU hWeak hSpatial

end Pro002V004.OriginalMeasuredCompactEndTests

end -- noncomputable section for OriginalMeasuredCompactEndTests

end -- isolated original source unit
