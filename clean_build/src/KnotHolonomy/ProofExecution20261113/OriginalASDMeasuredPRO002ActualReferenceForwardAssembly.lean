import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisCutoffRoundtrip
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead

open scoped Matrix Matrix.Norms.Elementwise

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualGivenReferenceCoreAffineRows.lean -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
open OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows
open OriginalASDMeasuredPRO002GivenAffineReferenceOperatorRows
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGivenReferenceCoreAffineRows
universe u v
abbrev V := Model 4
local instance : NormedAddCommGroup CoverOneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ CoverOneTensor := ContinuousMultilinearMap.normedSpace

/-- The same given global reference realizer, original core, and literal
rank-zero and rank-two native target reads determine its physical affine
operator row. The supplied B and f are kept throughout the actual core,
normalization, first tensor, signed Hodge, and flat measure calls. -/
theorem same_given_reference_core_and_native_target_reads_have_the_actual_affine_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let weight := S.weight
    let mu := S.measure
    let TY := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ weight →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (weight q)⁻¹) → (∀ q,0 < weight q) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P), (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY1 : Submodule ℝ TY)
      (hTY1 : (TY1 : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 mu ≃L[ℝ] TY1)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Lp (EuclideanSpace ℝ (Fin 12)) 2 mu,
        nativeRead (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace mu 1))
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (Pref : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 mu),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 weight 0 SX TY1
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (s : Completion.Surface disk) (center : V) (L : V ≃L[ℝ] V) (Q : Set V),
      IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : V),z ∈ Q → ASDAdjoint.deckCoordinates nu j z ∈ Q) →
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let coord := fun x : V => center+L x
      let back := fun x : V => L.symm (x-center)
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : V → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val
        S.nativeAdjoint B →
      ContDiffOn ℝ ∞ f U → GivenNormalizedNativeTensorRows S hGeom s B f →
    ∀ (epsilon : ℝ),
      (∀ᵐ z ∂cover,
        (if 0 < ASDGeometry.orientationForm G (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
      (∀ z ∈ Q,(affineCoverGram (CovariantSobolev.metricGram gc z) L).PosDef ∧
        (actualSignedTargetCrossBlock
          (affineCoverGram (CovariantSobolev.metricGram gc z) L) epsilon).det ≠ 0) →
    ∀ (b : Core) (x : X), (IX x : ASDLinearization.SourceSpace mu 1) = jet b →
    ∀ (theta0 : V → ScalarTensor) (theta2 : V → TwoTensor),
      let y : TY := IY (Pref x)
      ((fun z : Z => (WithLp.ofLp y).1 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 z.val))) →
      ((fun z : Z => (WithLp.ofLp y).2 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 z.val))) →
      let theta := originalOrbifoldTensorLift S.bundle C 1 b.val.val (b.property s)
      let read := fun x : V => tensorBodyRead ((theta (coord x)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap))
      let phi := fun x : V => f (coord x)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let kappa := fun c d l : Fin 3 => basis.repr
        (originalModelCommutatorBilinear (basis (idx d)) (basis (idx l))) (idx c)
      let Gamma := fun (x : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
        basis.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
      let row := fun z : V =>
        (∑ j : Fin 4,signedPrincipal (g (back z)) epsilon j
          (fderiv ℝ read (back z) (e j))) +
        signedLowerCoefficient kappa g epsilon Gamma Aref phi (back z) (read (back z))
      (fun z => actualScalarTargetEncode (theta0 z) + actualAffineTwoTargetEncode L (theta2 z))
        =ᵐ[(volume : Measure V).restrict Q] row := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro weight mu TY Core jet nativeRead hWeight hInverse hPositive isR hRegular
    endRegion hOpen hRegion TY1 hTY1 IY targetFrame hTargetFrame SX X _ _ IX Pref hPref
    s center L Q hQ hQU hInv C U Z pc coord back gc g rho cover B f hB hf hGiven
    epsilon hSign hGram b x hX theta0 theta2 y h0 h2 theta read phi e basis idx kappa Gamma Aref row
  obtain ⟨Tn,hTn,hOrb,hTnValue,hCoverRows,hNative⟩ :=
    same_given_reference_realizer_has_the_same_supplied_B_and_f_on_each_original_core
      S hGeom hWeight hInverse hPositive isR hRegular endRegion hOpen hRegion
      TY1 hTY1 IY targetFrame hTargetFrame SX X IX Pref hPref s B f hGiven b x hX
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,hCoverMap,_⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hNativeCover :
      (fun z : Z => WithLp.toLp 2
        ((WithLp.ofLp y).1 0 (pc z),(WithLp.ofLp y).2 0 (pc z))) =ᵐ[cover] fun z =>
      nativeFirstRows (preferredOrientationSign G (pc z))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis (Tn (pc z))) := hCoverMap.ae hNative
  have hCoord (z : V) : coord (back z) = z := by
    change center+L (L.symm (z-center)) = z
    rw [L.apply_symm_apply]
    abel
  have hUOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart
  have hActualGram : ∀ᵐ z ∂cover,
      (affineCoverGram (CovariantSobolev.metricGram gc z.val) L).PosDef ∧
      (actualSignedTargetCrossBlock (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)
        (if 0 < ASDGeometry.orientationForm G (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1)).det ≠ 0 := by
    filter_upwards [hSign,ae_restrict_mem (hQ.isClosed.measurableSet.preimage measurable_subtype_coe)]
      with z he hz
    rw [he]
    exact hGram z.val hz
  apply same_original_target_and_normalized_tensor_have_the_given_flat_reference_row_almost_everywhere
    S hNu hGeom s L Q hQ.isClosed.measurableSet hQU hActualGram
    y Tn theta0 theta2 row h0 h2 hNativeCover
  filter_upwards [hSign,ae_restrict_mem (hQ.isClosed.measurableSet.preimage measurable_subtype_coe)]
    with z he hz
  have h := same_given_normalized_tensor_has_the_literal_signed_affine_reference_target
    S hGeom s B hB f theta Tn center L z
    (((original_orbifold_tensor_lift_smooth S.bundle C 1 b.val.val (b.property s)
      z.val z.property.1).contDiffAt (hUOpen.mem_nhds z.property.1)).differentiableAt (by simp))
    (((hf z.val z.property.1).contDiffAt (hUOpen.mem_nhds z.property.1)).differentiableAt (by simp))
    (fun v => by
      have h := hCoverRows z v
      rw [original_orbifold_tensor_lift_value] at h
      exact h)
    epsilon he
    (by
      change (g (back z.val)).PosDef
      simpa only [g,hCoord] using (hGram z.val hz).1)
    (by
      change (actualSignedTargetCrossBlock (g (back z.val)) epsilon).det ≠ 0
      simpa only [g,hCoord] using (hGram z.val hz).2)
  have hPoint :
      nativeFirstRows (preferredOrientationSign G (pc z))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis (Tn (pc z))) =
      WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0
            (actualTargetAffineScalar L (actualSignedTargetRestore (g (back z.val)) epsilon (row z.val)))),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (actualTargetAffineTwo L (actualSignedTargetRestore (g (back z.val)) epsilon (row z.val))))) := h
  have hg : g (back z.val) = affineCoverGram (CovariantSobolev.metricGram gc z.val) L := by
    change affineCoverGram (CovariantSobolev.metricGram gc (coord (back z.val))) L = _
    rw [hCoord]
  rw [hg] at hPoint
  change
    nativeFirstRows (preferredOrientationSign G (pc z))
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis (Tn (pc z))) =
    WithLp.toLp 2
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 0
          (actualTargetAffineScalar L (actualSignedTargetRestore
            (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)
            (if 0 < ASDGeometry.orientationForm G (pc z)
              (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
                (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) (row z.val)))),
       CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2
          (actualTargetAffineTwo L (actualSignedTargetRestore
            (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)
            (if 0 < ASDGeometry.orientationForm G (pc z)
              (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
                (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) (row z.val)))))
  rw [he]
  exact hPoint

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGivenReferenceCoreAffineRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualGivenReferenceCoreAffineRows.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualGivenReferenceCutoffCore.lean -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
open OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows
open OriginalASDMeasuredPRO002GivenAffineReferenceOperatorRows
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open OriginalASDMeasuredPRO002ActualGivenReferenceCoreAffineRows
open OriginalASDMeasuredPRO002ActualNativeCutoffCoverTensor

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGivenReferenceCutoffCore
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
local instance : NormedAddCommGroup CoverOneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ CoverOneTensor := ContinuousMultilinearMap.normedSpace

/-- On the caller's original cutoff core, its actual native reference row,
literal affine source field, and literal native target read give exactly the
same periodic output. The selected core, actual B/f, original IX/IY and all
retained cutoffs are supplied once and remain unchanged. -/
theorem same_given_reference_cutoff_core_has_its_actual_periodic_output
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let weight := S.weight
    let mu := S.measure
    let TY := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ weight →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (weight q)⁻¹) → (∀ q,0 < weight q) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P), (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY1 : Submodule ℝ TY)
      (hTY1 : (TY1 : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 mu ≃L[ℝ] TY1)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Lp (EuclideanSpace ℝ (Fin 12)) 2 mu,
        nativeRead (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace mu 1))
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (Pref : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 mu),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 weight 0 SX TY1
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (s : Completion.Surface disk) (center : V) (L : V ≃L[ℝ] V) (Q : Set V),
      IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : V),z ∈ Q → ASDAdjoint.deckCoordinates nu j z ∈ Q) →
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let coord := fun x : V => center+L x
      let back := fun x : V => L.symm (x-center)
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : V → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val
        S.nativeAdjoint B →
      ContDiffOn ℝ ∞ f U → GivenNormalizedNativeTensorRows S hGeom s B f →
    ∀ (epsilon : ℝ),
      (∀ᵐ z ∂cover,
        (if 0 < ASDGeometry.orientationForm G (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
      (∀ z ∈ Q,(affineCoverGram (CovariantSobolev.metricGram gc z) L).PosDef ∧
        (actualSignedTargetCrossBlock
          (affineCoverGram (CovariantSobolev.metricGram gc z) L) epsilon).det ≠ 0) →
    ∀ (b bchi : Core) (x : X), (IX x : ASDLinearization.SourceSpace mu 1) = jet bchi →
    ∀ (theta0 : V → ScalarTensor) (theta2 : V → TwoTensor),
      let y : TY := IY (Pref x)
      ((fun z : Z => (WithLp.ofLp y).1 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 z.val))) →
      ((fun z : Z => (WithLp.ofLp y).2 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 z.val))) →
      let theta := originalOrbifoldTensorLift S.bundle C 1 bchi.val.val (bchi.property s)
      let read := fun x : V => tensorBodyRead ((theta (coord x)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap))
      let phi := fun x : V => f (coord x)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let kappa := fun c d l : Fin 3 => basis.repr
        (originalModelCommutatorBilinear (basis (idx d)) (basis (idx l))) (idx c)
      let Gamma := fun (x : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
        basis.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
      let row := fun z : V =>
        (∑ j : Fin 4,signedPrincipal (g (back z)) epsilon j
          (fderiv ℝ read (back z) (e j))) +
        signedLowerCoefficient kappa g epsilon Gamma Aref phi (back z) (read (back z))
      ∀ (chi : P → ℝ) (ci : V → ℝ),
        ContDiffOn ℝ ∞ ci U →
        (∀ z : Z, ci z.val = chi (pc z)) →
        bchi.val.val = (fun q => chi q • b.val.val q) →
      let thetaBase := originalOrbifoldTensorLift S.bundle C 1 b.val.val (b.property s)
      let forward : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
        ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
      let field := fun x : V => forward
        (ci (coord x) • tensorBodyRead (thetaBase (coord x)))
      ∀ (eta : V → ℝ), tsupport eta ⊆ Q →
        (∀ x ∈ tsupport field, eta (coord x) = 1) →
        0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
        Measure.map coord (volume : Measure V) =
          ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
        Q ⊆ coord '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
      ∀ (Aper : Fin 4 → V → BodyValue →L[ℝ] BodyValue)
        (hAper : ∀ j,Continuous (Aper j))
        (Bper : V → BodyValue →L[ℝ] BodyValue) (hBper : Continuous Bper),
        ContDiff ℝ ∞ field → HasCompactSupport field →
        tsupport field ⊆ physicalOpenBox →
        (∀ x ∈ tsupport field,
          (∀ j,Aper j x = signedPrincipal (g x) epsilon j) ∧
          Bper x = signedLowerCoefficient kappa g epsilon Gamma Aref phi x) →
      ∀ (u : actualRieszFirstBodyGraph),
        ((fun z => actualRieszFirstBodyValue u z) =ᵐ[volume]
          fun z => field (physicalBoxRead z)) →
      ∀ (out : PeriodicBodyL2),
        ((fun x => out (physicalToTorus (back x))) =ᵐ[(volume : Measure V).restrict Q]
          fun x => eta x • (actualScalarTargetEncode (theta0 x) +
            actualAffineTwoTargetEncode L (theta2 x))) →
        (∀ᵐ z ∂(volume : Measure PeriodicBodyTorus), coord (physicalBoxRead z) ∉ Q →
          out z = 0) →
        actualPeriodicFirstBodyOperator Aper hAper Bper hBper u = out := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro weight mu TY Core jet nativeRead hWeight hInverse hPositive isR hRegular
    endRegion hOpen hRegion TY1 hTY1 IY targetFrame hTargetFrame SX X _ _ IX Pref hPref
    s center L Q hQ hQU hInv C U Z pc coord back gc g rho cover B f hB hf hGiven
    epsilon hSign hGram b bchi x hX theta0 theta2 y h0 h2 theta read phi e basis idx
    kappa Gamma Aref row chi ci hCi hCiPhysical hProduct thetaBase forward field
    eta hEtaQ hPlateau hJac hMap hBox Aper hAper Bper hBper hField hCompact hFieldBox
    hMatch u hZero out hOutRead hOutOutside
  have hRow := same_given_reference_core_and_native_target_reads_have_the_actual_affine_row
    S hNu hGeom hP hWeight hInverse hPositive isR hRegular endRegion hOpen hRegion
    TY1 hTY1 IY targetFrame hTargetFrame SX X IX Pref hPref s center L Q hQ hQU hInv
    B f hB hf hGiven epsilon hSign hGram bchi x hX theta0 theta2 h0 h2
  have hCutoff : EqOn theta (fun z => ci z • thetaBase z) U :=
    same_native_cutoff_tensor_has_its_literal_original_cover_lift S s 1 b.val.val
      bchi.val.val (b.property s) (bchi.property s) chi ci hCi hCiPhysical
      (fun q => congrFun hProduct q)
  have hUOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart
  have hCoord (z : V) : coord (back z) = z := by
    change center+L (L.symm (z-center)) = z
    rw [L.apply_symm_apply]
    abel
  apply same_supported_core_and_given_reference_target_are_one_periodic_output
    center L hJac hMap Q hQ hBox eta hEtaQ Aper hAper Bper hBper
    (fun j x => signedPrincipal (g x) epsilon j)
    (signedLowerCoefficient kappa g epsilon Gamma Aref phi)
    field hField hCompact hFieldBox hPlateau hMatch u hZero out _ hOutOutside
  filter_upwards [hOutRead,hRow,ae_restrict_mem hQ.isClosed.measurableSet]
    with z hout hrow hz
  have hGerm := same_affine_source_read_retains_the_cutoff_cover_germ
    center L U hUOpen thetaBase theta ci hCutoff (back z)
      (by change coord (back z) ∈ U; rw [hCoord]; exact hQU hz)
  have hValue : read (back z) = field (back z) := hGerm.1.eq_of_nhds
  have hDerivative : fderiv ℝ read (back z) = fderiv ℝ field (back z) := hGerm.2
  rw [hout,hrow]
  change eta z • ((∑ j : Fin 4,signedPrincipal (g (back z)) epsilon j
    (fderiv ℝ read (back z) (e j))) +
    signedLowerCoefficient kappa g epsilon Gamma Aref phi (back z) (read (back z))) = _
  rw [hDerivative,hValue]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGivenReferenceCutoffCore

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualGivenReferenceCutoffCore.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualRetainedAxisReferenceForward.lean -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
open OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows
open OriginalASDMeasuredPRO002GivenAffineReferenceOperatorRows
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open OriginalASDMeasuredPRO002ActualGivenReferenceCutoffCore

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisReferenceForward
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
local instance : NormedAddCommGroup CoverOneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ CoverOneTensor := ContinuousMultilinearMap.normedSpace

/-- The actual original core rows extend by the original core density to
exactly the same bounded source and target maps. The proof calls the given
native reference realizer on the supplied cutoff core; it does not assume
the desired intertwining or change the original SourceSet or its IX. -/
theorem same_original_body_source_and_target_reads_intertwine_the_reference
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let weight := S.weight
    let mu := S.measure
    let TY := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ weight →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (weight q)⁻¹) → (∀ q,0 < weight q) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P), (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY1 : Submodule ℝ TY)
      (hTY1 : (TY1 : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 mu ≃L[ℝ] TY1)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Lp (EuclideanSpace ℝ (Fin 12)) 2 mu,
        nativeRead (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace mu 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace mu 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (Pref : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 mu),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 weight 0 SX TY1
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (s : Completion.Surface disk) (center : V) (L : V ≃L[ℝ] V) (Q : Set V),
      IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : V),z ∈ Q → ASDAdjoint.deckCoordinates nu j z ∈ Q) →
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let coord := fun x : V => center+L x
      let back := fun x : V => L.symm (x-center)
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : V → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val
        S.nativeAdjoint B →
      ContDiffOn ℝ ∞ f U → GivenNormalizedNativeTensorRows S hGeom s B f →
    ∀ (epsilon : ℝ),
      (∀ᵐ z ∂cover,
        (if 0 < ASDGeometry.orientationForm G (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
      (∀ z ∈ Q,(affineCoverGram (CovariantSobolev.metricGram gc z) L).PosDef ∧
        (actualSignedTargetCrossBlock
          (affineCoverGram (CovariantSobolev.metricGram gc z) L) epsilon).det ≠ 0) →
    ∀ (chi : P → ℝ) (ci eta : V → ℝ),
      ContDiffOn ℝ ∞ ci U → (∀ z : Z,ci z.val = chi (pc z)) →
      tsupport ci ⊆ interior {z | eta z = 1} → tsupport eta ⊆ Q →
      0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
      Measure.map coord (volume : Measure V) =
        ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
      Q ⊆ coord '' {x : V | ∀ i : Fin 4,x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    ∀ (M : X →L[ℝ] X),
      (∀ (b : Core) (x : X),(IX x : ASDLinearization.SourceSpace mu 1) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (M x) : ASDLinearization.SourceSpace mu 1) = jet bchi) →
    ∀ (BS : X →L[ℝ] actualRieszFirstBodyGraph) (TA : TY1 →L[ℝ] PeriodicBodyL2)
      (theta0 : TY1 → V → ScalarTensor) (theta2 : TY1 → V → TwoTensor),
      (∀ y : TY1,((fun z : Z => (WithLp.ofLp y.val).1 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (theta0 y z.val)))) →
      (∀ y : TY1,((fun z : Z => (WithLp.ofLp y.val).2 0 (pc z)) =ᵐ[cover] fun z =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (theta2 y z.val)))) →
      (∀ y : TY1,(fun x => TA y (physicalToTorus (back x))) =ᵐ[(volume : Measure V).restrict Q]
        fun x => eta x • (actualScalarTargetEncode (theta0 y x) +
          actualAffineTwoTargetEncode L (theta2 y x))) →
      (∀ y : TY1,∀ᵐ z ∂(volume : Measure PeriodicBodyTorus),coord (physicalBoxRead z) ∉ Q →
        TA y z = 0) →
      let sourceCore := fun b : Core => IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)
      let forward : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
        ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
      let field := fun (b : Core) (x : V) => forward
        (ci (coord x) • tensorBodyRead
          (originalOrbifoldTensorLift S.bundle C 1 b.val.val (b.property s) (coord x)))
      let phi := fun x : V => f (coord x)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let kappa := fun c d l : Fin 3 => basis.repr
        (originalModelCommutatorBilinear (basis (idx d)) (basis (idx l))) (idx c)
      let Gamma := fun (x : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
        basis.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    ∀ (Kc : Set V),Kc ⊆ physicalOpenBox →
    ∀ (Aper : Fin 4 → V → BodyValue →L[ℝ] BodyValue)
      (hAper : ∀ j,Continuous (Aper j))
      (Bper : V → BodyValue →L[ℝ] BodyValue) (hBper : Continuous Bper),
      (∀ x ∈ Kc,(∀ j,Aper j x = signedPrincipal (g x) epsilon j) ∧
        Bper x = signedLowerCoefficient kappa g epsilon Gamma Aref phi x) →
      (∀ b : Core,ContDiff ℝ ∞ (field b) ∧ HasCompactSupport (field b) ∧
        tsupport (field b) ⊆ Kc ∧
        ((fun z => actualRieszFirstBodyValue (BS (sourceCore b)) z) =ᵐ[volume]
          fun z => field b (physicalBoxRead z))) →
      (actualPeriodicFirstBodyOperator Aper hAper Bper hBper).comp BS =
        TA.comp (IY.toContinuousLinearMap.comp (Pref.comp M)) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro weight mu TY Core jet nativeRead hWeight hInverse hPositive isR hRegular
    endRegion hOpen hRegion TY1 hTY1 IY targetFrame hTargetFrame SX hSX X _ _ IX Pref hPref
    s center L Q hQ hQU hInv C U Z pc coord back gc g rho cover B f hB hf hGiven
    epsilon hSign hGram chi ci eta hCi hCiPhysical hPlateau hEtaQ hJac hMap hBox
    M hM BS TA theta0 theta2 hRead0 hRead2 hRead hOutside sourceCore forward field
    phi e basis idx kappa Gamma Aref Kc hKcBox Aper hAper Bper hBper hMatch hSource
  have hd : DenseRange sourceCore := IX.symm.surjective.denseRange.comp
    (actual_original_core_in_source_submodule_denseRange S 1 SX hSX) IX.symm.continuous
  have hCore (b : Core) : actualPeriodicFirstBodyOperator Aper hAper Bper hBper
      (BS (sourceCore b)) = TA (IY (Pref (M (sourceCore b)))) := by
    have hX : (IX (sourceCore b) : ASDLinearization.SourceSpace mu 1) = jet b := by
      change (IX (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) :
        ASDLinearization.SourceSpace mu 1) = _
      rw [IX.apply_symm_apply]
      exact actual_original_core_in_source_submodule_value S 1 SX hSX b
    obtain ⟨bchi,hProduct,hMX⟩ := hM b (sourceCore b) hX
    have hFieldPlateau (x : V) (hx : x ∈ tsupport (field b)) : eta (coord x) = 1 := by
      have hField : field b = fun y : V => (ci ∘ coord) y • forward
          (tensorBodyRead (originalOrbifoldTensorLift S.bundle C 1 b.val.val
            (b.property s) (coord y))) := by
        funext y
        exact map_smul forward (ci (coord y)) _
      have hs : tsupport (field b) ⊆ tsupport (ci ∘ coord) := by
        rw [hField]
        exact tsupport_smul_subset_left _ _
      have hz : coord x ∈ tsupport ci :=
        tsupport_comp_subset_preimage ci (continuous_const.add L.continuous) (hs hx)
      exact show coord x ∈ {z : V | eta z = 1} from interior_subset (hPlateau hz)
    exact same_given_reference_cutoff_core_has_its_actual_periodic_output
      S hNu hGeom hP hWeight hInverse hPositive isR hRegular endRegion hOpen hRegion
      TY1 hTY1 IY targetFrame hTargetFrame SX X IX Pref hPref s center L Q hQ hQU hInv
      B f hB hf hGiven epsilon hSign hGram b bchi (M (sourceCore b)) hMX
      (theta0 (IY (Pref (M (sourceCore b))))) (theta2 (IY (Pref (M (sourceCore b)))))
      (hRead0 _) (hRead2 _) chi ci hCi hCiPhysical hProduct eta hEtaQ hFieldPlateau
      hJac hMap hBox Aper hAper Bper hBper (hSource b).1 (hSource b).2.1
      ((hSource b).2.2.1.trans hKcBox)
      (fun x hx => hMatch x ((hSource b).2.2.1 hx))
      (BS (sourceCore b)) (hSource b).2.2.2 (TA (IY (Pref (M (sourceCore b)))))
      (hRead _) (hOutside _)
  apply ContinuousLinearMap.ext
  exact congrFun (hd.equalizer
    ((actualPeriodicFirstBodyOperator Aper hAper Bper hBper).comp BS).continuous
    (TA.comp (IY.toContinuousLinearMap.comp (Pref.comp M))).continuous (funext hCore))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisReferenceForward

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualRetainedAxisReferenceForward.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualRetainedAxisCompactLeftBound.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open OriginalASDMeasuredPRO002ActualRetainedAxisPacket
open OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
open OriginalASDMeasuredPRO002ActualAxisTensorL2Return
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002ActualAxisSourceCoreSpecifications
open OriginalASDMeasuredPRO002ActualRetainedAxisReferenceForward
open OriginalASDMeasuredPRO002ActualNormalizedCoverFirstTensor
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
open OriginalASDMeasuredPRO002ActualNormalizedCoverNullSets
open Pro002V004.OriginalSignedNativeCompactLeftBound
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisCompactLeftBound
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4

/-- One delta is chosen from the original retained signed packet before any
finite atlas is selected. Every actual axis atom of that same delta has the
common compact Hilbert left bound. The proof uses its original S and frame,
its retained L, ci and eta, the same reference B/f in both the periodic
coefficients and the native reference row, and the supplied original cutoff
and sharp commutator. No inverse of an unrelated frame is used. -/
theorem same_retained_axis_atoms_have_the_original_compact_Hilbert_left_bound :
    ∃ delta > (0 : ℝ), delta < 1 / 16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hNu : 0 < nu) (hGeom : S.GeometryConditions)
      (hP : Nonempty (ASDGeometry.Complement S.completion)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹) →
    (∀ q,0 < S.weight q) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P), (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (TY : Submodule ℝ YT)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (Pref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (chi : P → ℝ),ActualAxisCutoffOnRetainedCell S delta chi →
    ∀ (M : X →L[ℝ] X) (MY Dcut : H →L[ℝ] H) (Jsharp : X →L[ℝ] H),
      (∀ x : X,(fun q => (IX (M x) : XT) 0 q) =ᵐ[mu]
        fun q => chi q • (IX x : XT) 0 q) →
      (∀ (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (M x) : XT) = jet bchi) →
      IsCompactOperator Jsharp →
      Pref.comp M = MY.comp Pref + Dcut.comp Jsharp →
      SameOrdinaryCutoffHilbertLeftBounds Pref Pref M := by
  classical
  obtain ⟨delta,hDelta,hDelta16,hPacket⟩ :=
    same_retained_axis_cell_preserves_its_physical_support_and_signed_parametrices.{u}
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro K disk nu omega S hFrame hNu hGeom hP G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu H XT YT Core jet nativeRead hWeight hInverse hPositive isR hRegular
    endRegion hOpen hRegion SX hSX TY hTY X _ _ IX IY targetFrame hTargetFrame
    Pref hPref chi hAxis M MY Dcut Jsharp hMZero hMCore hJsharp hCommutator
  obtain ⟨s,L,radius,Vsmall,ci,eta,hRadius,hQU,hCenter,hDeckQ,hJac,hMap,
      hKc,hKcV,hVOpen,hVUBox,hCi,hCiCompact,hCiBall,hCiKc,hCiPhysical,
      hChiSupport,hDeckCi,hEta,hEtaCompact,hEta01,hEtaBall,hEtaKc,hPlateau,
      hDeckEta,hGSmooth,hGPos,hGSmall,epsilon,hSign,hOrientation,hCross,hCoeffs⟩ :=
    hPacket S hGeom chi hAxis
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G nu C.chart
  let center := C.chart.chart.symm (Completion.surfaceMap disk s)
  let coord := fun x : V => center+L x
  let back := fun x : V => L.symm (x-center)
  let Q := Metric.closedBall center radius
  let Kc := back '' Q
  let Uhat := coord ⁻¹' U
  let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
  let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
  have hQ : IsCompact Q := isCompact_closedBall center radius
  have hVBox : Vsmall ⊆ physicalOpenBox :=
    fun x hx => (hVUBox (subset_closure hx)).2
  have hVSub : Vsmall ⊆ Uhat := fun x hx => (hVUBox (subset_closure hx)).1
  have hCiQ : tsupport ci ⊆ Q := hCiBall.trans Metric.ball_subset_closedBall
  have hEtaQ : tsupport eta ⊆ Q := hEtaBall.trans Metric.ball_subset_closedBall
  have hInv (j : ℤ) (z : V) (hz : z ∈ Q) : ASDAdjoint.deckCoordinates nu j z ∈ Q :=
    hDeckQ j hz
  have hBox : Q ⊆ coord ''
      {x : V | ∀ i : Fin 4,x.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro z hz
    refine ⟨back z,?_,?_⟩
    · intro i
      have h := hVBox (hKcV ⟨z,hz,rfl⟩) i
      exact ⟨h.1,h.2.le⟩
    · change center+L (L.symm (z-center)) = z
      rw [L.apply_symm_apply]
      abel
  obtain ⟨B,f,hB,hf,hfPositive,hfValue,hfDeck,hGiven⟩ :=
    same_original_reference_and_weight_give_the_literal_normalized_cover_first_tensor
      S hGeom hP isR hRegular hWeight hInverse hPositive s
  obtain ⟨Aper,Bper,hAper,hBper,hPeriodic,hMatch,hSmall,_hRiesz⟩ :=
    hCoeffs B f hB hf hfPositive hfValue
  obtain ⟨Gamma,hFinite,coordS,Rho,hActual,hIntegers,hAction,
      J0,Ds,periodize,read,BS,J,Rnative,transfer,hCompactJ0,hWeak,hPeriod,hSlots,
      hZero,hBack,hRead,hSource,hJ,hOutside,hNative,hTransfer,hRoundtrip⟩ :=
    actual_measured_retained_axis_cell_supplies_its_same_native_source_maps.{u,v}
      S hFrame hGeom hP s L radius hRadius Vsmall hQU hVOpen hVBox hKcV
      ci eta chi hCi hEta hCiQ hEtaQ hPlateau hDeckCi hCiPhysical hChiSupport
      SX hSX X IX M hMZero
  obtain ⟨GammaTarget,hFiniteTarget,hActualTarget,hIntegersTarget,hRanks⟩ :=
    actual_frames_return_the_same_affine_tensor_L2_rows_to_the_native_space
      S hFrame hGeom hP s
  letI : Fintype GammaTarget := hFiniteTarget
  obtain ⟨coord0,lift0,hCoord0,hLift0,hReturn0⟩ := hRanks 0
  obtain ⟨coord2,lift2,hCoord2,hLift2,hReturn2⟩ := hRanks 2
  obtain ⟨Jt0,Jt2,TA,hRead0,hRead2,hTargetRead,hTargetOutside⟩ :=
    same_original_target_has_its_actual_affine_periodic_cutoff_read
      S hGeom hP TY hTY s center L hJac hMap Q hQ hQU hInv hBox
      eta hEta hEtaQ coord0 coord2
  let theta0 := fun y : TY => fun z : V => coord0.symm (Jt0 y z)
  let theta2 := fun y : TY => fun z : V => coord2.symm (Jt2 y z)
  have hSingleSource :=
    same_given_affine_source_maps_keep_their_literal_original_core_values
      S hGeom hP s center L Q Vsmall hKcV ci SX hSX X IX
      J0 BS periodize hPeriod hZero
      (fun c => ⟨(hSource c).1,(hSource c).2.1,(hSource c).2.2.1,
        (hSource c).2.2.2.1⟩)
  let Z := ASDAdjoint.OffAxisSource (G := G) nu C.chart
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let cover := (Measure.comap (Subtype.val : Z → V)
    ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
      (Subtype.val ⁻¹' Q)
  have hOrientationAE : ∀ᵐ z ∂cover,
      (if 0 < ASDGeometry.orientationForm G (ASDAdjoint.coverPoint nu C.chart z)
        (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
          (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon := by
    filter_upwards [same_actual_normalized_closed_ball_cover_is_almost_everywhere_in_its_open_ball
      S s center radius] with z hz
    exact hOrientation z hz
  have hGram (z : V) (hz : z ∈ Q) :
      (affineCoverGram (CovariantSobolev.metricGram gc z) L).PosDef ∧
        (OriginalASDMeasuredPRO002SignedTargetCoordinates.actualSignedTargetCrossBlock
          (affineCoverGram (CovariantSobolev.metricGram gc z) L) epsilon).det ≠ 0 := by
    have hb : back z ∈ Vsmall := hKcV ⟨z,hz,rfl⟩
    have hCoord : coord (back z) = z := by
      change center+L (L.symm (z-center)) = z
      rw [L.apply_symm_apply]
      abel
    have hg := hGPos (back z) (hVSub hb)
    have hc := hCross (back z) hb
    change (affineCoverGram (CovariantSobolev.metricGram gc (coord (back z))) L).PosDef at hg
    change (OriginalASDMeasuredPRO002SignedTargetCoordinates.actualSignedTargetCrossBlock
      (affineCoverGram (CovariantSobolev.metricGram gc (coord (back z))) L) epsilon).det ≠ 0 at hc
    rw [hCoord] at hg hc
    exact ⟨hg,hc⟩
  have hReference := same_original_body_source_and_target_reads_intertwine_the_reference
    S hNu hGeom hP hWeight hInverse hPositive isR hRegular endRegion hOpen hRegion
    TY hTY IY targetFrame hTargetFrame SX hSX X IX Pref hPref
    s center L Q hQ hQU hInv B f hB hf hGiven epsilon hOrientationAE hGram
    chi ci eta hCi.contDiffOn hCiPhysical hPlateau hEtaQ hJac hMap hBox
    M hMCore BS TA theta0 theta2 hRead0 hRead2 hTargetRead hTargetOutside
    Kc (hKcV.trans hVBox) Aper (fun j => (hAper j).continuous) Bper hBper.continuous
    hMatch hSingleSource
  let ret := transfer.comp Rnative
  let target := TA.comp IY.toContinuousLinearMap
  have hRoundtrip' : ret.comp BS = M := by
    simpa only [ret,ContinuousLinearMap.comp_assoc] using hRoundtrip
  have hReference' :
      (actualPeriodicFirstBodyOperator Aper (fun j => (hAper j).continuous)
        Bper hBper.continuous).comp BS = target.comp (Pref.comp M) := by
    simpa only [target,ContinuousLinearMap.comp_assoc] using hReference
  exact same_signed_native_maps_supply_the_original_compact_left_bound
    Pref M BS ret target MY Dcut Jsharp hJsharp epsilon hSign
    Aper hAper Bper hBper.continuous hSmall hRoundtrip' hReference' hCommutator

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisCompactLeftBound

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualRetainedAxisCompactLeftBound.lean -/
