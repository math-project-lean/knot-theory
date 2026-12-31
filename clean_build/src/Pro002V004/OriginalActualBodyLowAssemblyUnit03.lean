import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRefinedNativeCutoffAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseNaturalityAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseCoreAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualCompactLocalCorrectionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceForwardAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativePacketRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeSolutionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceBodyCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import Pro002V004.OriginalActualCutoffLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
import Pro002V004.OriginalGivenNativeBodyAndHigherTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.OriginalRetainedBodyCompactReferenceEstimate
import Pro002V004.OriginalActualBodyLowAssemblyUnit02

-- Resolve original declarations across the separately scoped source units.
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition

/- Preserved exact proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseAssembly -/
section ActualBodyLowUnit3
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

open scoped Matrix Matrix.Norms.Elementwise

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNativeReferenceReverseRows.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeReferenceReverseRows
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The two original target rows are faithful on the same saturated cover
and its physical complement. Both arguments remain in the original target
submodule; no new target frame or alternate realization is selected. -/
theorem same_original_native_target_is_determined_by_its_literal_cover_and_complement_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (s : Completion.Surface disk) (Q : Set (Model 4)),
      IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (x : Model 4),x ∈ Q → ASDAdjoint.deckCoordinates nu j x ∈ Q) →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let phi := ASDGeometry.uniformizingMap S.completion nu C.chart
      let Phys : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → Model 4)
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let read := fun (y : TY) (q : ASDGeometry.Complement S.completion) => WithLp.toLp 2
        ((WithLp.ofLp y.val).1 0 q,(WithLp.ofLp y.val).2 0 q)
    ∀ (a b : TY),
      ((fun z : Z => read a (pc z)) =ᵐ[cover] fun z => read b (pc z)) →
      (∀ᵐ q ∂S.measure,q ∉ Phys → read a q = read b q) → a = b := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY s Q hQ hQU hInv C Z pc phi Phys rho cover read a b hInside hOutside
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  have hZero : (WithLp.ofLp a.val).1 0 = (WithLp.ofLp b.val).1 0 := by
    apply same_original_zero_reads_on_saturated_cover_and_complement_are_equal
      S hGeom hP s Q hQ hQU hSat 0
    · exact hInside.mono fun z hz => congrArg (fun w => (WithLp.ofLp w).1) hz
    · exact hOutside.mono fun q hq h => congrArg (fun w => (WithLp.ofLp w).1) (hq h)
  have hTwo : (WithLp.ofLp a.val).2 0 = (WithLp.ofLp b.val).2 0 := by
    apply same_original_zero_reads_on_saturated_cover_and_complement_are_equal
      S hGeom hP s Q hQ hQU hSat 2
    · exact hInside.mono fun z hz => congrArg (fun w => (WithLp.ofLp w).2) hz
    · exact hOutside.mono fun q hq h => congrArg (fun w => (WithLp.ofLp w).2) (hq h)
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply (WithLp.equiv 2 _).injective
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hBound := i.isLt
      change i.val < 1 at hBound
      omega
    subst i
    exact hZero
  · apply (WithLp.equiv 2 _).injective
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hBound := i.isLt
      change i.val < 1 at hBound
      omega
    subst i
    exact hTwo


/-- Literal native cutoff rows on the original Fourier cores determine
the same bounded reverse map. The unchanged native target and original
Fourier graph provide the two faithfulness and density steps. -/
theorem same_original_fourier_native_cutoff_rows_extend_to_the_same_bounded_reverse
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel _
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)) (IY : Y ≃L[ℝ] TY)
      (s : Completion.Surface disk) (Q : Set (Model 4)),
      IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (x : Model 4),x ∈ Q → ASDAdjoint.deckCoordinates nu j x ∈ Q) →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let phi := ASDGeometry.uniformizingMap S.completion nu C.chart
      let Phys : Set P := Subtype.val ⁻¹' (phi '' Q)
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → Model 4)
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let read := fun (y : TY) (q : P) => WithLp.toLp 2
        ((WithLp.ofLp y.val).1 0 q,(WithLp.ofLp y.val).2 0 q)
    ∀ (chi : P → ℝ) (ci : Model 4 → ℝ),
      (∀ z : Z,ci z.val = chi (pc z)) →
      (∀ q : P,q ∉ Phys → chi q = 0) →
    ∀ (MY : Y →L[ℝ] Y),
      (∀ y : Y,(fun q => read (IY (MY y)) q) =ᵐ[S.measure]
        fun q => chi q • read (IY y) q) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Pref : X →L[ℝ] Y) (R : actualRieszFirstBodyGraph →L[ℝ] X)
      (N : PeriodicBodyL2 →L[ℝ] Y)
      (Pper : actualRieszFirstBodyGraph →L[ℝ] PeriodicBodyL2),
      (∀ c : BodyDenseCoefficients,
        ((fun z : Z => ci z.val • read (IY (Pref (R (actualBodyFourierCoefficients c)))) (pc z))
          =ᵐ[cover] fun z => ci z.val •
            read (IY (N (Pper (actualBodyFourierCoefficients c)))) (pc z))) →
      MY.comp (Pref.comp R) = (MY.comp N).comp Pper := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro Y TY IY s Q hQ hQU hInv C Z pc phi Phys rho cover read
    chi ci hCi hOutside MY hMY X _ _ Pref R N Pper hDenseRows
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_hMap,hCover,_hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hCore (c : BodyDenseCoefficients) :
      MY (Pref (R (actualBodyFourierCoefficients c))) =
        MY (N (Pper (actualBodyFourierCoefficients c))) := by
    apply IY.injective
    apply same_original_native_target_is_determined_by_its_literal_cover_and_complement_rows
      S hGeom hP TY s Q hQ hQU hInv
    · filter_upwards [hCover.ae (hMY (Pref (R (actualBodyFourierCoefficients c)))),
        hCover.ae (hMY (N (Pper (actualBodyFourierCoefficients c)))),hDenseRows c]
        with z hl hr he
      change ci z.val • read (IY (Pref (R (actualBodyFourierCoefficients c)))) (pc z) =
        ci z.val • read (IY (N (Pper (actualBodyFourierCoefficients c)))) (pc z) at he
      rw [hCi z] at he
      exact hl.trans (he.trans hr.symm)
    · filter_upwards [hMY (Pref (R (actualBodyFourierCoefficients c))),
        hMY (N (Pper (actualBodyFourierCoefficients c)))] with q hl hr
      intro hq
      change read (IY (MY (Pref (R (actualBodyFourierCoefficients c))))) q =
        read (IY (MY (N (Pper (actualBodyFourierCoefficients c))))) q
      rw [hl,hr,hOutside q hq,zero_smul,zero_smul]
  apply ContinuousLinearMap.ext
  exact congrFun (same_actual_body_fourier_coefficients_are_dense.equalizer
    (MY.comp (Pref.comp R)).continuous ((MY.comp N).comp Pper).continuous (funext hCore))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeReferenceReverseRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNativeReferenceReverseRows.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualReferencePointIntertwining.lean -/
section
noncomputable section
open Set Function Filter Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
open OriginalASDMeasuredPRO002ActualNormalizedReferencePlateau
open OriginalASDMeasuredPRO002ActualNativeDeckProjection
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open OriginalASDMeasuredPRO002ActualNormalizedReferenceNativeAverage
open OriginalASDMeasuredPRO002ActualTargetNativePointAverage

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferencePointIntertwining
universe u
abbrev V := Model 4
abbrev Tensor (p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
abbrev Coordinates (p : ℕ) := EuclideanSpace ℝ
  (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
local instance (p : ℕ) : NormedAddCommGroup (Tensor p) := ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (Tensor p) := ContinuousMultilinearMap.normedSpace

/-- The actual normalized full reference tensor and the actual scalar/two
return have the same point row on the original retained plateau. The proof
uses the same B/f, both original finite tensor actions, and the actual point
projection of the given smooth field. -/
theorem same_actual_normalized_reference_and_target_return_intertwine_on_the_original_plateau
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : V → ℝ),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma,∃ j : ℤ,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
    ∀ (hMaps : ∀ h : Gamma,MapsTo (h.val.1.symm : V → V) Z Z)
      (coord0 : Tensor 0 ≃L[ℝ] Coordinates 0)
      (coord1 : Tensor 1 ≃L[ℝ] Coordinates 1) (coord2 : Tensor 2 ≃L[ℝ] Coordinates 2)
      (R0 : Gamma →* (Coordinates 0 ≃ₗᵢ[ℝ] Coordinates 0))
      (R1 : Gamma →* (Coordinates 1 ≃ₗᵢ[ℝ] Coordinates 1))
      (R2 : Gamma →* (Coordinates 2 ≃ₗᵢ[ℝ] Coordinates 2)),
      (∀ (h : Gamma) (T : Tensor 0),R0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : Tensor 2),R2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      let Op := actualNormalizedCoverTensorOperator S hGeom s 1 B f
      let Pcoord := fun (c : V → Coordinates 1) (z : V) => coord2
        (Op (fun y => coord1.symm (c y)) z)
      let point := fun (z : Z) (theta : Tensor 2) =>
        nativeFirstRows (preferredOrientationSign S.completion (pc z))
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 theta))
      let pointTarget := fun (z : Z) (theta0 : Tensor 0) (theta2 : Tensor 2) => WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 theta0),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 theta2))
    ∀ (chi eta : V → ℝ),ContDiff ℝ ∞ eta →
      tsupport chi ⊆ interior {z | eta z = 1} →
      (∀ (h : Gamma) (z : V),chi (D h z) = chi z) →
      (∀ (c : V → Coordinates 1),ContDiff ℝ ∞ c →
        ∀ (h : Gamma) (z : V),z ∈ Z →
          Pcoord (fun y => R1 h (c ((D h).symm y))) z =
            R2 h (Pcoord c ((D h).symm z))) →
    ∀ (c : V → Coordinates 1),ContDiff ℝ ∞ c →
    ∀ (theta0 : V → Tensor 0) (theta2 : V → Tensor 2),
      (∀ z : Z,chi z.val ≠ 0 →
        point z (Op (fun y => coord1.symm (c y)) z.val) =
          pointTarget z (theta0 z.val) (theta2 z.val)) →
    ∀ z : Z,
      chi z.val • point z (Op (fun y => coord1.symm
        ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
          R1 h (eta ((D h).symm y) • c ((D h).symm y)))) z.val) =
        chi z.val • pointTarget z
          (coord0.symm ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
            R0 h (eta ((D h).symm z.val) • coord0 (theta0 ((D h).symm z.val)))))
          (coord2.symm ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
            R2 h (eta ((D h).symm z.val) • coord2 (theta2 ((D h).symm z.val))))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s B f C Z pc Gamma _ hActual hMaps coord0 coord1 coord2 R0 R1 R2
    hAction0 hAction2 D Op Pcoord point pointTarget chi eta hEta hPlateau hChi
    hNatural c hc theta0 theta2 hPoint z
  let before := fun h : Gamma => (⟨h.val.1.symm z.val,hMaps h z.property⟩ : Z)
  have hNative := same_actual_plateau_reference_average_has_the_original_native_first_rows
    S hGeom s B f Gamma hActual hMaps coord1 coord2 R1 R2 hAction2
    chi eta hEta hPlateau hChi hNatural c hc z
  have hTarget := same_actual_plateau_keeps_the_returned_native_target_average
    S hGeom s Gamma hActual hMaps coord0 coord2 R0 R2 hAction0 hAction2
    chi eta hPlateau hChi (fun x => coord0 (theta0 x)) (fun x => coord2 (theta2 x)) z
  have hTargetRow :
      chi z.val • pointTarget z
          (coord0.symm ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
            R0 h (eta ((D h).symm z.val) • coord0 (theta0 ((D h).symm z.val)))))
          (coord2.symm ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
            R2 h (eta ((D h).symm z.val) • coord2 (theta2 ((D h).symm z.val))))) =
        chi z.val • ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
          pointTarget (before h) (theta0 (before h).val) (theta2 (before h).val)) := by
    apply hTarget.trans
    apply congrArg (chi z.val • ·)
    apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro h _
    change pointTarget (before h)
        (coord0.symm (coord0 (theta0 (before h).val)))
        (coord2.symm (coord2 (theta2 (before h).val))) =
      pointTarget (before h) (theta0 (before h).val) (theta2 (before h).val)
    rw [coord0.symm_apply_apply,coord2.symm_apply_apply]
  apply hNative.trans
  apply Eq.trans _ hTargetRow.symm
  by_cases hZero : chi z.val = 0
  · simp only [hZero,zero_smul]
  apply congrArg (chi z.val • ·)
  apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro h _
  apply hPoint (before h)
  have hValue := hChi h ((D h).symm z.val)
  rw [LinearIsometryEquiv.apply_symm_apply] at hValue
  exact hValue ▸ hZero

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferencePointIntertwining

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualReferencePointIntertwining.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAffineReferencePointAverage.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
open OriginalASDMeasuredPRO002ActualInverseAffineReferencePointRows
open OriginalASDMeasuredPRO002ActualReferencePointIntertwining
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineReferencePointAverage
universe u
abbrev V := Model 4
abbrev Tensor (p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
abbrev Coordinates (p : ℕ) := EuclideanSpace ℝ
  (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
local instance (p : ℕ) : NormedAddCommGroup (Tensor p) := ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (Tensor p) := ContinuousMultilinearMap.normedSpace

/-- The actual retained principal/lower coefficients and the same given
normalized B/f turn the original native reference average into the actual
signed target average. Naturality is proved from the original frame and
core data, rather than assumed for a replacement operator. -/
theorem same_actual_affine_test_has_the_original_native_reference_and_target_average
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : V → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val S.nativeAdjoint B →
      GivenNormalizedNativeTensorRows S hGeom s B f →
    ∀ (center : V) (L : V ≃L[ℝ] V) (epsilon : ℝ),
      let back := fun z : V => L.symm (z-center)
      let coord := fun x : V => center+L x
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let ga := fun x : V => g (coord x)
      let phi := fun x : V => f (coord x)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let kappa := fun c d l : Fin 3 => basis.repr
        (originalModelCommutatorBilinear (basis (idx d)) (basis (idx l))) (idx c)
      let GammaRef := fun (x : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
        basis.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    ∀ (chi eta : V → ℝ),ContDiff ℝ ∞ eta →
      tsupport chi ⊆ interior {z | eta z = 1} →
      (∀ z : Z,chi z.val ≠ 0 → DifferentiableAt ℝ f z.val) →
      (∀ z : Z,chi z.val ≠ 0 → (g z.val).PosDef) →
      (∀ z : Z,chi z.val ≠ 0 → (actualSignedTargetCrossBlock (g z.val) epsilon).det ≠ 0) →
      (∀ z : Z,chi z.val ≠ 0 →
        (if 0 < ASDGeometry.orientationForm S.completion (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z (L (e i))) then (1 : ℝ) else -1) = epsilon) →
    ∀ (Aper : Fin 4 → V → BodyValue →L[ℝ] BodyValue)
      (Bper : V → BodyValue →L[ℝ] BodyValue),
      (∀ z : Z,chi z.val ≠ 0 →
        (∀ j,Aper j (back z.val) = signedPrincipal (ga (back z.val)) epsilon j) ∧
          Bper (back z.val) = signedLowerCoefficient kappa ga epsilon GammaRef Aref phi (back z.val)) →
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma,∃ j : ℤ,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
      (∀ j : ℤ,∃ h : Gamma,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
    ∀ (coord0 : Tensor 0 ≃L[ℝ] Coordinates 0)
      (coord1 : Tensor 1 ≃L[ℝ] Coordinates 1) (coord2 : Tensor 2 ≃L[ℝ] Coordinates 2)
      (R0 : Gamma →* (Coordinates 0 ≃ₗᵢ[ℝ] Coordinates 0))
      (R1 : Gamma →* (Coordinates 1 ≃ₗᵢ[ℝ] Coordinates 1))
      (R2 : Gamma →* (Coordinates 2 ≃ₗᵢ[ℝ] Coordinates 2)),
      (∀ (h : Gamma) (T : Tensor 0),R0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ => h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : Tensor 1),R1 h (coord1 T) = coord1
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ => h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : Tensor 2),R2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ => h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      (∀ (h : Gamma) (z : V),chi (D h z) = chi z) →
    ∀ (test : V → BodyValue),ContDiff ℝ ∞ test →
      let backward : BodyValue →L[ℝ] Tensor 1 :=
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
      let c := fun z : V => coord1 (backward (test (back z)))
      let averaged := fun z : V => coord1.symm
        (deckSmoothAverage D R1 (fun x => eta x • c x) z)
      let row := fun z : V => (∑ j : Fin 4,Aper j (back z)
        (fderiv ℝ test (back z) (e j))) + Bper (back z) (test (back z))
      let theta0 := fun z : V => actualTargetAffineScalar L
        (actualSignedTargetRestore (g z) epsilon (row z))
      let theta2 := fun z : V => actualTargetAffineTwo L
        (actualSignedTargetRestore (g z) epsilon (row z))
    ∀ z : Z,
      chi z.val • nativeFirstRows (preferredOrientationSign S.completion (pc z))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (actualNormalizedCoverTensorOperator S hGeom s 1 B f averaged z.val))) =
      chi z.val • WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0
            (coord0.symm (deckSmoothAverage D R0 (fun x => eta x • coord0 (theta0 x)) z.val))),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (coord2.symm (deckSmoothAverage D R2 (fun x => eta x • coord2 (theta2 x)) z.val)))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s C Z pc gc B f hB hGiven center L epsilon back coord g ga phi e basis idx kappa
    GammaRef Aref chi eta hEta hPlateau hf hPos hDet hSign Aper Bper hMatch
    Gamma _ hActual hIntegers coord0 coord1 coord2 R0 R1 R2 hAction0 hAction1 hAction2 D hChi
    test hTest backward c averaged row theta0 theta2 z
  have hMaps (h : Gamma) : MapsTo (h.val.1.symm : V → V) Z Z := by
    obtain ⟨j,hD,_⟩ := hActual h⁻¹
    intro x hx
    change h.val.1.symm x ∈ Z
    rw [show h.val.1.symm x = ASDAdjoint.deckCoordinates nu j x from hD x]
    refine ⟨C.deck_source j x hx.1,?_⟩
    rw [C.deck_base j x hx.1]
    exact hx.2
  have hNatural := same_given_normalized_native_rows_are_deck_natural
    S hFrame hGeom s B f hGiven Gamma hActual hIntegers coord1 coord2 R1 R2 hAction1 hAction2
  have hBack : ContDiff ℝ ∞ back := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hc : ContDiff ℝ ∞ c := coord1.contDiff.comp (backward.contDiff.comp (hTest.comp hBack))
  have hCoordBack (w : V) : coord (back w) = w := by
    change center+L (L.symm (w-center)) = w
    rw [L.apply_symm_apply,add_sub_cancel]
  apply same_actual_normalized_reference_and_target_return_intertwine_on_the_original_plateau
    S hGeom s B f Gamma hActual hMaps coord0 coord1 coord2 R0 R1 R2 hAction0 hAction2
      chi eta hEta hPlateau hChi ?_ c hc theta0 theta2 ?_ z
  · intro a ha h x hx
    exact hNatural a ha h ⟨x,hx⟩
  · intro w hw
    have hGram : ga (back w.val) = g w.val := by
      change g (coord (back w.val)) = g w.val
      rw [hCoordBack]
    have hPos' : (ga (back w.val)).PosDef :=
      hGram.symm ▸ hPos w hw
    have hDet' : (actualSignedTargetCrossBlock (ga (back w.val)) epsilon).det ≠ 0 :=
      hGram.symm ▸ hDet w hw
    have h := same_actual_inverse_affine_test_has_its_literal_normalized_reference_point
      S hGeom s B hB f center L test hTest epsilon Aper Bper w (hf w hw)
        (hMatch w hw).1 (hMatch w hw).2 (hSign w hw)
        hPos' hDet'
    change nativeFirstRows (preferredOrientationSign S.completion (pc w))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc w) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s w 2
            (actualNormalizedCoverTensorOperator S hGeom s 1 B f
              (fun y : V => backward (test (back y))) w.val))) =
      WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc w) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s w 0
            (actualTargetAffineScalar L (actualSignedTargetRestore (ga (back w.val))
              epsilon (row w.val)))),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc w) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s w 2
            (actualTargetAffineTwo L (actualSignedTargetRestore (ga (back w.val))
              epsilon (row w.val))))) at h
    rw [hGram] at h
    have hInverse : (fun y : V => coord1.symm (c y)) =
        (fun y : V => backward (test (back y))) := by
      funext y
      exact coord1.symm_apply_apply (backward (test (back y)))
    change nativeFirstRows (preferredOrientationSign S.completion (pc w))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc w) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s w 2
            (actualNormalizedCoverTensorOperator S hGeom s 1 B f
              (fun y : V => coord1.symm (c y)) w.val))) =
      WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc w) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s w 0 (theta0 w.val)),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc w) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s w 2 (theta2 w.val)))
    rw [hInverse]
    exact h

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineReferencePointAverage

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAffineReferencePointAverage.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualRetainedAxisReferenceReverse.lean -/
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
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
open OriginalASDMeasuredPRO002ActualAxisReturnedFourierCores
open OriginalASDMeasuredPRO002ActualGivenReferenceReturnCore
open OriginalASDMeasuredPRO002ActualFourierTargetNativeRows
open OriginalASDMeasuredPRO002ActualAffineReferencePointAverage
open OriginalASDMeasuredPRO002ActualNativeReferenceReverseRows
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisReferenceReverse
universe u v
abbrev V := Model 4
abbrev Tensor (p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
abbrev Coordinates (p : ℕ) := EuclideanSpace ℝ
  (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
local instance (p : ℕ) : NormedAddCommGroup (Tensor p) := ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (Tensor p) := ContinuousMultilinearMap.normedSpace
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The same actual source return and target return intertwine the given
original reference operator on the original inner cutoff. Original Fourier
cores are first returned to their literal original native cores; actual
normalized tensor naturality, signed rows, finite averages and native target
faithfulness then prove the identity, before the original Fourier density
extends it to every local graph vector. -/
theorem same_actual_axis_native_source_and_target_returns_intertwine_the_original_reference
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let weight := S.weight
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let TY0 := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let Native := originalNativeSobolevSubmodule S 1 1
    let nativeRead := fun (y : TY0) (q : P) => WithLp.toLp 2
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
    ∀ (TY : Submodule ℝ TY0),
      (TY : Set TY0) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1 →
    ∀ (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y,nativeRead (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace mu 1))
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (Pref : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (s : Completion.Surface disk) (center : V) (L : V ≃L[ℝ] V) (Q : Set V),
      IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (x : V),x ∈ Q → ASDAdjoint.deckCoordinates nu j x ∈ Q) →
      0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
      Measure.map (fun x : V => center+L x) (volume : Measure V) =
        ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
      Q ⊆ (fun x : V => center+L x) ''
        {x : V | ∀ i : Fin 4,x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let phiCover := ASDGeometry.uniformizingMap S.completion nu C.chart
      let Phys : Set P := Subtype.val ⁻¹' (phiCover '' Q)
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let coord := fun x : V => center+L x
      let back := fun z : V => L.symm (z-center)
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun z : V => affineCoverGram (CovariantSobolev.metricGram gc z) L
      let ga := fun x : V => g (coord x)
      let backward : BodyValue →L[ℝ] Tensor 1 :=
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : V → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val S.nativeAdjoint B →
      ContDiffOn ℝ ∞ f U → GivenNormalizedNativeTensorRows S hGeom s B f →
      let phi := fun x : V => f (coord x)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let kappa := fun c d l : Fin 3 => basis.repr
        (originalModelCommutatorBilinear (basis (idx d)) (basis (idx l))) (idx c)
      let GammaRef := fun (x : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
        basis.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    ∀ (epsilon : ℝ) (chi : P → ℝ) (ci eta : V → ℝ),
      (∀ z : Z,ci z.val = chi (pc z)) → (∀ q : P,q ∉ Phys → chi q = 0) →
      ContDiff ℝ ∞ eta → tsupport eta ⊆ Q →
      tsupport ci ⊆ interior {z | eta z = 1} →
      (∀ z ∈ Q,(g z).PosDef ∧ (actualSignedTargetCrossBlock (g z) epsilon).det ≠ 0) →
      (∀ z : Z,eta z.val ≠ 0 →
        (if 0 < ASDGeometry.orientationForm G (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z (L (e i))) then (1 : ℝ) else -1) = epsilon) →
    ∀ (Aper : Fin 4 → V → BodyValue →L[ℝ] BodyValue) (hAper : ∀ j,Continuous (Aper j))
      (Bper : V → BodyValue →L[ℝ] BodyValue) (hBper : Continuous Bper),
      (∀ x ∈ back '' Q,(∀ j,Aper j x = signedPrincipal (ga x) epsilon j) ∧
        Bper x = signedLowerCoefficient kappa ga epsilon GammaRef Aref phi x) →
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma,∃ j : ℤ,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
      (∀ j : ℤ,∃ h : Gamma,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      (∀ h : Gamma,MapsTo (D h : V → V) Q Q) →
      (∀ h : Gamma,MeasurePreserving ((D h).symm : V → V) flat flat) →
      (∀ (h : Gamma) (z : V),ci (D h z) = ci z) →
    ∀ (coord0 : Tensor 0 ≃L[ℝ] Coordinates 0)
      (coord1 : Tensor 1 ≃L[ℝ] Coordinates 1) (coord2 : Tensor 2 ≃L[ℝ] Coordinates 2)
      (Rho0 : Gamma →* (Coordinates 0 ≃ₗᵢ[ℝ] Coordinates 0))
      (Rho1 : Gamma →* (Coordinates 1 ≃ₗᵢ[ℝ] Coordinates 1))
      (Rho2 : Gamma →* (Coordinates 2 ≃ₗᵢ[ℝ] Coordinates 2)),
      (∀ (h : Gamma) (T : Tensor 0),Rho0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ => h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : Tensor 1),Rho1 h (coord1 T) = coord1
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ => h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : Tensor 2),Rho2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ => h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
    ∀ (J1 : actualRieszFirstBodyGraph →L[ℝ] Lp (Coordinates 1) 2 flat)
      (Rnative : actualRieszFirstBodyGraph →L[ℝ] Native)
      (R : actualRieszFirstBodyGraph →L[ℝ] X),
      (∀ u,(IX (R u) : ASDLinearization.SourceSpace mu 1) =
        (Rnative u : ASDDomains.JetSpace S.measure 1 1)) →
      (∀ u,(fun z => J1 u z) =ᵐ[flat] deckSmoothAverage D Rho1
        (fun z => eta z • coord1 (backward (actualRieszFirstBodyValue u (physicalToTorus (back z)))))) →
      (∀ u,∀ᵐ q ∂mu,q.val ∉ phiCover '' Q →
        (Rnative u : ASDDomains.JetSpace S.measure 1 1) 0 q = 0) →
      (∀ u,(fun z : Z => (Rnative u : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 1 (coord1.symm (J1 u z.val)))) →
      let matrix0 := fun z : V => eta z •
        ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
          (actualSignedTargetRestore (g z) epsilon))
      let matrix2 := fun z : V => eta z •
        ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
          (actualSignedTargetRestore (g z) epsilon))
    ∀ (J0 : PeriodicBodyL2 →L[ℝ] Lp (Coordinates 0) 2 flat)
      (J2 : PeriodicBodyL2 →L[ℝ] Lp (Coordinates 2) 2 flat)
      (R0 : PeriodicBodyL2 →L[ℝ] originalNativeSobolevSubmodule S 0 0)
      (R2 : PeriodicBodyL2 →L[ℝ] originalNativeSobolevSubmodule S 2 0)
      (N : PeriodicBodyL2 →L[ℝ] Y),
      (∀ u,(fun z => J0 u z) =ᵐ[flat]
        deckSmoothAverage D Rho0 (fun z => matrix0 z (u (physicalToTorus (back z))))) →
      (∀ u,(fun z => J2 u z) =ᵐ[flat]
        deckSmoothAverage D Rho2 (fun z => matrix2 z (u (physicalToTorus (back z))))) →
      (∀ u,(fun z : Z => (R0 u : ASDDomains.JetSpace S.measure 0 0) 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 u z.val)))) →
      (∀ u,(fun z : Z => (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 u z.val)))) →
      (∀ u,(fun q => nativeRead (IY (N u)) q) =ᵐ[mu] fun q => WithLp.toLp 2
        ((R0 u : ASDDomains.JetSpace S.measure 0 0) 0 q,
          (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 q)) →
    ∀ (MY : Y →L[ℝ] Y),
      (∀ y : Y,(fun q => nativeRead (IY (MY y)) q) =ᵐ[mu]
        fun q => chi q • nativeRead (IY y) q) →
      MY.comp (Pref.comp R) = (MY.comp N).comp (actualPeriodicFirstBodyOperator Aper hAper Bper hBper) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro mu weight Y TY0 Core jet Native nativeRead hWeight hWeightInverse hPositive
    isR hRegular endRegion hEndOpen hEndRegion TY hTY IY targetFrame hTargetFrame
    SX X _ _ IX Pref hPref s center L Q hQ hQU hInv hJac hMap hBox
    C U Z pc phiCover Phys flat rho cover coord back gc g ga backward B f hB hf hGiven
    phi e basis idx kappa GammaRef Aref epsilon chi ci eta hCi hChiOutside hEta hEtaQ hPlateau
    hGram hSign Aper hAper Bper hBper hMatch Gamma _ hActual hIntegers D hGroup hMP hCiDeck
    coord0 coord1 coord2 Rho0 Rho1 Rho2 hAction0 hAction1 hAction2
    J1 Rnative R hWhole hJ1 hSourceOutside hSourceNative matrix0 matrix2
    J0 J2 R0 R2 N hJ0 hJ2 hR0 hR2 hN MY hMY
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_hMapCover,hCover,_hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hEtaOne (z : Z) (hz : ci z.val ≠ 0) : eta z.val = 1 :=
    show z.val ∈ {w : V | eta w = 1} from
      interior_subset (hPlateau (subset_tsupport ci hz))
  have hEtaNonzero (z : Z) (hz : ci z.val ≠ 0) : eta z.val ≠ 0 := by rw [hEtaOne z hz]; norm_num
  have hCiQ (z : Z) (hz : ci z.val ≠ 0) : z.val ∈ Q :=
    hEtaQ (subset_tsupport _ (hEtaNonzero z hz))
  have hfAt (z : Z) (_hz : ci z.val ≠ 0) : DifferentiableAt ℝ f z.val :=
    (hf.differentiableOn (by simp) z.val z.property.1).differentiableAt
      ((ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart).mem_nhds z.property.1)
  apply same_original_fourier_native_cutoff_rows_extend_to_the_same_bounded_reverse
    S hGeom hP TY IY s Q hQ hQU hInv chi ci hCi hChiOutside MY hMY X Pref R N
      (actualPeriodicFirstBodyOperator Aper hAper Bper hBper)
  intro c
  let base := fun z : V => eta z • coord1 (backward (bodyDenseSmooth c (back z)))
  let theta := fun z : V => coord1.symm (deckSmoothAverage D Rho1 base z)
  obtain ⟨hTheta,hThetaQ,hThetaDeck,b,hTensor,hCore⟩ :=
    same_given_axis_return_keeps_its_literal_original_fourier_cores
      S hFrame hGeom hP s center L Q hQ hQU hInv hBox Gamma hIntegers hGroup hMP
      coord1 Rho1 hAction1 eta hEta hEtaQ J1 Rnative hJ1 hSourceOutside hSourceNative c
  have hJet : (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 1 b : ASDDomains.JetSpace S.measure 1 1) =
        (Rnative (actualBodyFourierCoefficients c) : ASDDomains.JetSpace S.measure 1 1) :=
    congrArg (fun y : Native => (y : ASDDomains.JetSpace S.measure 1 1)) hCore
  have hIX : (IX (R (actualBodyFourierCoefficients c)) : ASDLinearization.SourceSpace mu 1) = jet b :=
    (hWhole (actualBodyFourierCoefficients c)).trans hJet.symm
  obtain ⟨Tn,hOutput,hNormalized⟩ :=
    same_given_reference_return_core_has_the_literal_original_normalized_cover_operator
      S hGeom hWeight hWeightInverse hPositive isR hRegular endRegion hEndOpen hEndRegion
      TY hTY IY targetFrame hTargetFrame SX X IX Pref hPref s B f hGiven
      b (R (actualBodyFourierCoefficients c)) hIX theta hTheta.contDiffOn hThetaDeck hTensor
  have hTarget := same_original_target_return_reads_the_actual_fourier_operator_as_its_native_average
    S hGeom hP TY IY s center L Q hQ hQU hInv hJac hMap hBox Gamma D hMP
      coord0 coord2 Rho0 Rho2 epsilon eta J0 J2 R0 R2 N hJ0 hJ2 hR0 hR2 hN
      Aper hAper Bper hBper c
  have hPoint := same_actual_affine_test_has_the_original_native_reference_and_target_average
    S hFrame hGeom s B f hB hGiven center L epsilon ci eta hEta hPlateau hfAt
      (fun z hz => (hGram z.val (hCiQ z hz)).1)
      (fun z hz => (hGram z.val (hCiQ z hz)).2)
      (fun z hz => hSign z (hEtaNonzero z hz))
      Aper Bper (fun z hz => hMatch (back z.val) ⟨z.val,hCiQ z hz,rfl⟩)
      Gamma hActual hIntegers coord0 coord1 coord2 Rho0 Rho1 Rho2
      hAction0 hAction1 hAction2 hCiDeck (bodyDenseSmooth c) (bodyDenseSmooth_smooth c)
  filter_upwards [hCover.ae hOutput,hTarget] with z hp ht
  change nativeRead (IY (Pref (R (actualBodyFourierCoefficients c)))) (pc z) =
    nativeFirstRows (preferredOrientationSign S.completion (pc z))
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis (Tn (pc z))) at hp
  change ci z.val • nativeRead (IY (Pref (R (actualBodyFourierCoefficients c)))) (pc z) =
    ci z.val • nativeRead (IY (N (actualPeriodicFirstBodyOperator Aper hAper Bper hBper
      (actualBodyFourierCoefficients c)))) (pc z)
  rw [hp]
  have hn := hNormalized z
  rw [←hn]
  exact (hPoint z).trans (congrArg (ci z.val • ·) ht.symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisReferenceReverse

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualRetainedAxisReferenceReverse.lean -/
end ActualBodyLowUnit3

/- Preserved exact proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisFullPacket -/
section ActualBodyLowUnit4
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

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
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDMeasuredPRO002ActualFiniteDeckIdentity
open OriginalASDMeasuredPRO002ActualNormalizedReferenceNativeAverage
open OriginalASDMeasuredPRO002ActualAxisTargetFiber
open OriginalASDMeasuredPRO002ActualAffineTargetDeckRead
open OriginalASDMeasuredPRO002ActualAxisTargetProduct
open OriginalASDMeasuredPRO002ActualAxisTargetBothCompositions
open OriginalASDMeasuredPRO002ActualRetainedAxisReferenceReverse
open OriginalASDMeasuredPRO002SameSignedCorrectedBodyPacket
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisFullPacket
universe u v
open scoped Matrix.Norms.Elementwise
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4

/-- One original retained delta supplies the actual body packet for every
axis atom in that same atlas scale. The original native source, reference
B/f, finite deck group, signed periodic coefficients, target frame and both
cutoffs are retained throughout the actual map and inverse constructions.
The given compact connection/reference difference is inserted in the local
operator using its proven original cutoff locality. -/
theorem same_retained_axis_atoms_supply_the_actual_compact_gluing_packet :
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
      (∀ y : H,(fun q => nativeRead (IY (MY y)) q) =ᵐ[mu]
        fun q => chi q • nativeRead (IY y) q) →
    ∀ (Kref : X →L[ℝ] H),IsCompactOperator Kref → Kref.comp M = MY.comp Kref →
    ∃ (BS : X →L[ℝ] actualRieszFirstBodyGraph)
      (Rnative : actualRieszFirstBodyGraph →L[ℝ] originalNativeSobolevSubmodule S 1 1)
      (R : actualRieszFirstBodyGraph →L[ℝ] X)
      (T : H →L[ℝ] PeriodicBodyL2) (N : PeriodicBodyL2 →L[ℝ] H)
      (Pper : actualRieszFirstBodyGraph →L[ℝ] PeriodicBodyL2)
      (Ai Bi : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
      let correction := T.comp (Kref.comp R)
      let Pi := Pper+correction
      (∀ u,(IX (R u) : XT) = (Rnative u : ASDDomains.JetSpace S.measure 1 1)) ∧
      (∀ u,(IX (R u) : XT) ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1) ∧
      R.comp BS = M ∧ (MY.comp N).comp T = MY ∧ N.comp (T.comp MY) = MY ∧
      SameOrdinaryCutoffHilbertLeftBounds Pref Pref M ∧
      (M.comp R).comp BS = M.comp M ∧
      (MY.comp N).comp (T.comp MY) = MY.comp MY ∧
      (T.comp MY).comp (Pref+Kref) = Pi.comp BS-(T.comp Dcut).comp Jsharp ∧
      (Pref+Kref).comp (M.comp R) = (MY.comp N).comp Pi+Dcut.comp (Jsharp.comp R) ∧
      IsCompactOperator Jsharp ∧ IsCompactOperator (Jsharp.comp R) ∧ IsCompactOperator correction ∧
      ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pi =
        (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pper)-Ai.comp correction ∧
      ContinuousLinearMap.id ℝ PeriodicBodyL2-Pi.comp Bi =
        (ContinuousLinearMap.id ℝ PeriodicBodyL2-Pper.comp Bi)-correction.comp Bi ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pi) ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2-Pi.comp Bi) := by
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
    Pref hPref chi hAxis M MY Dcut Jsharp hMZero hMCore hJsharp hCommutator hMY Kref hKref hKLocal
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
  letI : Fintype Gamma := hFinite
  let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
    (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
  let Z := ASDAdjoint.OffAxisSource (G := G) nu C.chart
  let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
  let phiCover := ASDGeometry.uniformizingMap G nu C.chart
  let Phys : Set P := Subtype.val ⁻¹' (phiCover '' Q)
  let flat := (volume : Measure V).restrict Q
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let cover := (Measure.comap (Subtype.val : Z → V)
    ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
      (Subtype.val ⁻¹' Q)
  have hCoord (z : V) : coord (back z) = z := by
    change center+L (L.symm (z-center)) = z
    rw [L.apply_symm_apply]
    abel
  let gCover := fun z : V => affineCoverGram (CovariantSobolev.metricGram gc z) L
  have hGBack : gCover = g ∘ back := by
    funext z
    change affineCoverGram (CovariantSobolev.metricGram gc z) L =
      affineCoverGram (CovariantSobolev.metricGram gc (coord (back z))) L
    rw [hCoord]
  let W := back ⁻¹' Vsmall
  have hW : IsOpen W := hVOpen.preimage (L.symm.continuous.comp (continuous_id.sub continuous_const))
  have hQW : Q ⊆ W := fun z hz => hKcV ⟨z,hz,rfl⟩
  have hBackSmooth : ContDiff ℝ ∞ back := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hGSCover : ContDiffOn ℝ ∞ gCover W := by
    rw [hGBack]
    exact hGSmooth.comp hBackSmooth.contDiffOn (fun z hz => hVSub hz)
  have hPosCover (z : V) (hz : z ∈ W) : (gCover z).PosDef := by
    rw [hGBack]
    exact hGPos (back z) (hVSub hz)
  have hDetCover (z : V) (hz : z ∈ W) :
      (OriginalASDMeasuredPRO002SignedTargetCoordinates.actualSignedTargetCrossBlock
        (gCover z) epsilon).det ≠ 0 := by
    rw [hGBack]
    exact hCross (back z) hz
  have hGram (z : V) (hz : z ∈ Q) : (gCover z).PosDef ∧
      (OriginalASDMeasuredPRO002SignedTargetCoordinates.actualSignedTargetCrossBlock
        (gCover z) epsilon).det ≠ 0 :=
    ⟨hPosCover z (hQW hz),hDetCover z (hQW hz)⟩
  have hOrientationEta (z : Z) (hz : eta z.val ≠ 0) :
      (if 0 < ASDGeometry.orientationForm G (pc z)
        (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
          (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon :=
    hOrientation z (hEtaBall (subset_tsupport eta hz))
  obtain ⟨GammaTarget,hFiniteTarget,hActualTarget,hIntegersTarget,
      coord0,coord2,Rho0,Rho2,hAction0,hAction2,
      Jret0,Jret2,N0,N2,N,hJret0,hJret2,hN0Outside,hN2Outside,hN0,hN2,
      _hNProjection,_hNFrame,hNLiteral⟩ :=
    actual_measured_signed_axis_targets_have_their_literal_original_IY_return
      S hFrame hGeom hP TY hTY IY targetFrame hTargetFrame s L radius hRadius
      W hQU hW hQW hBox epsilon hGSCover hPosCover hDetCover eta hEta hEtaQ hOrientationEta
  have hSameGroup : GammaTarget = Gamma :=
    same_literal_source_and_fiber_deck_images_are_the_identical_subgroup
      (ASDAdjoint.deckCoordinates nu)
      (fun (j : ℤ) (a : ASDAdjoint.AdjointModel) => C.isotropy j a) GammaTarget Gamma
      hActualTarget hIntegersTarget hActual hIntegers
  subst GammaTarget
  have hSameFinite : hFiniteTarget = hFinite := Subsingleton.elim _ _
  subst hFiniteTarget
  obtain ⟨_hCenterData,_hAxis,_hPhi,G0,hFinite0,_hActual0,hAll0,_hCenter0,_hFree0,hBalls0⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  obtain ⟨_hQ0,hGroup0⟩ := hBalls0 radius hRadius
  have hGroup (h : Gamma) : MapsTo (h.val.1 : V → V) Q Q ∧
      MeasurePreserving (h.val.1.symm : V → V) flat flat := by
    obtain ⟨j,hD,_hFiber⟩ := hActual h
    obtain ⟨h0,hD0,_hFiber0⟩ := hAll0 j
    have hSame : h.val.1 = h0.val.1 :=
      LinearIsometryEquiv.ext (fun z => (hD z).trans (hD0 z).symm)
    rw [hSame]
    exact hGroup0 h0
  have hMP (h : Gamma) : MeasurePreserving ((D h).symm : V → V) flat flat := (hGroup h).2
  have hInvGroup (h : Gamma) : MapsTo ((D h).symm : V → V) Q Q := (hGroup h⁻¹).1
  have hGroupU (h : Gamma) : MapsTo (D h : V → V) U U := by
    obtain ⟨j,hD,_⟩ := hActual h
    intro z hz
    change h.val.1 z ∈ U
    rw [hD z]
    exact C.deck_source j z hz
  have hCiDeck : ∀ (h : Gamma) (z : V),ci (D h z) = ci z :=
    same_supported_original_cutoff_has_its_global_literal_deck_identity
      D U ci hGroupU (hCiQ.trans hQU) (fun h z hz => by
        obtain ⟨j,hD,_⟩ := hActual h
        change ci (h.val.1 z) = ci z
        rw [hD z]
        exact hDeckCi j z hz)
  have hChiOutside (q : P) (hq : q ∉ Phys) : chi q = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hq (hChiSupport hs))
  obtain ⟨Jt0,Jt2,TA,hRead0,hRead2,hTargetRead,hTargetOutside,hTargetDeck⟩ :=
    same_original_target_has_its_actual_equivariant_affine_periodic_cutoff_read
      S hGeom hP TY hTY s center L hJac hMap Q hQ hQU hInv hBox
      eta hEta hEtaQ coord0 coord2
  let theta0 := fun y : TY => fun z : V => coord0.symm (Jt0 y z)
  let theta2 := fun y : TY => fun z : V => coord2.symm (Jt2 y z)
  have hTargetInvariant (h : Gamma) (y : TY) :
      ((fun z => Rho0 h (Jt0 y ((D h).symm z))) =ᵐ[flat] fun z => Jt0 y z) ∧
      ((fun z => Rho2 h (Jt2 y ((D h).symm z))) =ᵐ[flat] fun z => Jt2 y z) := by
    obtain ⟨j,hD,hFiber⟩ := hActual h
    exact hTargetDeck j h.val.1 h.val.2 (Rho0 h) (Rho2 h) hD hFiber
      (hAction0 h) (hAction2 h) (hMP h) y
  have hSingleSource :=
    same_given_affine_source_maps_keep_their_literal_original_core_values
      S hGeom hP s center L Q Vsmall hKcV ci SX hSX X IX
      J0 BS periodize hPeriod hZero
      (fun c => ⟨(hSource c).1,(hSource c).2.1,(hSource c).2.2.1,
        (hSource c).2.2.2.1⟩)
  have hOrientationAE : ∀ᵐ z ∂cover,
      (if 0 < ASDGeometry.orientationForm G (pc z)
        (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
          (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon := by
    filter_upwards [same_actual_normalized_closed_ball_cover_is_almost_everywhere_in_its_open_ball
      S s center radius] with z hz
    exact hOrientation z hz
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
  let Pper := actualPeriodicFirstBodyOperator Aper (fun j => (hAper j).continuous) Bper hBper.continuous
  have hWhole (u : actualRieszFirstBodyGraph) : (IX (ret u) : XT) =
      (Rnative u : ASDDomains.JetSpace S.measure 1 1) := hTransfer (Rnative u)
  have hAdmission (u : actualRieszFirstBodyGraph) :
      (IX (ret u) : XT) ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1 := by
    rw [←hSX]
    exact (IX (ret u)).property
  have hRoundtrip' : ret.comp BS = M := by
    simpa only [ret,ContinuousLinearMap.comp_assoc] using hRoundtrip
  have hReference' : Pper.comp BS = target.comp (Pref.comp M) := by
    simpa only [target,ContinuousLinearMap.comp_assoc] using hReference
  have hReverse : MY.comp (Pref.comp ret) = (MY.comp N).comp Pper :=
    same_actual_axis_native_source_and_target_returns_intertwine_the_original_reference
      S hFrame hGeom hP hWeight hInverse hPositive isR hRegular endRegion hOpen hRegion
      TY hTY IY targetFrame hTargetFrame SX X IX Pref hPref
      s center L Q hQ hQU hInv hJac hMap hBox B f hB hf hGiven
      epsilon chi ci eta hCiPhysical hChiOutside hEta hEtaQ hPlateau hGram hOrientationEta
      Aper (fun j => (hAper j).continuous) Bper hBper.continuous hMatch
      Gamma hActual hIntegers (fun h => (hGroup h).1) hMP hCiDeck
      coord0 coordS coord2 Rho0 Rho Rho2 hAction0 hAction hAction2
      J Rnative ret hWhole hJ (fun u => hOutside u 0) hNative
      Jret0 Jret2 N0 N2 N hJret0 hJret2 hN0 hN2 hNLiteral MY hMY
  have hEtaInv (h : Gamma) (z : V) (hz : z ∈ Q) : eta ((D h).symm z) = eta z := by
    obtain ⟨j,hD,_⟩ := hActual h⁻¹
    have he := hDeckEta j z
    rw [←hD z] at he
    exact he
  have hSigmaInv (h : Gamma) (z : V) (hz : z ∈ Q) :
      eta ((D h).symm z)^2 = eta z^2 := by rw [hEtaInv h z hz]
  have hEtaSquare (z : V) (_hz : z ∈ Q) : eta z*eta z = eta z^2 := by ring
  have hProduct := same_actual_target_forward_and_return_keep_the_original_cover_product_rows
    S hGeom hP TY hTY s center L Q hQ hQU hInv epsilon eta eta (fun z => eta z^2)
      (fun z hz => hPosCover z.val (hQW (hEtaQ (subset_tsupport eta hz))))
      (fun z hz => hDetCover z.val (hQW (hEtaQ (subset_tsupport eta hz))))
      hOrientationEta Gamma hActual coord0 coord2 Rho0 Rho2 hAction0 hAction2
      hInvGroup hMP hSigmaInv hEtaSquare Jt0 Jt2 TA Jret0 Jret2
      hRead0 hRead2 hTargetRead hTargetInvariant hJret0 hJret2
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_hMapCover,hCover,_hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  let NN := IY.toContinuousLinearMap.comp N
  let MM := IY.toContinuousLinearMap.comp (MY.comp IY.symm.toContinuousLinearMap)
  have hSquare (y : TY) :
      ((fun z : Z => (WithLp.ofLp (NN (TA y)).val).1 0 (pc z)) =ᵐ[cover]
        fun z => eta z.val^2 • (WithLp.ofLp y.val).1 0 (pc z)) ∧
      ((fun z : Z => (WithLp.ofLp (NN (TA y)).val).2 0 (pc z)) =ᵐ[cover]
        fun z => eta z.val^2 • (WithLp.ofLp y.val).2 0 (pc z)) := by
    have hBoth : ∀ᵐ z ∂cover,
        (WithLp.ofLp (NN (TA y)).val).1 0 (pc z) =
          eta z.val^2 • (WithLp.ofLp y.val).1 0 (pc z) ∧
        (WithLp.ofLp (NN (TA y)).val).2 0 (pc z) =
          eta z.val^2 • (WithLp.ofLp y.val).2 0 (pc z) := by
      filter_upwards [hCover.ae (hNLiteral (TA y)),hN0 (TA y),hN2 (TA y),
        (hProduct y).1,(hProduct y).2] with z hn hr0 hr2 hp0 hp2
      have hn0 := congrArg (fun w : NativePointRows => (WithLp.ofLp w).1) hn
      have hn2 := congrArg (fun w : NativePointRows => (WithLp.ofLp w).2) hn
      exact ⟨hn0.trans (hr0.trans hp0),hn2.trans (hr2.trans hp2)⟩
    exact ⟨hBoth.mono fun _ h => h.1,hBoth.mono fun _ h => h.2⟩
  have hNNOutside (u : PeriodicBodyL2) : ∀ᵐ q ∂mu,q ∉ Phys →
      (WithLp.ofLp (NN u).val).1 0 q = 0 ∧ (WithLp.ofLp (NN u).val).2 0 q = 0 := by
    filter_upwards [hNLiteral u,hN0Outside u,hN2Outside u] with q hn h0 h2
    intro hq
    have hn0 := congrArg (fun w : NativePointRows => (WithLp.ofLp w).1) hn
    have hn2 := congrArg (fun w : NativePointRows => (WithLp.ofLp w).2) hn
    exact ⟨hn0.trans (h0 hq),hn2.trans (h2 hq)⟩
  have hMM (y : TY) : ∀ᵐ q ∂mu,
      (WithLp.ofLp (MM y).val).1 0 q = chi q • (WithLp.ofLp y.val).1 0 q ∧
      (WithLp.ofLp (MM y).val).2 0 q = chi q • (WithLp.ofLp y.val).2 0 q := by
    have h := hMY (IY.symm y)
    simp only [IY.apply_symm_apply] at h
    filter_upwards [h] with q hq
    have h0 := congrArg (fun w : NativePointRows => (WithLp.ofLp w).1) hq
    have h2 := congrArg (fun w : NativePointRows => (WithLp.ofLp w).2) hq
    exact ⟨h0,h2⟩
  have hEtaCi (z : V) (_hz : z ∈ Q) : eta z*ci z = ci z := by
    by_cases hc : ci z = 0
    · simp only [hc,mul_zero]
    · have he : eta z = 1 :=
        show z ∈ {w : V | eta w = 1} from interior_subset (hPlateau (subset_tsupport ci hc))
      rw [he,one_mul]
  obtain ⟨hTargetTY,hTargetTYRight⟩ :=
    same_actual_plateau_square_rows_give_both_original_target_cutoff_compositions
      S hGeom hP TY s Q hQ hQU hInv ci chi hCiPhysical hChiOutside eta hEtaCi
      TA NN MM hSquare hNNOutside hMM
  have hTarget : (MY.comp N).comp target = MY := by
    apply ContinuousLinearMap.ext
    intro y
    apply IY.injective
    have h := DFunLike.congr_fun hTargetTY (IY y)
    change IY (MY (IY.symm (IY (N (TA (IY y)))))) =
      IY (MY (IY.symm (IY y))) at h
    simp only [IY.symm_apply_apply] at h
    exact h
  have hTargetRight : N.comp (target.comp MY) = MY := by
    apply ContinuousLinearMap.ext
    intro y
    apply IY.injective
    have h := DFunLike.congr_fun hTargetTYRight (IY y)
    change IY (N (TA (IY (MY (IY.symm (IY y)))))) =
      IY (MY (IY.symm (IY y))) at h
    simp only [IY.symm_apply_apply] at h
    exact h
  have hCommon := same_signed_native_maps_supply_the_original_compact_left_bound
    Pref M BS ret target MY Dcut Jsharp hJsharp epsilon hSign
    Aper hAper Bper hBper.continuous hSmall hRoundtrip' hReference' hCommutator
  obtain ⟨Ai,Bi,hSS,hTT,hGlobal,hLocal,hJG,hJH,hCorrection,hLeft,hRight,hLeftCompact,hRightCompact⟩ :=
    same_signed_native_maps_and_compact_difference_supply_the_actual_local_packet
      epsilon hSign Aper hAper (fun j n x => (hPeriodic n x).1 j)
      Bper hBper (fun n x => (hPeriodic n x).2) hSmall
      Pref Kref hKref BS ret M MY target N Jsharp Dcut hJsharp
      hRoundtrip' hTarget hReference' hReverse hCommutator hKLocal
  exact ⟨BS,Rnative,ret,target,N,Pper,Ai,Bi,hWhole,hAdmission,hRoundtrip',hTarget,hTargetRight,hCommon,
    hSS,hTT,hGlobal,hLocal,hJG,hJH,hCorrection,hLeft,hRight,hLeftCompact,hRightCompact⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisFullPacket
end -- original noncomputable section
end ActualBodyLowUnit4

