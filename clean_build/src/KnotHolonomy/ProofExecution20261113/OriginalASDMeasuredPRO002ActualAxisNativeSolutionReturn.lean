import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002ActualAxisBodyNativeReturn
open OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002SignedBodyParametrices
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDRegularSourcePRO002HigherTensorDeckCoordinates
open OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000

open private lattice graph2 lower21 read0 periodicFormalAdjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisNativeSolutionReturn
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup (ContinuousMultilinearMap ℝ
    (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ (ContinuousMultilinearMap ℝ
    (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- The actual retained eta-return is constructed in the original native
source from the same S and its actual frame. Its dense Fourier cover values,
physical zero slot, all-slot support, and the exact Riesz equations and both
parametrix defects are retained. The actual local solutions are transferred
through the caller's original IX and remain in the identical SourceSet.
This theorem makes both existing analytic calls; native admission is not an
input. The separate cutoff composition and reference-row duties remain. -/
theorem same_actual_axis_native_return_admits_its_signed_riesz_solutions
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let x0 := C.chart.chart.symm (Completion.surfaceMap disk s)
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1)
      ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Gamma),
        let IsActual := fun (g : Gamma) (j : ℤ) =>
          (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
          (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)
        (∀ g : Gamma, ∃ j : ℤ, IsActual g j) ∧
        (∀ j : ℤ, ∃ g : Gamma, IsActual g j) ∧
        ∃ (coord : Fc ≃L[ℝ] A)
          (lift : ((V ≃ₗᵢ[ℝ] V) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)) →* (A ≃ₗᵢ[ℝ] A)),
          (∀ (T : Fc) (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1),
            (coord T).ofLp i = ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (T (fun j => EuclideanSpace.single (i.1 j) (1 : ℝ)))).ofLp i.2) ∧
          (∀ (g : (V ≃ₗᵢ[ℝ] V) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)) (T : Fc),
            lift g (coord T) = coord
              (g.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                (T.compContinuousLinearMap (fun _ =>
                  g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
          ∀ (radius : ℝ), 0 < radius →
          ∀ (L : V ≃L[ℝ] V),
            0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
            Measure.map (fun x : V => x0 + L x) (volume : Measure V) =
              ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
            let Q := Metric.closedBall x0 radius
            Q ⊆ U →
            Q ⊆ (fun x : V => x0 + L x) ''
              {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
          ∀ (eta : V → ℝ), ContDiff ℝ ∞ eta → HasCompactSupport eta → tsupport eta ⊆ Q →
            let flat := (volume : Measure V).restrict Q
            let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
            let Rho := lift.comp Gamma.subtype
            let fiberBack : BodyValue →L[ℝ] Fc :=
              (ContinuousMultilinearMap.compContinuousLinearMapL
                (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
            let base := fun (c : BodyDenseCoefficients) (x : V) =>
              eta x • coord (fiberBack (bodyDenseSmooth c (L.symm (x-x0))))
            let averaged := fun c => deckSmoothAverage D Rho (base c)
            let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
            let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
            let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
            let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s)
            let cover := (Measure.comap (Subtype.val : Z → V)
              ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
                (Subtype.val ⁻¹' Q)
            let Native := originalNativeSobolevSubmodule S 1 1
            ∃ (J : actualRieszFirstBodyGraph →L[ℝ] Lp A 2 flat)
              (R : actualRieszFirstBodyGraph →L[ℝ] Native),
              (∀ c : BodyDenseCoefficients,
                (fun x => J (actualBodyFourierCoefficients c) x) =ᵐ[flat] averaged c) ∧
              (∀ (u : actualRieszFirstBodyGraph) (j : Fin 2), ∀ᵐ q ∂S.measure,
                q.val ∉ phi '' Q → (R u : ASDDomains.JetSpace S.measure 1 1) j q = 0) ∧
              (∀ u : actualRieszFirstBodyGraph,
                ((fun z : Z => (R u : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
                  fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
                    S.metricData.metric (pc z) ASDDomains.coefficientBasis
                    (actualOriginalCoverTensorReturnAt S hGeom s z 1 (coord.symm (J u z.val))))) ∧
              ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
                (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
                  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
                    S.measure S.reference S.nativeAdjoint 1)
                (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX),
              ∀ (epsilon : ℝ), epsilon = 1 ∨ epsilon = -1 →
              ∀ (Aper : Fin 4 → V → BodyValue →L[ℝ] BodyValue)
                (hAper : ∀ j, ContDiff ℝ ∞ (Aper j)),
                (∀ j n x, Aper j (x+lattice n) = Aper j x) →
              ∀ (Bper : V → BodyValue →L[ℝ] BodyValue) (hBper : ContDiff ℝ ∞ Bper),
                (∀ n x, Bper (x+lattice n) = Bper x) →
                (∀ j x, ‖Aper j x-signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖ ≤
                  (1/16 : ℝ)) →
              let P := actualPeriodicFirstBodyOperator Aper (fun j => (hAper j).continuous)
                Bper hBper.continuous
              let Qop := periodicFormalAdjoint Aper hAper Bper hBper.continuous
              ∃ (transfer : Native →L[ℝ] X),
                (∀ x : Native,
                  (IX (transfer x) : ASDLinearization.SourceSpace S.measure 1) = x.val) ∧
              ∃ (GS GT : PeriodicBodyL2 →L[ℝ] graph2)
                (RL RR : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
                (∀ f v, inner ℝ (P (lower21 (GS f))) (P v) +
                  inner ℝ (read0 (lower21 (GS f))) (read0 v) = inner ℝ f (read0 v)) ∧
                (∀ f v, inner ℝ (Qop (lower21 (GT f))) (Qop v) +
                  inner ℝ (read0 (lower21 (GT f))) (read0 v) = inner ℝ f (read0 v)) ∧
                (∀ y v, inner ℝ (P (RL y)) (P v) +
                  inner ℝ (read0 (RL y)) (read0 v) = inner ℝ y (P v)) ∧
                (∀ y, read0 (RR y) = Qop (lower21 (GT y))) ∧
                ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P =
                  lower21.comp (GS.comp actualRieszFirstBodyValue) ∧
                ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR =
                  actualRieszFirstBodyValue.comp (lower21.comp GT) ∧
                IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P) ∧
                IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR) ∧
                (∀ f : PeriodicBodyL2,
                  (R (RL f)).val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
                    S.metricData.metric S.measure S.reference S.nativeAdjoint 1 ∧
                  (R (RR f)).val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
                    S.metricData.metric S.measure S.reference S.nativeAdjoint 1 ∧
                  (IX (transfer (R (RL f))) : ASDLinearization.SourceSpace S.measure 1) =
                    (R (RL f)).val ∧
                  (IX (transfer (R (RR f))) : ASDLinearization.SourceSpace S.measure 1) =
                    (R (RR f)).val) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s C V U x0 Fc A
  obtain ⟨Gamma,hFinite,hActual,hIntegers,coord,lift,hCoord,hLift,hReturn⟩ :=
    actual_frames_return_the_retained_affine_axis_body_graph_to_the_native_source
      S hFrame hGeom hP s
  letI : Fintype Gamma := hFinite
  refine ⟨Gamma,hFinite,hActual,hIntegers,coord,lift,hCoord,hLift,?_⟩
  intro radius hRadius L hJac hMap Q hQU hBox eta hEta hEtaCompact hEtaSupport
    flat D Rho fiberBack base averaged Z pc phi rho cover Native
  obtain ⟨J,R,hDenseR,hOutside,hNative⟩ :=
    hReturn radius hRadius L hJac hMap hQU hBox eta hEta hEtaCompact hEtaSupport
  refine ⟨J,R,hDenseR,hOutside,hNative,?_⟩
  intro SX hSX X _ _ IX epsilon hSign Aper hAper hAp Bper hBper hBp hSmall P Qop
  obtain ⟨transfer,hTransfer⟩ :=
    same_native_source_return_transfers_to_the_given_source_carrier S X SX hSX IX
  obtain ⟨GS,GT,RL,RR,hGS,hGT,hRL,hRR,hLeftValue,hRightValue,hLeft,hRight⟩ :=
    same_retained_signed_body_operator_has_two_riesz_parametrices
      epsilon hSign Aper hAper hAp Bper hBper hBp hSmall
  refine ⟨transfer,hTransfer,GS,GT,RL,RR,hGS,hGT,hRL,hRR,hLeftValue,hRightValue,hLeft,hRight,?_⟩
  intro f
  exact ⟨(R (RL f)).property,(R (RR f)).property,hTransfer (R (RL f)),hTransfer (R (RR f))⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisNativeSolutionReturn
