import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisNativeSolutionReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisTensorL2Assembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineSupportedForward
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisCutoffRoundtrip

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDMeasuredPRO002ActualAxisBodyNativeReturn
open OriginalASDMeasuredPRO002ActualAxisNativeSolutionReturn
open OriginalASDMeasuredPRO002ActualAxisGraphZeroLiteral
open OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDMeasuredPRO002ActualAffineSupportedForward
open OriginalASDMeasuredPRO002ActualAxisCutoffRoundtrip
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
abbrev OneTensor := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel

/-- The retained physical cell and the actual measured source frame supply
both bounded source maps and their exact native cutoff composition. Native
admission is constructed from the original cores. The Fourier forward map
retains its global zero extension and every original word slot. -/
theorem actual_measured_retained_axis_cell_supplies_its_same_native_source_maps
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (L : V ≃L[ℝ] V) (radius : ℝ), 0 < radius →
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let x0 := C.chart.chart.symm (Completion.surfaceMap disk s)
    let Q := Metric.closedBall x0 radius
    let back := fun x : V => L.symm (x-x0)
    let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
    let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
    let Phys : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
    let A := EuclideanSpace ℝ
      (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1)
    let flat := (volume : Measure V).restrict Q
    let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let cover := (Measure.comap (Subtype.val : Z → V)
      ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
        (Subtype.val ⁻¹' Q)
    let Native := originalNativeSobolevSubmodule S 1 1
    ∀ (O : Set V), Q ⊆ U → IsOpen O → O ⊆ physicalOpenBox → back '' Q ⊆ O →
    ∀ (ci eta : V → ℝ) (chi : ASDGeometry.Complement S.completion → ℝ),
      ContDiff ℝ ∞ ci → ContDiff ℝ ∞ eta → tsupport ci ⊆ Q → tsupport eta ⊆ Q →
      tsupport ci ⊆ interior {z | eta z = 1} →
      (∀ (j : ℤ) (z : V), z ∈ U → ci (ASDAdjoint.deckCoordinates ν j z) = ci z) →
      (∀ z : Z, ci z.val = chi (pc z)) → tsupport chi ⊆ Phys →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (M : X →L[ℝ] X),
      (∀ x : X,
        (fun q => (IX (M x) : ASDLinearization.SourceSpace S.measure 1) 0 q) =ᵐ[S.measure]
          fun q => chi q • (IX x : ASDLinearization.SourceSpace S.measure 1) 0 q) →
    let dense := actualOriginalSourceCoefficientMap S 1 SX hSX X IX
    let forward : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
    let backward : BodyValue →L[ℝ] OneTensor :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
    ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Gamma)
      (coord : OneTensor ≃L[ℝ] A) (Rho : Gamma →* (A ≃ₗᵢ[ℝ] A)),
    let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
    (∀ g : Gamma, ∃ j : ℤ,
      (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
      (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) ∧
    (∀ j : ℤ, ∃ g : Gamma,
      (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
      (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) ∧
    (∀ (g : Gamma) (T : OneTensor), Rho g (coord T) = coord
      (g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        (T.compContinuousLinearMap (fun _ =>
          g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
    ∃ (J0 : X →L[ℝ] Lp BodyValue 2 (volume : Measure V))
      (Ds : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure V))
      (periodize : Lp BodyValue 2 ((volume : Measure V).restrict O) →L[ℝ] PeriodicBodyL2)
      (read : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 ((volume : Measure V).restrict O))
      (B : X →L[ℝ] actualRieszFirstBodyGraph)
      (J : actualRieszFirstBodyGraph →L[ℝ] Lp A 2 flat)
      (R : actualRieszFirstBodyGraph →L[ℝ] Native) (transfer : Native →L[ℝ] X),
      IsCompactOperator (J0 : X → Lp BodyValue 2 (volume : Measure V)) ∧
      (∀ x, FullBodyWeak (J0 x) (fun i => Ds i x)) ∧
      (∀ f, (fun z => periodize f z) =ᵐ[volume]
        fun z => O.indicator (fun q => f q) (physicalBoxRead z)) ∧
      (∀ x (a : BodyWords 1),
        (actualFirstBodyGraphEquiv.symm (B x) : PeriodicWordSpace 1).ofLp a =
          periodize (firstBodyJets O (J0 x) (fun i => Ds i x) (List.ofFn a.2))) ∧
      (∀ x, actualRieszFirstBodyValue (B x) = periodize (restrictBodyL2 O (J0 x))) ∧
      (∀ x, read (actualRieszFirstBodyValue (B x)) = restrictBodyL2 O (J0 x)) ∧
      (∀ f : PeriodicBodyL2,
        (fun x => read f x) =ᵐ[(volume : Measure V).restrict O] fun x => f (physicalToTorus x)) ∧
      (∀ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →₀ ℝ,
        let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
        let theta := originalOrbifoldTensorLift S.bundle C 1 T.val T.property
        let f := fun x : V => forward (ci (x0+L x) • tensorBodyRead (theta (x0+L x)))
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ back '' Q ∧
        ((fun x => J0 (dense c) x) =ᵐ[volume] f) ∧
        ∀ j : Fin 4, (fun x => Ds j (dense c) x) =ᵐ[volume]
          fun x => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) ∧
      (∀ u : actualRieszFirstBodyGraph,
        (fun x => J u x) =ᵐ[flat] deckSmoothAverage D Rho
          (fun x => eta x • coord
            (backward (actualRieszFirstBodyValue u (physicalToTorus (back x)))))) ∧
      (∀ (u : actualRieszFirstBodyGraph) (j : Fin 2), ∀ᵐ q ∂S.measure,
        q ∉ Phys → (R u : ASDDomains.JetSpace S.measure 1 1) j q = 0) ∧
      (∀ u : actualRieszFirstBodyGraph,
        (fun z : Z => (R u : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 1 (coord.symm (J u z.val)))) ∧
      (∀ x : Native, (IX (transfer x) : ASDLinearization.SourceSpace S.measure 1) = x.val) ∧
      transfer.comp (R.comp B) = M := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s L radius hRadius C U x0 Q back Z pc phi Phys A flat rho cover Native
    O hQU hO hOBox hQO ci eta chi hCi hEta hCiQ hEtaQ hPlateau hDeckCi hCiPhysical
    hChiSupport SX hSX X _ _ IX M hM dense forward backward
  obtain ⟨Gamma,hFinite,hActual,hAllIntegers,coord,lift,hCoord,hLift,hReturn⟩ :=
    same_actual_axis_native_return_admits_its_signed_riesz_solutions.{u,v}
      S hFrame hGeom hP s
  letI : Fintype Gamma := hFinite
  let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
    (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
  let Rho := lift.comp Gamma.subtype
  obtain ⟨_hx0,_hAxis,_hPhi,G0,hFinite0,_hActual0,hAll0,_hCenter0,_hFree0,hBalls0⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  obtain ⟨hQ,hGroup0⟩ := hBalls0 radius hRadius
  have hGroup (g : Gamma) : MapsTo (g.val.1 : V → V) Q Q ∧
      MeasurePreserving (g.val.1.symm : V → V) flat flat := by
    obtain ⟨j,hDg,_hRg⟩ := hActual g
    obtain ⟨g0,hD0,_hR0⟩ := hAll0 j
    have hSame : g.val.1 = g0.val.1 :=
      LinearIsometryEquiv.ext (fun x => (hDg x).trans (hD0 x).symm)
    rw [hSame]
    exact hGroup0 g0
  have hInvGroup (g : Gamma) : MapsTo ((D g).symm : V → V) Q Q := by
    have h := (hGroup (g⁻¹)).1
    exact h
  have hMP (g : Gamma) : MeasurePreserving ((D g).symm : V → V) flat flat :=
    (hGroup g).2
  have hInv (j : ℤ) (z : V) (hz : z ∈ Q) : ASDAdjoint.deckCoordinates ν j z ∈ Q := by
    obtain ⟨g,hDg,_⟩ := hAllIntegers j
    rw [←hDg]
    exact (hGroup g).1 hz
  have hBox : Q ⊆ (fun x : V => x0+L x) ''
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    refine ⟨back x,?_,?_⟩
    · intro i
      have h := hOBox (hQO ⟨x,hx,rfl⟩) i
      exact ⟨h.1,h.2.le⟩
    · change x0+L (L.symm (x-x0)) = x
      rw [L.apply_symm_apply]
      abel
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap : Measure.map (fun x : V => x0+L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume :=
    same_affine_coordinate_pushes_volume_by_its_original_determinant x0 L
  have hEtaCompact : HasCompactSupport eta := hQ.of_isClosed_subset (isClosed_tsupport eta) hEtaQ
  obtain ⟨J,R,hDenseR,hOutside,hR,_hSignedSolutions⟩ :=
    hReturn radius hRadius L hJac hMap hQU hBox eta hEta hEtaCompact hEtaQ
  let matrix : V → BodyValue →L[ℝ] A :=
    fun x => eta x • (coord.toContinuousLinearMap.comp backward)
  have hMatrix : ContDiff ℝ ∞ matrix := hEta.smul contDiff_const
  have hMatrixSupport : tsupport matrix ⊆ Q :=
    (tsupport_smul_subset_left eta (fun _ => coord.toContinuousLinearMap.comp backward)).trans hEtaQ
  have hMatrixCompact : HasCompactSupport matrix :=
    hQ.of_isClosed_subset (isClosed_tsupport matrix) hMatrixSupport
  have hJAll : ∀ u : actualRieszFirstBodyGraph,
      (fun x => J u x) =ᵐ[flat] deckSmoothAverage D Rho
        (fun x => eta x • coord
          (backward (actualRieszFirstBodyValue u (physicalToTorus (back x))))) := by
    exact same_given_dense_affine_deck_read_is_literal_on_every_original_body_graph
      x0 L hJac hMap Q hQ hBox matrix hMatrix hMatrixCompact hMatrixSupport D Rho hMP J hDenseR
  obtain ⟨J0,Ds,periodize,read,B,hCompact,hWeak,hPeriod,hSlots,hZero,hBack,hRead,hSource⟩ :=
    same_original_source_has_its_actual_supported_affine_periodic_body_read
      S hGeom hP SX hSX X IX s x0 L hJac hMap Q O hQ hQU hO hOBox hQO ci hCi hCiQ
  obtain ⟨transfer,hTransfer⟩ := same_native_source_return_transfers_to_the_given_source_carrier
    S X SX hSX IX
  have hChiOutside (q : ASDGeometry.Complement S.completion) (hq : q ∉ Phys) : chi q = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hq (hChiSupport h))
  have hCiInvariant (g : Gamma) (x : V) (hx : x ∈ Q) : ci ((D g).symm x) = ci x := by
    obtain ⟨j,hDg,_⟩ := hActual (g⁻¹)
    have h := hDeckCi j x (hQU hx)
    rw [←hDg] at h
    exact h
  have hEtaCi (x : V) (_hx : x ∈ Q) : eta x * ci x = ci x := by
    by_cases hc : ci x = 0
    · simp only [hc,mul_zero]
    · have he : eta x = 1 :=
        show x ∈ {z : V | eta z = 1} from interior_subset (hPlateau (subset_tsupport ci hc))
      rw [he,one_mul]
  have hCompose : transfer.comp (R.comp B) = M :=
    same_actual_affine_forward_and_native_return_reconstruct_the_original_cutoff
      S hGeom hP s x0 L Q O hQ hQU hQO hInv SX hSX X IX coord Gamma Rho
      hActual (fun g T => hLift g.val T) hInvGroup hMP ci eta chi hCiPhysical hChiOutside
      hCiInvariant hEtaCi J0 read B J R M transfer hRead hBack
      (fun c => (hSource c).2.2.2.1) hJAll (fun u => hOutside u 0) hR hM hTransfer
  refine ⟨Gamma,hFinite,coord,Rho,hActual,hAllIntegers,(fun g T => hLift g.val T),
    J0,Ds,periodize,read,B,J,R,transfer,hCompact,hWeak,hPeriod,hSlots,hZero,hBack,hRead,
    hSource,hJAll,hOutside,hR,hTransfer,hCompose⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
