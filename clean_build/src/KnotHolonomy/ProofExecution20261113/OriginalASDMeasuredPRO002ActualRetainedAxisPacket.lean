import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly

noncomputable section
open Set Function Manifold Bundle MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002OrdinaryAxisNormalizedMetricIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrientation
open OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherFullAxisRetainedSignedCoefficients
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDMeasuredPRO002SignedBodyParametrices
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
universe u

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private lattice openBox closedBox from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

/-- The retained original atom keeps its literal physical cutoff support and supplies its signed physical coefficients and
then both Riesz inverses for those very coefficients. The single admissible
delta is exposed before choosing the actual finite atlas. The original S.weight,
reference B, cutoff ci, center, L and compact cell are retained throughout. -/
theorem same_retained_axis_cell_preserves_its_physical_support_and_signed_parametrices :
    ∃ delta > (0 : ℝ), delta < 1 / 16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (chi : ASDGeometry.Complement S.completion → ℝ),
      ActualAxisCutoffOnRetainedCell S delta chi →
    ∃ (s : Completion.Surface disk) (L : Model 4 ≃L[ℝ] Model 4)
      (radius : ℝ) (Vsmall : Set (Model 4)) (ci eta : Model 4 → ℝ),
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion nu C.chart
    let center := C.chart.chart.symm (Completion.surfaceMap disk s)
    let coord := fun x : Model 4 => center + L x
    let back := fun x : Model 4 => L.symm (x - center)
    let Uhat := coord ⁻¹' U
    let Q := Metric.closedBall center radius
    let Kc := back '' Q
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let g := fun x : Model 4 => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
    0 < radius ∧ Q ⊆ U ∧
    ASDGeometry.normalProjection center = 0 ∧
    (∀ j : ℤ, MapsTo (ASDAdjoint.deckCoordinates nu j) Q Q) ∧
    0 < |LinearMap.det L.toLinearEquiv.toLinearMap| ∧
    Measure.map coord (volume : Measure (Model 4)) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • volume ∧
    IsCompact Kc ∧ Kc ⊆ Vsmall ∧
    IsOpen Vsmall ∧ closure Vsmall ⊆ Uhat ∩ openBox ∧
    ContDiff ℝ ∞ ci ∧ HasCompactSupport ci ∧
    tsupport ci ⊆ Metric.ball center radius ∧ tsupport (ci ∘ coord) ⊆ Kc ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
      ci z.val = chi (ASDAdjoint.coverPoint nu C.chart z)) ∧
    tsupport chi ⊆ (fun q : ASDGeometry.Complement S.completion => q.val) ⁻¹'
      (ASDGeometry.uniformizingMap S.completion nu C.chart '' Q) ∧
    (∀ (j : ℤ) z, z ∈ U → ci (ASDAdjoint.deckCoordinates nu j z) = ci z) ∧
    ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
    (∀ z, 0 ≤ eta z ∧ eta z ≤ 1) ∧
    tsupport eta ⊆ Metric.ball center radius ∧
    tsupport (eta ∘ coord) ⊆ Kc ∧
    tsupport ci ⊆ interior {z | eta z = 1} ∧
    (∀ (j : ℤ) z, eta (ASDAdjoint.deckCoordinates nu j z) = eta z) ∧
    ContDiffOn ℝ ∞ g Uhat ∧ (∀ x ∈ Uhat, (g x).PosDef) ∧
    (∀ x ∈ Vsmall, ∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| ≤ delta) ∧
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        z.val ∈ Metric.ball center radius →
        (if 0 < ASDGeometry.orientationForm S.completion (ASDAdjoint.coverPoint nu C.chart z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) ∧
      (∀ x ∈ Vsmall, (actualSignedTargetCrossBlock (g x) epsilon).det ≠ 0) ∧
    ∀ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : Model 4 → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
      ContDiffOn ℝ ∞ f U → (∀ z ∈ U, 0 < f z) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        f z.val = S.weight (ASDAdjoint.coverPoint nu C.chart z)) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
    let kappa := fun c d l : Fin 3 => b.repr
      (originalModelCommutatorBilinear (b (idx d)) (b (idx l))) (idx c)
    let Gamma := fun (x : Model 4) (j i o : Fin 4) =>
      (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
    let Aref := fun (x : Model 4) (c : Fin 3) (j : Fin 4) =>
      b.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    let phi := fun x => f (coord x)
    ∃ (Aper : Fin 4 → Model 4 → End) (Bper : Model 4 → End),
      ∃ (hAper : ∀ j, ContDiff ℝ ∞ (Aper j)) (hBper : ContDiff ℝ ∞ Bper),
      (∀ (n : Fin 4 → ℤ) x,
        (∀ j, Aper j (x + lattice n) = Aper j x) ∧ Bper (x + lattice n) = Bper x) ∧
      (∀ x ∈ Kc, (∀ j, Aper j x = signedPrincipal (g x) epsilon j) ∧
        Bper x = signedLowerCoefficient kappa g epsilon Gamma Aref phi x) ∧
      (∀ j x, ‖Aper j x - signedPrincipal 1 epsilon j‖ ≤ (1 / 16 : ℝ)) ∧
      let P := actualPeriodicFirstBodyOperator Aper (fun j => (hAper j).continuous)
        Bper hBper.continuous
      ∃ (RL RR : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
        IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P) ∧
        IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR) := by
  classical
  obtain ⟨deltaP,hDeltaP,hDeltaP16,hPeriod⟩ :=
    same_retained_inverse_gram_smallness_gives_its_signed_periodic_coefficients
  obtain ⟨deltaT,hDeltaT,_hDeltaT16,hCross⟩ :=
    same_retained_inverse_gram_bound_controls_both_signed_target_cross_blocks
  let delta := min deltaP deltaT
  have hDelta : 0 < delta := lt_min hDeltaP hDeltaT
  have hDelta16 : delta < 1 / 16 := (min_le_left _ _).trans_lt hDeltaP16
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro K disk nu omega S hGeom
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro chi hAxis
  rcases hAxis with ⟨s,gOld,L,Vsmall,r,R,chi0,eta,ci,h⟩
  rcases h with ⟨hx0,hAxis0,hFx0,hPhysical,hGramSmooth,hGramPos,hUhatOpen,h0Uhat,
    hG0,hGhatSmooth,hGhatPos,hDet,hMap,hVOpen,h0V,hVCompact,hVUbox,hSmall,hr,hrR,
    hQCompact,hQU,hBackQ,hDeckQ,hChiSmooth,hEtaSmooth,h01,hPlateau,hChiEta,hEtaQ,
    hChiQ,hDeckChiEta,hCiSmooth,hDeckCi,hCiPhysical,hCiSupport,hCiCompact,
    hPhysicalSupport,hBackQCompact,hNormalizedSupport⟩
  refine ⟨s,L,R,Vsmall,ci,eta,?_⟩
  intro C U center coord back Uhat Q Kc gc g
  have hR : 0 < R := hr.trans hrR
  have hVsubset : Vsmall ⊆ Uhat := fun x hx => (hVUbox (subset_closure hx)).1
  have hVBox : Vsmall ⊆ openBox := fun x hx => (hVUbox (subset_closure hx)).2
  let oldGram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    gOld.tensor z ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single i (1 : ℝ)))
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single j (1 : ℝ)))
  let oldNormalized : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
    ∑ a : Fin 4, ∑ b : Fin 4,
      (L (EuclideanSpace.single i (1 : ℝ))).ofLp a * oldGram (coord x) a b *
        (L (EuclideanSpace.single j (1 : ℝ))).ofLp b
  have hEq : EqOn oldNormalized g Uhat :=
    same_retained_axis_metric_has_its_literal_actual_normalized_gram S hGeom s gOld hPhysical center L
  have hNorm : oldNormalized 0 = 1 := by
    ext i j
    simpa only [oldNormalized,oldGram,coord,center,C,Matrix.one_apply] using
      congrFun (congrFun hG0 i) j
  obtain ⟨hActualZero,hActualSmooth,hActualPos,hActualSmall⟩ :=
    same_normalized_gram_equality_retains_the_original_cell_conditions
      oldNormalized g Uhat Vsmall delta hEq h0Uhat hVsubset hNorm hGhatSmooth hGhatPos hSmall
  have hCiBall : tsupport ci ⊆ Metric.ball center R := by
    have h := hCiSupport.trans hChiQ
    change tsupport ci ⊆ interior (Metric.closedBall center R) at h
    rw [interior_closedBall center hR.ne'] at h
    exact h
  have hPhysicalQ : tsupport chi ⊆
      (fun q : ASDGeometry.Complement S.completion => q.val) ⁻¹'
        (ASDGeometry.uniformizingMap S.completion nu C.chart '' Q) := by
    intro q hq
    rcases hPhysicalSupport hq with ⟨z,hz,hzq⟩
    exact ⟨z,interior_subset (hChiQ hz),hzq⟩
  have hEtaCompact : HasCompactSupport eta :=
    hQCompact.of_isClosed_subset (isClosed_tsupport eta) (hEtaQ.trans interior_subset)
  have hEtaBall : tsupport eta ⊆ Metric.ball center R := by
    have h := hEtaQ
    change tsupport eta ⊆ interior (Metric.closedBall center R) at h
    rw [interior_closedBall center hR.ne'] at h
    exact h
  have hEtaNormalized : tsupport (eta ∘ coord) ⊆ Kc := by
    intro x hx
    have h := tsupport_comp_subset_preimage eta
      (continuous_const.add L.continuous) hx
    refine ⟨coord x,interior_subset (hEtaQ h),?_⟩
    simp only [back,coord,add_sub_cancel_left,L.symm_apply_apply]
  refine ⟨hR,hQU,hAxis0,hDeckQ,hDet,hMap,hBackQCompact,hBackQ,hVOpen,hVUbox,hCiSmooth,hCiCompact,hCiBall,
    hNormalizedSupport,hCiPhysical,hPhysicalQ,hDeckCi,hEtaSmooth,hEtaCompact,
    (fun z => (h01 z).2),hEtaBall,hEtaNormalized,hCiSupport.trans hChiEta,
    (fun j z => (hDeckChiEta j z).2),hActualSmooth,hActualPos,
    (fun x hx i j => hActualSmall i j x hx),?_⟩
  obtain ⟨epsilon,hEpsilon,hSquare,hSignSmooth,hSign⟩ :=
    same_original_affine_full_axis_hodge_sign_has_its_constant_smooth_extension
      S hGeom s center hAxis0 R hR (Metric.ball_subset_closedBall.trans hQU) L
  refine ⟨epsilon,hEpsilon,hSign,?_,?_⟩
  · intro x hx
    exact hCross (g x) (hActualPos x (hVsubset hx))
      (fun i j => (hActualSmall i j x hx).trans (min_le_right _ _)) epsilon hEpsilon
  intro B f hB hf hPos hValue e b idx kappa Gamma Aref phi
  obtain ⟨hUh,hGamma,hAref,hPhi,hPhiPos,hRecovery⟩ :=
    same_actual_affine_reference_christoffel_and_weight_coefficients_are_smooth
      S hGeom s B hB f hf hPos center L color_dimension
  obtain ⟨theta,hTheta,hThetaCompact,hThetaSupport,hTheta01,hThetaOne,
    Aper,Bper,hAper,hBper,hPeriodic,hLocal,hSmallPer⟩ :=
    hPeriod Vsmall Kc g epsilon kappa Gamma Aref phi hVOpen hBackQCompact hBackQ hVBox
      hEpsilon (hActualSmooth.mono hVsubset) (hGamma.mono hVsubset)
      (hAref.mono hVsubset) (hPhi.mono hVsubset)
      (fun x hx => ⟨hActualPos x (hVsubset hx),
        (fun i j => (hActualSmall i j x hx).trans (min_le_left _ _)),hPhiPos x (hVsubset hx)⟩)
  refine ⟨Aper,Bper,hAper,hBper,hPeriodic,?_,hSmallPer,?_⟩
  · intro x hx
    have hClosed : x ∈ closedBox := by
      intro i
      exact ⟨(hVBox (hBackQ hx) i).1.le,(hVBox (hBackQ hx) i).2.le⟩
    have hOne : theta x = 1 := show x ∈ {z | theta z = 1} from interior_subset (hThetaOne hx)
    obtain ⟨hA,hB⟩ := hLocal x hClosed
    constructor
    · intro j
      rw [hA j,hOne,one_smul]
      abel
    · rw [hB,hOne,one_smul]
  · intro P
    obtain ⟨GS,GT,RL,RR,_,_,_,_,_,_,hLeft,hRight⟩ :=
      same_retained_signed_body_operator_has_two_riesz_parametrices epsilon hEpsilon
        Aper hAper (fun j n x => (hPeriodic n x).1 j)
        Bper hBper (fun n x => (hPeriodic n x).2) hSmallPer
    exact ⟨RL,RR,hLeft,hRight⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
