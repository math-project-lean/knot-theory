import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 120000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisCutoffRoundtrip
universe u v

abbrev V := Model 4
abbrev OneTensor := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel

/-- The forward and return use the same retained affine linear map in the
opposite tensor slots. This is an equality of the full rank-one tensor. -/
theorem same_retained_affine_tensor_read_and_return_are_inverse
    (L : V ≃L[ℝ] V) (a : ℝ) (T : OneTensor) :
    let forward : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
    let backward : BodyValue →L[ℝ] OneTensor :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
    backward (forward (a • tensorBodyRead T)) = a • T := by
  intro forward backward
  rw [map_smul,map_smul]
  apply congrArg (a • ·)
  change (tensorBodyReturn (tensorBodyRead
    ((tensorBodyReturn (tensorBodyRead T)).compContinuousLinearMap
      (fun _ : Fin 1 => L.toContinuousLinearMap)))).compContinuousLinearMap
        (fun _ : Fin 1 => L.symm.toContinuousLinearMap) = T
  rw [tensorBodyReturn_read,tensorBodyReturn_read]
  apply ContinuousMultilinearMap.ext
  intro w
  change T (fun j => L (L.symm (w j))) = T w
  simp only [L.apply_symm_apply]

/-- The literal inverse affine coordinate transfers the actual restricted
Lebesgue null sets. Its absolute determinant comes from the original affine
coordinate theorem. -/
theorem same_retained_inverse_affine_coordinate_preserves_restricted_null_sets
    (x0 : V) (L : V ≃L[ℝ] V) (Q O : Set V)
    (hQO : (fun x : V => L.symm (x-x0)) '' Q ⊆ O) :
    Measure.QuasiMeasurePreserving (fun x : V => L.symm (x-x0))
      ((volume : Measure V).restrict Q) ((volume : Measure V).restrict O) := by
  let center := -(L.symm x0)
  have hBack : (fun x : V => L.symm (x-x0)) =
      (actualAffineCoordinateEquiv center L.symm : V → V) := by
    funext x
    change L.symm (x-x0) = -(L.symm x0) + L.symm x
    rw [map_sub]
    abel
  have hAll : Measure.QuasiMeasurePreserving (fun x : V => L.symm (x-x0))
      (volume : Measure V) volume := by
    rw [hBack]
    refine ⟨(actualAffineCoordinateEquiv center L.symm).continuous.measurable,?_⟩
    rw [same_affine_coordinate_pushes_volume_by_its_original_determinant]
    exact Measure.smul_absolutelyContinuous
  exact hAll.restrict (fun x hx => hQO ⟨x,hx,rfl⟩)

/-- A given source forward graph has the same twelve coefficient values on
the actual physical cover. This uses its literal periodic read, not a new
choice of a Fourier representative. -/
theorem same_given_periodic_forward_read_has_its_literal_physical_values
    (x0 : V) (L : V ≃L[ℝ] V) (Q O : Set V)
    (hQO : (fun x : V => L.symm (x-x0)) '' Q ⊆ O)
    (read : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 ((volume : Measure V).restrict O))
    (hRead : ∀ f : PeriodicBodyL2,
      (fun x => read f x) =ᵐ[(volume : Measure V).restrict O]
        fun x => f (physicalToTorus x))
    (u : actualRieszFirstBodyGraph) (J : Lp BodyValue 2 (volume : Measure V))
    (hGraph : read (actualRieszFirstBodyValue u) = restrictBodyL2 O J)
    (f : V → BodyValue) (hJ : (fun x => J x) =ᵐ[volume] f) :
    (fun x => actualRieszFirstBodyValue u (physicalToTorus (L.symm (x-x0))))
      =ᵐ[(volume : Measure V).restrict Q] fun x => f (L.symm (x-x0)) := by
  have hLocal : (fun x => actualRieszFirstBodyValue u (physicalToTorus x))
      =ᵐ[(volume : Measure V).restrict O] f := by
    have hr := hRead (actualRieszFirstBodyValue u)
    rw [hGraph] at hr
    filter_upwards [hr,restrictBodyL2_value O J,ae_restrict_of_ae hJ] with x hx hres hj
    exact hx.symm.trans (hres.trans hj)
  exact (same_retained_inverse_affine_coordinate_preserves_restricted_null_sets
    x0 L Q O hQO).ae hLocal

/-- On the actual native tensor, the finite deck average is the identity.
The retained inner cutoff is deck invariant and the outer cutoff is one on
its nonzero set. Both facts are used pointwise on the same retained Q. -/
theorem same_actual_orbifold_tensor_and_retained_plateau_survive_the_deck_average
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      ∀ {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
        (coord : Fc ≃L[ℝ] A)
        (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
          (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      ∀ (Rho : Gamma →* (A ≃ₗᵢ[ℝ] A)),
      (∀ g : Gamma, ∃ j : ℤ,
        (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
        (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) →
      (∀ (g : Gamma) (T : Fc), Rho g (coord T) = coord
        (g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      ∀ (Q : Set V), Q ⊆ U →
      (∀ g : Gamma, MapsTo ((D g).symm : V → V) Q Q) →
      ∀ (chi eta : V → ℝ),
      (∀ (g : Gamma) (x : V), x ∈ Q → chi ((D g).symm x) = chi x) →
      (∀ x ∈ Q, eta x * chi x = chi x) →
      ∀ (T : originalChartSmoothTensors S.bundle C p),
      let theta := originalOrbifoldTensorLift S.bundle C p T.val T.property
      ∀ x ∈ Q, deckSmoothAverage D Rho
        (fun z => eta z • coord (chi z • theta z)) x = chi x • coord (theta x) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p C U Fc A _ _ coord Gamma _ D Rho hActual hAction Q hQU hInv
    chi eta hChi hPlateau T theta x hx
  have hEach (g : Gamma) : deckSmoothAction D Rho g
      (fun z => eta z • coord (chi z • theta z)) x = chi x • coord (theta x) := by
    obtain ⟨j,hD,hRho⟩ := hActual g
    have hPre : (D g).symm x ∈ Q := hInv g hx
    have hDeckFun : ASDAdjoint.deckCoordinates ν j =
        (g.val.1.toContinuousLinearEquiv.toContinuousLinearMap : V → V) :=
      funext (fun z => (hD z).symm)
    have hCov : theta x =
        g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          ((theta ((D g).symm x)).compContinuousLinearMap (fun _ =>
            g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
      apply ContinuousMultilinearMap.ext
      intro w
      have h := original_orbifold_tensor_lift_deck S.bundle C p T.val T.property j
        ((D g).symm x) (hQU hPre) (fun o => g.val.1.symm (w o))
      rw [hDeckFun,g.val.1.toContinuousLinearEquiv.toContinuousLinearMap.fderiv] at h
      change theta (g.val.1 (g.val.1.symm x))
        (fun o => g.val.1 (g.val.1.symm (w o))) =
          C.isotropy j (theta ((D g).symm x) (fun o => g.val.1.symm (w o))) at h
      change theta x w = g.val.2
        (theta ((D g).symm x) (fun o => g.val.1.symm (w o)))
      simpa only [LinearIsometryEquiv.apply_symm_apply,hRho] using h
    change Rho g (eta ((D g).symm x) • coord
      (chi ((D g).symm x) • theta ((D g).symm x))) = _
    simp only [map_smul]
    rw [smul_smul,hPlateau _ hPre,hAction,←hCov,hChi g x hx]
  have hCard : (Fintype.card Gamma : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card Gamma : ℝ)⁻¹ •
    ∑ g : Gamma, deckSmoothAction D Rho g
      (fun z => eta z • coord (chi z • theta z)) x = _
  simp only [hEach,Finset.sum_const,Finset.card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hCard,one_smul]

/-- The smooth tensor used by the actual source forward reader is exactly
the original finite core coefficient tensor at order zero. -/
theorem same_source_coefficient_forward_tensor_has_the_original_native_zero_slot
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (s : Completion.Surface disk)
      (c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 →₀ ℝ),
      let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
      (fun q => (IX (actualOriginalSourceCoefficientMap S 1 SX hSX X IX c) :
          ASDLinearization.SourceSpace S.measure 1) 0 q) =ᵐ[S.measure]
        fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T.val q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro SX hSX X _ _ IX s c T
  rw [actual_original_source_coefficient_jet_value]
  have h := actual_original_core_coefficient_jet_zero_ae S s 1 1 c
  have hT : T.val = (actualOriginalCoreCoefficientChartTensor S s 1 1 c).val := by
    change (actualOriginalNativeSmoothJetLinear S 1 0
      (actualOriginalCoreCoefficientNativeSmoothTensor S 1 1 c)).val = _
    exact actual_original_core_coefficient_native_smooth_tensor_value S 1 1 s c
  filter_upwards [h] with q hq
  rw [hq,hT]
  exact actual_original_native_zero_jet_readout S 1
    (actualOriginalCoreCoefficientChartTensor S s 1 1 c).val q

/-- The original source coefficient tensor and the literal cutoff cover
read identify a given bounded native return with the given native cutoff.
The proof uses the same SourceSet, its own dense coefficients, and the
original zero-jet faithfulness theorem. -/
theorem same_literal_native_cutoff_cover_read_identifies_the_given_bounded_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (Q : Set V), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
    let C := S.atlas.charts s
    let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
    let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
    let Phys : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
    let A := EuclideanSpace ℝ
      (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1)
    let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let cover := (Measure.comap (Subtype.val : Z → V)
      ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
        (Subtype.val ⁻¹' Q)
    let Native := originalNativeSobolevSubmodule S 1 1
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (coord : OneTensor ≃L[ℝ] A)
      (chi : V → ℝ) (chiPhys : ASDGeometry.Complement S.completion → ℝ)
      (hChi : ∀ z : Z, chi z.val = chiPhys (pc z))
      (hChiOutside : ∀ q, q ∉ Phys → chiPhys q = 0)
      (R : X →L[ℝ] Native) (M : X →L[ℝ] X)
      (transfer : Native →L[ℝ] X)
      (hTransfer : ∀ x : Native,
        (IX (transfer x) : ASDLinearization.SourceSpace S.measure 1) = x.val)
      (hOutside : ∀ x : X, ∀ᵐ q ∂S.measure, q ∉ Phys →
        (R x : ASDDomains.JetSpace S.measure 1 1) 0 q = 0)
      (hM : ∀ x : X,
        (fun q => (IX (M x) : ASDLinearization.SourceSpace S.measure 1) 0 q) =ᵐ[S.measure]
          fun q => chiPhys q • (IX x : ASDLinearization.SourceSpace S.measure 1) 0 q),
      let dense := actualOriginalSourceCoefficientMap S 1 SX hSX X IX
      (∀ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →₀ ℝ,
        let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
        let theta := originalOrbifoldTensorLift S.bundle C 1 T.val T.property
        (fun z : Z => (R (dense c) : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 1
              (coord.symm (chi z.val • coord (theta z.val))))) →
      transfer.comp R = M := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s Q hQ hQU hInv C Z pc phi Phys A rho cover Native SX hSX X _ _ IX
    coord chi chiPhys hChi hChiOutside R M transfer hTransfer hOutside hM dense hR
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,hCover,_⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  obtain ⟨ret,hRet⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s 1 coord
  have hCore (c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1 →₀ ℝ) :
      transfer (R (dense c)) = M (dense c) := by
    let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
    let theta := originalOrbifoldTensorLift S.bundle C 1 T.val T.property
    have hNative := same_source_coefficient_forward_tensor_has_the_original_native_zero_slot
      S hGeom hP SX hSX X IX s c
    have hPoint (z : Z) : ret z (coord (theta z.val)) =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis (T.val (pc z)) := by
      rw [hRet,coord.symm_apply_apply]
      exact congrArg
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis)
        (same_literal_full_cover_read_returns_the_original_tensor_at_its_point
          S hGeom s 1 T.val theta
          (original_orbifold_tensor_lift_value S.bundle C 1 T.val T.property) z)
    let y : Native := ⟨(IX (M (dense c))).val,by
      change (IX (M (dense c))).val ∈
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1
      rw [←hSX]
      exact (IX (M (dense c))).property⟩
    have hSame : R (dense c) = y := by
      apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 1 hGeom.volume
      apply same_original_zero_reads_on_saturated_cover_and_complement_are_equal
        S hGeom hP s Q hQ hQU hSat 1
      · filter_upwards [hR c,hCover.ae hNative,hCover.ae (hM (dense c))] with z hr hn hm
        change (R (dense c) : ASDDomains.JetSpace S.measure 1 1) 0 (pc z) =
          (IX (M (dense c)) : ASDLinearization.SourceSpace S.measure 1) 0 (pc z)
        have hr' : (R (dense c) : ASDDomains.JetSpace S.measure 1 1) 0 (pc z) =
            ret z (chi z.val • coord (theta z.val)) :=
          hr.trans (hRet z (chi z.val • coord (theta z.val))).symm
        change (IX (dense c) : ASDLinearization.SourceSpace S.measure 1) 0 (pc z) =
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis (T.val (pc z)) at hn
        change (IX (M (dense c)) : ASDLinearization.SourceSpace S.measure 1) 0 (pc z) =
          chiPhys (pc z) • (IX (dense c) : ASDLinearization.SourceSpace S.measure 1) 0 (pc z) at hm
        calc
          _ = ret z (chi z.val • coord (theta z.val)) := hr'
          _ = chi z.val • ret z (coord (theta z.val)) := (ret z).map_smul _ _
          _ = chi z.val • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric (pc z) ASDDomains.coefficientBasis (T.val (pc z)) :=
            congrArg (chi z.val • ·) (hPoint z)
          _ = chiPhys (pc z) •
              (IX (dense c) : ASDLinearization.SourceSpace S.measure 1) 0 (pc z) := by
            rw [hChi z,hn]
          _ = _ := hm.symm
      · filter_upwards [hOutside (dense c),hM (dense c)] with q hr hm
        intro hq
        change (R (dense c) : ASDDomains.JetSpace S.measure 1 1) 0 q =
          (IX (M (dense c)) : ASDLinearization.SourceSpace S.measure 1) 0 q
        rw [hr hq,hm,hChiOutside q hq,zero_smul]
    apply IX.injective
    apply Subtype.ext
    rw [hTransfer]
    exact congrArg (fun z : Native => z.val) hSame
  apply ContinuousLinearMap.ext
  exact congrFun ((actual_original_source_coefficient_denseRange S 1 SX hSX X IX).equalizer
    (transfer.comp R).continuous M.continuous (funext hCore))

/-- The given actual affine source reader and native Fourier return compose
to the same original cutoff. Every matrix, cutoff, group action and reader
in the conclusion is the one supplied in the hypotheses; no native return
or Fourier graph is selected again. -/
theorem same_actual_affine_forward_and_native_return_reconstruct_the_original_cutoff
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (x0 : V) (L : V ≃L[ℝ] V) (Q O : Set V),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      ((fun x : V => L.symm (x-x0)) '' Q ⊆ O) →
      (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
    let C := S.atlas.charts s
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
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (coord : OneTensor ≃L[ℝ] A)
      (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
    let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
    ∀ (Rho : Gamma →* (A ≃ₗᵢ[ℝ] A)),
      (∀ g : Gamma, ∃ j : ℤ,
        (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
        (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) →
      (∀ (g : Gamma) (T : OneTensor), Rho g (coord T) = coord
        (g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ g : Gamma, MapsTo ((D g).symm : V → V) Q Q) →
      (∀ g : Gamma, MeasurePreserving ((D g).symm : V → V) flat flat) →
    ∀ (chi eta : V → ℝ) (chiPhys : ASDGeometry.Complement S.completion → ℝ),
      (∀ z : Z, chi z.val = chiPhys (pc z)) →
      (∀ q, q ∉ Phys → chiPhys q = 0) →
      (∀ (g : Gamma) (x : V), x ∈ Q → chi ((D g).symm x) = chi x) →
      (∀ x ∈ Q, eta x * chi x = chi x) →
    let forward : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
    let backward : BodyValue →L[ℝ] OneTensor :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
    let dense := actualOriginalSourceCoefficientMap S 1 SX hSX X IX
    ∀ (J0 : X →L[ℝ] Lp BodyValue 2 (volume : Measure V))
      (read : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 ((volume : Measure V).restrict O))
      (B : X →L[ℝ] actualRieszFirstBodyGraph)
      (J : actualRieszFirstBodyGraph →L[ℝ] Lp A 2 flat)
      (R : actualRieszFirstBodyGraph →L[ℝ] Native)
      (M : X →L[ℝ] X) (transfer : Native →L[ℝ] X),
      (∀ f : PeriodicBodyL2,
        (fun x => read f x) =ᵐ[(volume : Measure V).restrict O]
          fun x => f (physicalToTorus x)) →
      (∀ x : X, read (actualRieszFirstBodyValue (B x)) = restrictBodyL2 O (J0 x)) →
      (∀ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →₀ ℝ,
        let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
        let theta := originalOrbifoldTensorLift S.bundle C 1 T.val T.property
        (fun x => J0 (dense c) x) =ᵐ[volume]
          fun x => forward (chi (x0+L x) • tensorBodyRead (theta (x0+L x)))) →
      (∀ u : actualRieszFirstBodyGraph,
        (fun x => J u x) =ᵐ[flat] deckSmoothAverage D Rho
          (fun x => eta x • coord
            (backward (actualRieszFirstBodyValue u (physicalToTorus (L.symm (x-x0))))))) →
      (∀ u : actualRieszFirstBodyGraph, ∀ᵐ q ∂S.measure, q ∉ Phys →
        (R u : ASDDomains.JetSpace S.measure 1 1) 0 q = 0) →
      (∀ u : actualRieszFirstBodyGraph,
        (fun z : Z => (R u : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 1 (coord.symm (J u z.val)))) →
      (∀ x : X,
        (fun q => (IX (M x) : ASDLinearization.SourceSpace S.measure 1) 0 q) =ᵐ[S.measure]
          fun q => chiPhys q • (IX x : ASDLinearization.SourceSpace S.measure 1) 0 q) →
      (∀ x : Native, (IX (transfer x) : ASDLinearization.SourceSpace S.measure 1) = x.val) →
      transfer.comp (R.comp B) = M := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s x0 L Q O hQ hQU hQO hInv C Z pc phi Phys A flat rho cover Native
    SX hSX X _ _ IX coord Gamma _ D Rho hActual hAction hInvGroup hMP
    chi eta chiPhys hChi hChiOutside hChiInv hPlateau forward backward dense
    J0 read B J R M transfer hRead hGraph hSource hJ hOutside hR hM hTransfer
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,_,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  apply same_literal_native_cutoff_cover_read_identifies_the_given_bounded_return
    S hGeom hP s Q hQ hQU hInv SX hSX X IX coord chi chiPhys hChi hChiOutside
    (R.comp B) M transfer hTransfer (fun x => hOutside (B x)) hM
  intro c
  let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
  let theta := originalOrbifoldTensorLift S.bundle C 1 T.val T.property
  let f := fun x : V => forward (chi (x0+L x) • tensorBodyRead (theta (x0+L x)))
  have hBF := same_given_periodic_forward_read_has_its_literal_physical_values
    x0 L Q O hQO read hRead (B (dense c)) (J0 (dense c)) (hGraph (dense c)) f (hSource c)
  have hCoord (x : V) : x0+L (L.symm (x-x0)) = x := by
    rw [L.apply_symm_apply]
    abel
  have hBase : (fun x : V => eta x • coord
      (backward (actualRieszFirstBodyValue (B (dense c))
        (physicalToTorus (L.symm (x-x0)))))) =ᵐ[flat]
      fun x => eta x • coord (chi x • theta x) := by
    filter_upwards [hBF] with x hx
    rw [hx]
    change eta x • coord (backward (forward
      (chi (x0+L (L.symm (x-x0))) • tensorBodyRead (theta (x0+L (L.symm (x-x0))))))) = _
    rw [hCoord x,same_retained_affine_tensor_read_and_return_are_inverse]
  have hJCut : (fun x => J (B (dense c)) x) =ᵐ[flat]
      fun x => chi x • coord (theta x) := by
    filter_upwards [hJ (B (dense c)),ae_all_iff.mpr (fun g : Gamma =>
      (hMP g).quasiMeasurePreserving.ae hBase),ae_restrict_mem hQ.measurableSet]
      with x hj hbase hxQ
    rw [hj]
    calc
      _ = deckSmoothAverage D Rho (fun z => eta z • coord (chi z • theta z)) x := by
        apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
        apply Finset.sum_congr rfl
        intro g _
        exact congrArg (Rho g) (hbase g)
      _ = chi x • coord (theta x) :=
        same_actual_orbifold_tensor_and_retained_plateau_survive_the_deck_average
          S s 1 coord Gamma Rho hActual hAction Q hQU hInvGroup
          chi eta hChiInv hPlateau T x hxQ
  filter_upwards [hR (B (dense c)),hSub.ae hJCut] with z hr hj
  change (R (B (dense c)) : ASDDomains.JetSpace S.measure 1 1) 0 (pc z) = _
  rw [hr,hj]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisCutoffRoundtrip
