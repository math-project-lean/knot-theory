import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPeriodicRowIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeBoundsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryPhysicalSourceRead

/- Exact ordinary source return, supported forward row, and Fourier germs. -/

section OrdinaryReturnedFourierGermsBody

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
open OriginalASDMeasuredPRO002OrdinaryCompactHomCores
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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryReturnedFourierGerms
universe u
local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The given original native Hom return keeps the entire first germ of
its supplied Fourier field where the two actual outer cutoffs equal one.
The original chart and both cutoffs are retained in the literal tensor. -/
theorem same_actual_ordinary_return_keeps_the_literal_inner_first_germ
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor : P) (center : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
      (O : Set (Model 4)), IsOpen O →
    let e := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => center+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    let back := fun z : Model 4 => L.symm (z-center);
      coord '' O ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    ∀ (outer : P → ℝ) (eta : Model 4 → ℝ),
      (∀ z ∈ O,outer (qMap z) = eta (coord z)) →
    ∀ (B : Model 4 → BodyValue),
    let theta := fun z : Model 4 => eta z • affineBodyHomReturn L (B (back z))
    let T := tensorOfActualHom S.completion S.bundle
      (fun q => outer q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
        (fun q => theta (e q)) q)
    let F := fun z => affineBodyHomRead L
      (anchoredHomRead ASDAdjoint.AdjointModel anchor T (coord z))
    ∀ x ∈ O, (∀ᶠ z in 𝓝 x,eta (coord z) = 1) →
      F x = B x ∧ fderiv ℝ F x = fderiv ℝ B x := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor center L O hO e coord qMap back hOU outer eta hOuter B theta T F x hx hPlateau
  have hField (z : Model 4) (hz : z ∈ O) :
      F z = eta (coord z) • (eta (coord z) • B z) := by
    have hChart := hOU ⟨z,hz,rfl⟩
    have hEq : e (qMap z) = coord z := e.right_inv hChart.1
    have hBack : back (coord z) = z := by
      change L.symm (center+L z-center) = z
      rw [add_sub_cancel_left,L.symm_apply_apply]
    change affineBodyHomRead L (anchoredHomRead ASDAdjoint.AdjointModel anchor
      (tensorOfActualHom S.completion S.bundle
        (fun q => outer q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
          (fun q => theta (e q)) q)) (coord z)) = _
    rw [same_compact_hom_return_has_its_literal_original_ordinary_chart_read
      S anchor outer (fun q => theta (e q)) (coord z) hChart,map_smul]
    change outer (qMap z) • affineBodyHomRead L (theta (e (qMap z))) = _
    rw [hEq]
    change outer (qMap z) • affineBodyHomRead L
      (eta (coord z) • affineBodyHomReturn L (B (back (coord z)))) = _
    rw [map_smul,(same_affine_twelve_read_and_return_are_mutual_inverses L).2,
      hBack,hOuter z hz]
  have hGerm : F =ᶠ[𝓝 x] B := by
    filter_upwards [hO.mem_nhds hx,hPlateau] with z hz he
    rw [hField z hz,he,one_smul,one_smul]
  exact ⟨hGerm.eq_of_nhds,hGerm.fderiv_eq⟩

/-- The same completed first-order row, evaluated on a given returned
original core, is its literal Fourier differential on the inner plateau.
Only its already proved zero and derivative reads enter this identity. -/
theorem same_completed_ordinary_row_has_the_literal_plateau_value
    (O K : Set (Model 4))
    (Aphys Aper : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue)
    (Bphys Bper : Model 4 → BodyValue →L[ℝ] BodyValue)
    (hA : ∀ z ∈ K,∀ i,Aphys i z = Aper i z)
    (hB : ∀ z ∈ K,Bphys z = Bper z)
    (J0 : Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O))
    (JD : Fin 4 → Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O))
    (R : Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O))
    (F field : Model 4 → BodyValue)
    (hZero : (fun z => J0 z) =ᵐ[(volume : Measure (Model 4)).restrict O] F)
    (hFirst : ∀ i,(fun z => JD i z) =ᵐ[(volume : Measure (Model 4)).restrict O]
      fun z => fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ)))
    (hGerm : ∀ z ∈ K,F z = field z ∧ fderiv ℝ F z = fderiv ℝ field z)
    (hRow : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      R z = (∑ i : Fin 4,Aphys i z (JD i z)) + Bphys z (J0 z)) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,z ∈ K →
      R z = (∑ i : Fin 4,Aper i z (fderiv ℝ field z (EuclideanSpace.single i (1 : ℝ)))) +
        Bper z (field z) := by
  filter_upwards [hZero,Filter.eventually_all.mpr hFirst,hRow] with z hz hd hr
  intro hzK
  rw [hr,hz,(hGerm z hzK).1,hB z hzK]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hA z hzK i,hd i,(hGerm z hzK).2]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryReturnedFourierGerms
end

end OrdinaryReturnedFourierGermsBody

section OrdinaryActualReferenceForwardBody

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryPeriodicRowIdentification
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualReferenceForward
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The given actual target periodizer and the given source Riesz graph
intertwine the original reference on the prescribed native cutoff. The
outer scalar is removed only after its plateau is applied to the exact
support of the completed original zero and four derivative slots. -/
theorem same_original_ordinary_completed_rows_intertwine_the_given_target_periodizer
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (O K : Set (Model 4)) (hO : MeasurableSet O)
    (periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2)
    (hPeriodize : ∀ f,(fun z => periodize f z) =ᵐ[volume]
      fun z => O.indicator (fun q => f q) (physicalBoxRead z))
    (Pref : X →L[ℝ] Y) (M : X →L[ℝ] X)
    (J : X →L[ℝ] OrdinaryWindowL2 O)
    (D : Fin 4 → X →L[ℝ] OrdinaryWindowL2 O)
    (BS : X →L[ℝ] actualRieszFirstBodyGraph)
    (hZero : ∀ x,actualRieszFirstBodyValue (BS x) = periodize (J x))
    (hSlots : ∀ x i,(BS x : ActualFirstBodySpace).ofLp (some i) = periodize (D i x))
    (hSupport : ∀ x,∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      z ∉ K → J x z = 0 ∧ ∀ i,D i x z = 0)
    (Aphys Aper : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue)
    (Bphys Bper : Model 4 → BodyValue →L[ℝ] BodyValue)
    (hAper : ∀ i,Continuous (Aper i)) (hBper : Continuous Bper)
    (hA : ∀ z ∈ K,∀ i,Aper i z = Aphys i z)
    (hB : ∀ z ∈ K,Bper z = Bphys z)
    (Rlow Reta : Y →L[ℝ] OrdinaryWindowL2 O)
    (eta : Model 4 → ℝ) (hEta : ∀ z ∈ K,eta z = 1)
    (hReta : ∀ y,(fun z => Reta y z) =ᵐ[(volume : Measure (Model 4)).restrict O]
      fun z => eta z • Rlow y z)
    (hRow : ∀ x,∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      Rlow (Pref (M x)) z = (∑ i : Fin 4,Aphys i z (D i x z)) + Bphys z (J x z))
    (T : Y →L[ℝ] PeriodicBodyL2) (hT : T = periodize.comp Reta) :
    (actualPeriodicFirstBodyOperator Aper hAper Bper hBper).comp BS = T.comp (Pref.comp M) := by
  let Rcut := Rlow.comp (Pref.comp M)
  have hIntertwine := same_completed_physical_row_intertwines_the_original_periodic_operator
    O K hO periodize hPeriodize Aphys Aper Bphys Bper hAper hBper hA hB
      BS J D Rcut hZero hSlots hSupport hRow
  have hReturn : Reta.comp (Pref.comp M) = Rcut := by
    ext x : 1
    apply Lp.ext
    filter_upwards [hReta (Pref (M x)),hSupport x,hRow x] with z he hs hr
    change Reta (Pref (M x)) z = Rlow (Pref (M x)) z
    rw [he]
    by_cases hz : z ∈ K
    · rw [hEta z hz,one_smul]
    · have hRzero : Rlow (Pref (M x)) z = 0 := by
        rw [hr,(hs hz).1]
        simp only [(hs hz).2,map_zero,Finset.sum_const_zero,add_zero]
      rw [hRzero,smul_zero]
  rw [hT,ContinuousLinearMap.comp_assoc,hReturn]
  exact hIntertwine

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualReferenceForward
end

end OrdinaryActualReferenceForwardBody

section OrdinaryActualSourceRoundtripBody

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
open OriginalASDMeasuredPRO002OrdinaryCompactHomCores
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open OriginalASDMeasuredPRO002OrdinaryNativeRoundtrip
open OriginalASDMeasuredPRO002SameNativePhysicalRepresentative
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualSourceRoundtrip
universe u v
local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The original ordinary Riesz return, its actual Borel Hom zero read,
and its own source periodizer recover the prescribed original native
cutoff. The physical and coordinate outer cutoffs occur exactly as in the
native admission theorem, so their square is retained until the plateau
identity is applied to the original cutoff zero slot. -/
theorem same_actual_ordinary_read_and_return_recover_the_given_native_cutoff
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (anchor : P) (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
      (Q O : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      (fun z : Model 4 => L.symm (z-x0)) '' Q ⊆ O →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flatQ := (volume : Measure (Model 4)).restrict Q
    let flatO := (volume : Measure (Model 4)).restrict O
    let Native := originalNativeSobolevSubmodule S 1 1
    ∀ (eta : Model 4 → ℝ) (outer chi : P → ℝ), tsupport outer ⊆ V →
      (∀ z ∈ Q, outer (e.symm z) = eta z) →
      (∀ q, outer q * chi q = chi q) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (M : X →L[ℝ] X),
      (∀ x : X, (fun q => (IX (M x) : ASDLinearization.SourceSpace S.measure 1) 0 q)
        =ᵐ[S.measure] fun q => chi q • (IX x : ASDLinearization.SourceSpace S.measure 1) 0 q) →
    ∀ (J0 : X →L[ℝ] Lp BodyValue 2 flatO)
      (B : X →L[ℝ] actualRieszFirstBodyGraph)
      (read : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 flatO),
      (∀ f : PeriodicBodyL2, (fun z => read f z) =ᵐ[flatO]
        fun z => f (physicalToTorus z)) →
      (∀ x : X, read (actualRieszFirstBodyValue (B x)) = J0 (M x)) →
      (∀ (x : X) (T : ASDAdjoint.CovariantTensor S.bundle 1),
        (∀ q : P, CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q) =
            (IX (M x) : ASDLinearization.SourceSpace S.measure 1) 0 q) →
        (fun z => J0 (M x) z) =ᵐ[flatO] fun z =>
          affineBodyHomRead L (anchoredHomRead ASDAdjoint.AdjointModel anchor T (x0+L z))) →
    ∀ (J : actualRieszFirstBodyGraph →L[ℝ] Lp BodyHom 2 flatQ)
      (Rnative : actualRieszFirstBodyGraph →L[ℝ] Native)
      (R : actualRieszFirstBodyGraph →L[ℝ] X),
      (∀ u : actualRieszFirstBodyGraph, (fun z => J u z) =ᵐ[flatQ]
        fun z => eta z • affineBodyHomReturn L
          (actualRieszFirstBodyValue u (physicalToTorus (L.symm (z-x0))))) →
      (∀ u : actualRieszFirstBodyGraph,
        (fun q => (Rnative u : ASDDomains.JetSpace S.measure 1 1) 0 q) =ᵐ[S.measure]
          fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis
            (tensorOfActualHom S.completion S.bundle
              (fun p => outer p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
                (fun _ => J u (e q)) p) q)) →
      (∀ u, (IX (R u) : ASDLinearization.SourceSpace S.measure 1) =
        (Rnative u : ASDDomains.JetSpace S.measure 1 1)) →
      R.comp B = M := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro anchor x0 L Q O hQ hQU hQO e V flatQ flatO Native eta outer chi hOuterV
    hEta hPlateau SX hSX X _ _ IX M hM J0 B read hRead hGraph hForward
    J Rnative R hJ hR hTransfer
  obtain ⟨ret,hRet,hRetZero⟩ :=
    same_cutoff_hom_coordinates_have_the_original_pointwise_zero_return S anchor outer
  apply ContinuousLinearMap.ext
  intro x
  let native : Native := ⟨(IX (M x)).val,by
    change (IX (M x)).val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    rw [←hSX]
    exact (IX (M x)).property⟩
  obtain ⟨T,_,hT⟩ := same_original_native_vector_has_its_literal_physical_tensor
    S 1 1 (fun _ => 1) native
  have hNative (q : P) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q) =
          (IX (M x) : ASDLinearization.SourceSpace S.measure 1) 0 q := by
    simpa only [one_smul] using hT q
  have hLocal : (fun z => actualRieszFirstBodyValue (B x) (physicalToTorus z))
      =ᵐ[flatO] fun z =>
        affineBodyHomRead L (anchoredHomRead ASDAdjoint.AdjointModel anchor T (x0+L z)) := by
    have hr := hRead (actualRieszFirstBodyValue (B x))
    rw [hGraph x] at hr
    filter_upwards [hr,hForward x T hNative] with z hz hf
    exact hz.symm.trans hf
  have hPull :=
    (OriginalASDMeasuredPRO002ActualAxisCutoffRoundtrip.same_retained_inverse_affine_coordinate_preserves_restricted_null_sets
      x0 L Q O hQO).ae hLocal
  have hJNative : (fun z => J (B x) z) =ᵐ[flatQ] fun z =>
      outer (e.symm z) • anchoredHomRead ASDAdjoint.AdjointModel anchor T z := by
    filter_upwards [hJ (B x),hPull,ae_restrict_mem hQ.measurableSet] with z hj hp hz
    have hCoord : x0 + L (L.symm (z-x0)) = z := by
      rw [L.apply_symm_apply]
      abel
    rw [hj,hp,hCoord,
      (same_affine_twelve_read_and_return_are_mutual_inverses L).1,hEta z hz]
  have hRNative : (fun q => (Rnative (B x) : ASDDomains.JetSpace S.measure 1 1) 0 q)
      =ᵐ[S.measure] fun q => ret q (J (B x) (e q)) := by
    filter_upwards [hR (B x)] with q hq
    exact hq.trans (hRet q (J (B x) (e q))).symm
  have hOriginal : (fun q => (native : ASDDomains.JetSpace S.measure 1 1) 0 q)
      =ᵐ[S.measure] fun q => (outer q * outer q) •
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q) := by
    filter_upwards [hM x] with q hm
    change (IX (M x) : ASDLinearization.SourceSpace S.measure 1) 0 q = _
    rw [hNative q,hm,smul_smul]
    have hs : outer q * outer q * chi q = chi q := by
      rw [mul_assoc,hPlateau q,hPlateau q]
    rw [hs]
  have hSame : Rnative (B x) = native :=
    same_ordinary_coordinate_roundtrip_returns_the_original_native_product_cutoff
      S hGeom 1 anchor Q hQ hQU outer outer hOuterV ret hRet hRetZero T
        (J (B x)) hJNative (Rnative (B x)) native hRNative hOriginal
  apply IX.injective
  apply Subtype.ext
  change (IX (R (B x)) : ASDLinearization.SourceSpace S.measure 1) = _
  rw [hTransfer]
  exact congrArg (fun z : Native => z.val) hSame

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualSourceRoundtrip

end -- original noncomputable section
end OrdinaryActualSourceRoundtripBody
