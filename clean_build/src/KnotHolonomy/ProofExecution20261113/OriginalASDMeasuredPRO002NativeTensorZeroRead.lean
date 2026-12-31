import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeSelectedCoverZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeTensorZeroRead
universe u

local instance (p : ℕ) : NormedAddCommGroup (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- The unchanged pointwise physical tensor return, named once so its full
Raw-dependent type is elaborated independently of completed-read quantifiers. -/
def sameActualNativeCoverPointReturn
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ),
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      ∀ coord : Fc ≃L[ℝ] A,
        ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart →
          A → CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p Fc A coord z a
  exact CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
    S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
    ASDDomains.coefficientBasis
    (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm a))

/-- Literal original zero-read equality on the same retained cover measure.
This abbreviation is a named version of the unchanged pointwise proposition. -/
def SameActualNativeFlatZeroRead
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ) (Q : Set (Model 4)),
      let C := S.atlas.charts s
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let flat := (volume : Measure (Model 4)).restrict Q
      ∀ (coord : Fc ≃L[ℝ] A)
        (J : originalNativeSobolevSubmodule S p k →L[ℝ] Lp A 2 flat), Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k Q C Fc A flat coord J
  let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
  let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
  let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let cover := (Measure.comap (Subtype.val : Z → Model 4)
    ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
      (Subtype.val ⁻¹' Q)
  exact ∀ x : originalNativeSobolevSubmodule S p k,
    (fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
      fun z : Z => sameActualNativeCoverPointReturn S hGeom s p coord z (J x z.val)

/-- On the same retained invariant compact cover, the bounded zero read has
the literal physical native zero slot. No choice of an unrelated adapted
chart and no higher target derivative are required. -/
def SameNativeTensorFlatFullCoverZeroReadExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ) (Q : Set (Model 4)),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : Model 4), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
      let C := S.atlas.charts s
      let V := Model 4
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let Native := originalNativeSobolevSubmodule S p k
      ∀ coord : Fc ≃L[ℝ] A,
        ∃ J : Native →L[ℝ] Lp A 2 flat,
          (∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
            (fun z => J (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k a) z) =ᵐ[flat]
              coord ∘ originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s)) ∧
          SameActualNativeFlatZeroRead S hGeom s p k Q coord J

#eval IO.eprintln "V004 native zero: full expected type elaborated"

theorem same_native_tensor_has_the_actual_flat_full_cover_zero_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    SameNativeTensorFlatFullCoverZeroReadExpected S hGeom hP := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k Q hQ hQU hInv C V Fc A Z pc flat rho cover Native coord
  obtain ⟨raw,hRaw,hRawCore⟩ :=
    same_native_tensor_has_the_bounded_literal_selected_cover_zero_read
      S hGeom hP s p k Q hQ hQU
  let flatRaw : Native →L[ℝ] Lp Fc 2 flat :=
    (actualOriginalCoverDensityToVolume S hGeom s Q hQ).comp raw
  let J : Native →L[ℝ] Lp A 2 flat := (coord.toContinuousLinearMap.compLpL 2 flat).comp flatRaw
  have hCore (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
      (fun z => J (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a) z) =ᵐ[flat]
        coord ∘ originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s) := by
    let aN : Native := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k a
    have hRawA : raw aN = actualOriginalCoreSelectedCoverLp S hGeom s hP Q hQ hQU p k a :=
      hRawCore a
    have hLift := (actual_original_cover_density_base_absolutelyContinuous S hGeom s Q hQ).ae_eq
      (actual_original_core_selected_cover_Lp_value S hGeom s hP Q hQ hQU p k a)
    filter_upwards [coord.toContinuousLinearMap.coeFn_compLpL (flatRaw aN),
      actual_original_cover_density_to_volume_value S hGeom s Q hQ (raw aN),hLift]
      with z hc hf hl
    change (coord.toContinuousLinearMap.compLpL 2 flat (flatRaw aN)) z = _
    rw [hc]
    change coord (actualOriginalCoverDensityToVolume S hGeom s Q hQ (raw aN) z) = _
    rw [hf,hRawA,hl]
    rfl
  refine ⟨J,hCore,?_⟩
  obtain ⟨ret,hRet⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s p coord
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,hCover,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hLiteral : ∀ x : Native,
      (fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
        fun z => ret z (J x z.val) := by
    intro x
    exact same_continuous_completed_cover_read_returns_each_original_native_zero_slot
      S hGeom s p k coord ret hRet flat cover hCover hSub J J.continuous
      (fun a => ⟨originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s),
        original_orbifold_tensor_lift_value S.bundle C p a.val.val (a.property s),hCore a⟩) x
  have hPoint : ∀ (z : Z) (a : A),
      ret z a = sameActualNativeCoverPointReturn S hGeom s p coord z a := hRet
  intro x
  filter_upwards [hLiteral x] with z hz
  exact hz.trans (hPoint z (J x z.val))

#eval IO.eprintln "V004 native zero: original full-cover proof elaborated"

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeTensorZeroRead
