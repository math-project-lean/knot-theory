import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeTensorZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyTargetAlgebra

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap Manifold Bundle
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002NativeTensorZeroRead
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

open private encode_coordinate from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates
open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
universe u

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
abbrev Tensor (p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
abbrev Coordinates (p : ℕ) := EuclideanSpace ℝ
  (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
local instance (p : ℕ) : NormedAddCommGroup (Tensor p) := ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (Tensor p) := ContinuousMultilinearMap.normedSpace

/-- The literal scalar column of the original twelve target coordinates. -/
def actualScalarTargetEncode : Tensor 0 →L[ℝ] BodyValue :=
  (colorInsertion 0).comp (actualFixedTensorEvaluation 0 Fin.elim0)

/-- The three actual self-dual pair columns, in the retained affine source
basis and with their original factor two. -/
def actualAffineTwoTargetEncode (L : V ≃L[ℝ] V) : Tensor 2 →L[ℝ] BodyValue :=
  ∑ j : Fin 3, (2 : ℝ) • (colorInsertion j.succ).comp
    (actualFixedTensorEvaluation 2
      ![L (EuclideanSpace.single (ASDGeometry.pairFirst (Fin.castAdd 3 j)) (1 : ℝ)),
        L (EuclideanSpace.single (ASDGeometry.pairSecond (Fin.castAdd 3 j)) (1 : ℝ))])

/-- The bounded native target read uses the very same color basis, scalar
sign and factor two as the retained signed target restoration. -/
theorem same_actual_affine_target_read_encodes_its_literal_restored_rows
    (L : V ≃L[ℝ] V) (y : TargetFull) :
    actualScalarTargetEncode (actualTargetAffineScalar L y) +
      actualAffineTwoTargetEncode L (actualTargetAffineTwo L y) =
        actualSignedTargetEncode y := by
  have hRead := same_actual_affine_target_restoration_has_the_original_pair_values L y
  have hCoordinate (T0 : Tensor 0) (T2 : Tensor 2) (a : Fin 3) (r : Fin 4) :
      (actualScalarTargetEncode T0 + actualAffineTwoTargetEncode L T2).ofLp (a,r) =
        Fin.cases ((actualTargetColor (T0 Fin.elim0)).ofLp a)
          (fun j : Fin 3 => 2 * (actualTargetColor (T2
            ![L (EuclideanSpace.single (ASDGeometry.pairFirst (Fin.castAdd 3 j)) (1 : ℝ)),
              L (EuclideanSpace.single (ASDGeometry.pairSecond (Fin.castAdd 3 j)) (1 : ℝ))])).ofLp a) r := by
    fin_cases r <;>
      simp [actualScalarTargetEncode,actualAffineTwoTargetEncode,
        ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,
        euclidean_sum_apply,colorInsertion,actualFixedTensorEvaluation,
        actualTargetColor,Fin.sum_univ_succ] <;> rfl
  apply PiLp.ext
  rintro ⟨a,r⟩
  rw [hCoordinate,actualSignedTargetEncode,encode_coordinate]
  refine Fin.cases ?_ (fun j => ?_) r
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z.ofLp a) hRead.1
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) * z.ofLp a)
      (hRead.2 (Fin.castAdd 3 j))

/-- The same actual order-one target has a bounded cutoff read into the
whole original periodic twelve-coordinate target. Both rank-zero native
components are read at order zero. The conclusion keeps their exact native
zero slots and the retained affine Haar chart and scalar cutoff. -/
theorem same_original_target_has_its_actual_affine_periodic_cutoff_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (s : Completion.Surface disk) (x0 : V) (L : V ≃L[ℝ] V),
      0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
      Measure.map (fun x : V => x0+L x) (volume : Measure V) =
        ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
    ∀ (Q : Set V), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
      Q ⊆ (fun x : V => x0+L x) '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    ∀ (chi : V → ℝ), ContDiff ℝ ∞ chi → tsupport chi ⊆ Q →
    ∀ (coord0 : Tensor 0 ≃L[ℝ] Coordinates 0) (coord2 : Tensor 2 ≃L[ℝ] Coordinates 2),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let chart := fun z : PeriodicBodyTorus => x0+L (physicalBoxRead z)
      let back := fun x : V => physicalToTorus (L.symm (x-x0))
      ∃ (J0 : TY →L[ℝ] Lp (Coordinates 0) 2 flat)
        (J2 : TY →L[ℝ] Lp (Coordinates 2) 2 flat)
        (tIn : TY →L[ℝ] PeriodicBodyL2),
        (∀ y : TY,
          (fun z : Z => (WithLp.ofLp y.val).1 0 (pc z)) =ᵐ[cover]
            fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 y z.val)))) ∧
        (∀ y : TY,
          (fun z : Z => (WithLp.ofLp y.val).2 0 (pc z)) =ᵐ[cover]
            fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 y z.val)))) ∧
        (∀ y : TY, (fun x => tIn y (back x)) =ᵐ[flat]
          fun x => chi x •
            (actualScalarTargetEncode (coord0.symm (J0 y x)) +
              actualAffineTwoTargetEncode L (coord2.symm (J2 y x)))) ∧
        (∀ y : TY, ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus),
          chart z ∉ Q → tIn y z = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY s x0 L hJac hMap Q hQ hQU hInv hBox chi hChi hChiSupport coord0 coord2
  intro C Z pc flat rho cover chart back
  let X0 := originalNativeSobolevSubmodule S 0 0
  let X2 := originalNativeSobolevSubmodule S 2 0
  have hX0 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 0
  have hX2 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 0
  let Y0 : TY →L[ℝ] X0 :=
    ((actualOriginalTargetScalarJetProjection S 1).comp TY.subtypeL).codRestrict X0 (fun y => by
      change (WithLp.ofLp y.val).1 ∈ (X0 : Set _)
      rw [hX0]
      apply actual_original_target_scalar_jet_mem_sobolev_set S 1 y.val
      rw [←hTY]
      exact y.property)
  let Y2 : TY →L[ℝ] X2 :=
    ((actualOriginalTargetTwoFormJetProjection S 1).comp TY.subtypeL).codRestrict X2 (fun y => by
      change (WithLp.ofLp y.val).2 ∈ (X2 : Set _)
      rw [hX2]
      apply actual_original_target_two_form_jet_mem_sobolev_set S 1 y.val
      rw [←hTY]
      exact y.property)
  obtain ⟨R0,hCore0,hZero0⟩ := same_native_tensor_has_the_actual_flat_full_cover_zero_read
    S hGeom hP s 0 0 Q hQ hQU hInv coord0
  obtain ⟨R2,hCore2,hZero2⟩ := same_native_tensor_has_the_actual_flat_full_cover_zero_read
    S hGeom hP s 2 0 Q hQ hQU hInv coord2
  let J0 := R0.comp Y0
  let J2 := R2.comp Y2
  let E0 := actualScalarTargetEncode.comp coord0.symm.toContinuousLinearMap
  let E2 := (actualAffineTwoTargetEncode L).comp coord2.symm.toContinuousLinearMap
  let F : TY →L[ℝ] Lp BodyValue 2 flat :=
    (E0.compLpL 2 flat).comp J0 + (E2.compLpL 2 flat).comp J2
  have hF (y : TY) : (fun x => F y x) =ᵐ[flat]
      fun x => actualScalarTargetEncode (coord0.symm (J0 y x)) +
        actualAffineTwoTargetEncode L (coord2.symm (J2 y x)) := by
    filter_upwards [Lp.coeFn_add (E0.compLpL 2 flat (J0 y)) (E2.compLpL 2 flat (J2 y)),
      E0.coeFn_compLpL (J0 y),E2.coeFn_compLpL (J2 y)] with x hs h0 h2
    change (E0.compLpL 2 flat (J0 y) + E2.compLpL 2 flat (J2 y)) x = _
    rw [hs]
    simp only [Pi.add_apply]
    rw [h0,h2]
    rfl
  have hChiCompact : HasCompactSupport chi := hQ.of_isClosed_subset (isClosed_tsupport chi) hChiSupport
  let M := compactScalarL2 (F := BodyValue) flat chi hChi.continuous hChiCompact
  obtain ⟨hEmb,hMP,hLeft,hRight,read,ret,hRead,hRet,hRetNorm,hReadNorm,hReadRet,hRetRead⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      BodyValue x0 L hJac hMap Q hQ hBox
  let tIn := ret.comp (M.comp F)
  refine ⟨J0,J2,tIn,?_,?_,?_,?_⟩
  · intro y
    exact hZero0 (Y0 y)
  · intro y
    exact hZero2 (Y2 y)
  · intro y
    have hBack : read (tIn y) = M (F y) :=
      congrArg (fun A : Lp BodyValue 2 flat →L[ℝ] Lp BodyValue 2 flat => A (M (F y))) hReadRet
    filter_upwards [hRead (tIn y),compactScalarL2_value flat chi hChi.continuous hChiCompact (F y),hF y]
      with x hr hm hf
    calc
      tIn y (back x) = read (tIn y) x := hr.symm
      _ = M (F y) x := congrArg (fun f : Lp BodyValue 2 flat => f x) hBack
      _ = _ := by rw [hm,hf]
  · intro y
    have hr : (fun z => tIn y z) =ᵐ[(volume : Measure PeriodicBodyTorus)]
        (chart ⁻¹' Q).indicator (fun z => M (F y) (chart z)) := hRet (M (F y))
    filter_upwards [hr] with z hz
    intro hq
    rw [hz]
    exact Set.indicator_of_notMem hq _

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
