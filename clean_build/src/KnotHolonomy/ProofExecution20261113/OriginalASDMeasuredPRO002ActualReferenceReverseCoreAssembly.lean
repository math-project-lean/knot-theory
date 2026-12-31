import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002UniformFullAxisCores
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisTensorL2Assembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisDenseCoreReturnUnit.lean -/
section
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002UniformFullAxisCores
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisDenseCoreReturn
universe u

/-- If a completed native return has the same compact smooth equivariant
cover zero read, it is precisely the original core of that same descended
tensor. The actual measured frame supplies this core at every rank and order;
no native admission is left as a premise. -/
theorem actual_source_frames_identify_the_same_smooth_axis_return_with_its_original_core
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ) (Q : Set (Model 4)),
      IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) z, z ∈ Q → ASDAdjoint.deckCoordinates nu j z ∈ Q) →
    let C := S.atlas.charts s
    let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
    let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
    let phi := ASDGeometry.uniformizingMap S.completion nu C.chart
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let cover := (Measure.comap (Subtype.val : Z → Model 4)
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
        (Subtype.val ⁻¹' Q)
    let Native := originalNativeSobolevSubmodule S p k
    ∀ theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel,
      ContDiff ℝ ∞ theta → tsupport theta ⊆ Q →
      (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
        theta (ASDAdjoint.deckCoordinates nu j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
            C.isotropy j (theta z v)) →
    ∀ x : Native,
      (∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
        (x : ASDDomains.JetSpace S.measure p k) 0 q = 0) →
      ((fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val))) →
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k,
        b.val.val = actualOriginalCoverTensorDescend S hGeom s p theta ∧
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k b : Native) = x := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k Q hQ hQU hInv C Z pc phi rho cover Native
  intro theta hTheta hSupport hDeck x hOutside hRead
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨coord,hCoord,hUniform⟩ :=
    actual_source_frames_supply_uniform_native_full_axis_core_bounds S hFrame hGeom s p
  obtain ⟨N,hN,hNtop,hCore⟩ := hUniform k Q hQ hQU hSat
  obtain ⟨b,hTensor,hLiteral,hZero,hBound⟩ := hCore theta hTheta hSupport hDeck
  refine ⟨b,hTensor,?_⟩
  obtain ⟨_,hCover,_⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hNativeRead :
      (fun q => (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k b) (0 : Fin (k+1)) q)
        =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 :=
    (b.val.property.2 (0 : Fin (k+1))).coeFn_toLp
  have hReturn (z : Z) : actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val) =
      b.val.val (pc z) :=
    same_literal_full_cover_read_returns_the_original_tensor_at_its_point S hGeom s p
      b.val.val theta (fun z v => (hLiteral z v).symm) z
  apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k hGeom.volume
  apply same_original_zero_reads_on_saturated_cover_and_complement_are_equal
    S hGeom hP s Q hQ hQU hSat p
  · filter_upwards [hCover.ae hNativeRead,hRead] with z hb hx
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k b) 0 (pc z) =
        (x : ASDDomains.JetSpace S.measure p k) 0 (pc z)
    rw [hb,actual_original_native_zero_jet_readout S p b.val.val,←hReturn z]
    exact hx.symm
  · filter_upwards [hNativeRead,hOutside] with q hb hx
    intro hq
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k b) 0 q =
        (x : ASDDomains.JetSpace S.measure p k) 0 q
    rw [hb,hx hq]
    simpa only [hTensor,Fin.val_zero] using hZero (0 : Fin (k+1)) q hq

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisDenseCoreReturn

end -- original noncomputable section
end -- isolated draft

end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisDenseCoreReturnUnit.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisDenseReturnSpecs.lean -/
section
noncomputable section
open Set Filter Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002AffineBodyZeroReads
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisDenseReturnSpecs
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The retained return's already given all-vector physical read determines
its literal original Fourier-core read. No second return or source carrier
is selected. This recovers exactly the smooth finite average consumed by the
actual native core and reverse reference-row arguments. -/
theorem same_given_all_vector_axis_read_retains_its_literal_original_dense_values
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [Fintype G]
    (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : Model 4 => x0+L x) (volume : Measure (Model 4)) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : Model 4 => x0+L x) ''
      {x : Model 4 | ∀ i : Fin 4,x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (matrix : Model 4 → BodyValue →L[ℝ] F) (hMatrix : ContDiff ℝ ∞ matrix)
    (hMatrixCompact : HasCompactSupport matrix) (hSupport : tsupport matrix ⊆ Q)
    (D : G →* (Model 4 ≃ₗᵢ[ℝ] Model 4)) (Rho : G →* (F ≃ₗᵢ[ℝ] F))
    (hMP : ∀ g : G,MeasurePreserving ((D g).symm : Model 4 → Model 4)
      ((volume : Measure (Model 4)).restrict Q) ((volume : Measure (Model 4)).restrict Q))
    (J : actualRieszFirstBodyGraph →L[ℝ] Lp F 2 ((volume : Measure (Model 4)).restrict Q))
    (hAll : ∀ u : actualRieszFirstBodyGraph,
      (fun x => J u x) =ᵐ[(volume : Measure (Model 4)).restrict Q]
        deckSmoothAverage D Rho (fun x =>
          matrix x (actualRieszFirstBodyValue u (physicalToTorus (L.symm (x-x0)))))) :
    ∀ c : BodyDenseCoefficients,
      (fun x => J (actualBodyFourierCoefficients c) x) =ᵐ[(volume : Measure (Model 4)).restrict Q]
        deckSmoothAverage D Rho (fun x => matrix x (bodyDenseSmooth c (L.symm (x-x0)))) := by
  classical
  let flat := (volume : Measure (Model 4)).restrict Q
  obtain ⟨J0,_hSmooth,_hSupport,hDense,hAllZero⟩ :=
    same_actual_affine_matrix_has_bounded_dense_zero_reads
      x0 L hJac hMap Q hQ hBox matrix hMatrix hMatrixCompact hSupport
  intro c
  have hBase :
      (fun x => matrix x (actualRieszFirstBodyValue (actualBodyFourierCoefficients c)
        (physicalToTorus (L.symm (x-x0))))) =ᵐ[flat]
      fun x => matrix x (bodyDenseSmooth c (L.symm (x-x0))) :=
    (hAllZero (actualRieszFirstBodyValue (actualBodyFourierCoefficients c))).symm.trans (hDense c)
  filter_upwards [hAll (actualBodyFourierCoefficients c),
    ae_all_iff.mpr (fun g : G => (hMP g).quasiMeasurePreserving.ae hBase)] with x hx hg
  rw [hx]
  change (Fintype.card G : ℝ)⁻¹ •
      (∑ g : G,Rho g (matrix ((D g).symm x)
        (actualRieszFirstBodyValue (actualBodyFourierCoefficients c)
          (physicalToTorus (L.symm ((D g).symm x-x0)))))) =
    (Fintype.card G : ℝ)⁻¹ •
      (∑ g : G,Rho g (matrix ((D g).symm x)
        (bodyDenseSmooth c (L.symm ((D g).symm x-x0)))))
  apply congrArg ((Fintype.card G : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (Rho g) (hg g)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisDenseReturnSpecs

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisDenseReturnSpecs.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualFourierReferenceRows.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open private periodicDifferential_value graphDerivative read0 from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private affine_chart_transfers_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFourierReferenceRows
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
abbrev End12 := BodyValue →L[ℝ] BodyValue
local instance : NormedAddCommGroup CoverOneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ CoverOneTensor := ContinuousMultilinearMap.normedSpace

/-- The original inverse affine tensor slots, read in the original forward
slots, recover all twelve original body values. -/
theorem same_retained_inverse_affine_tensor_slots_read_the_original_body_value
    (L : V ≃L[ℝ] V) (u : BodyValue) :
    tensorBodyRead
      (((tensorBodyReturn u).compContinuousLinearMap
        (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).compContinuousLinearMap
          (fun _ : Fin 1 => L.toContinuousLinearMap)) = u := by
  have hTensor : ((tensorBodyReturn u).compContinuousLinearMap
      (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap) = tensorBodyReturn u := by
    apply ContinuousMultilinearMap.ext
    intro v
    change tensorBodyReturn u (fun i => L.symm (L (v i))) = tensorBodyReturn u v
    simp only [L.symm_apply_apply]
  rw [hTensor,tensorBodyRead_return]

/-- The same inverse affine physical test has exactly the original body
function and hence its original derivative after the forward tensor read. -/
theorem same_original_affine_body_test_recovers_its_zero_and_derivative
    (x0 : V) (L : V ≃L[ℝ] V) (f : V → BodyValue) :
    let back := fun z : V => L.symm (z-x0)
    let coord := fun x : V => x0+L x
    let theta := fun z : V => (tensorBodyReturn (f (back z))).compContinuousLinearMap
      (fun _ : Fin 1 => L.symm.toContinuousLinearMap)
    let read := fun x : V => tensorBodyRead ((theta (coord x)).compContinuousLinearMap
      (fun _ : Fin 1 => L.toContinuousLinearMap))
    read = f ∧ ∀ x : V,fderiv ℝ read x = fderiv ℝ f x := by
  intro back coord theta read
  have hBack (x : V) : back (coord x) = x := by
    change L.symm (x0+L x-x0) = x
    rw [add_sub_cancel_left,L.symm_apply_apply]
  have hRead : read = f := by
    funext x
    change tensorBodyRead
      (((tensorBodyReturn (f (back (coord x)))).compContinuousLinearMap
        (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).compContinuousLinearMap
          (fun _ : Fin 1 => L.toContinuousLinearMap)) = f x
    rw [hBack,same_retained_inverse_affine_tensor_slots_read_the_original_body_value]
  exact ⟨hRead,fun x => congrArg (fun g => fderiv ℝ g x) hRead⟩

/-- The actual finite Fourier graph has its literal whole periodic
operator value with the given principal and lower coefficients. -/
theorem same_original_fourier_graph_has_its_literal_periodic_operator_value
    (A : Fin 4 → V → End12) (hA : ∀ j,Continuous (A j))
    (B : V → End12) (hB : Continuous B) (c : BodyDenseCoefficients) :
    (fun z => actualPeriodicFirstBodyOperator A hA B hB
      (actualBodyFourierCoefficients c) z) =ᵐ[(volume : Measure PeriodicBodyTorus)]
    fun z => (∑ j : Fin 4,A j (physicalBoxRead z)
      (fderiv ℝ (bodyDenseSmooth c) (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ)))) +
        B (physicalBoxRead z) (bodyDenseSmooth c (physicalBoxRead z)) := by
  filter_upwards [periodicDifferential_value A hA B hB (actualBodyFourierCoefficients c),
    bodyDenseSmooth_zero_read c,ae_all_iff.mpr (bodyDenseSmooth_first_read c)] with z hp hz hd
  refine hp.trans ?_
  change (∑ j : Fin 4,A j (physicalBoxRead z)
      (graphDerivative j (actualBodyFourierCoefficients c) z)) +
    B (physicalBoxRead z) (read0 (actualBodyFourierCoefficients c) z) = _
  change ∀ j : Fin 4,graphDerivative j (actualBodyFourierCoefficients c) z =
    fderiv ℝ (bodyDenseSmooth c) (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ)) at hd
  change read0 (actualBodyFourierCoefficients c) z = bodyDenseSmooth c (physicalBoxRead z) at hz
  simp_rw [hd]
  rw [hz]

/-- The same finite Fourier output is pulled through the retained affine
Haar chart and its actual inverse. Its physical value is on the unchanged Q. -/
theorem same_original_fourier_output_has_its_literal_affine_cover_value
    (x0 : V) (L : V ≃L[ℝ] V)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : V => x0+L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set V) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : V => x0+L x) ''
      {x : V | ∀ i : Fin 4,x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (A : Fin 4 → V → End12) (hA : ∀ j,Continuous (A j))
    (B : V → End12) (hB : Continuous B) (c : BodyDenseCoefficients) :
    let back := fun x : V => L.symm (x-x0)
    (fun x => actualPeriodicFirstBodyOperator A hA B hB (actualBodyFourierCoefficients c)
      (physicalToTorus (back x))) =ᵐ[(volume : Measure V).restrict Q]
      fun x => (∑ j : Fin 4,A j (back x)
        (fderiv ℝ (bodyDenseSmooth c) (back x) (EuclideanSpace.single j (1 : ℝ)))) +
          B (back x) (bodyDenseSmooth c (back x)) := by
  intro back
  let coord := fun x : V => x0+L x
  let chart := coord ∘ physicalBoxRead
  let chartInv := fun x : V => physicalToTorus (back x)
  let mass : ℝ := ((2*Real.pi)^4)⁻¹ * |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹
  obtain ⟨hEmb,hMP,hLeft,hRight,_read,_ret,_hRead,_hRet,_hRetNorm,_hReadNorm,
      _hReadRet,_hRetRead⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      BodyValue x0 L hJac hMap Q hQ hBox
  have hMass : 0 < mass := mul_pos
    (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)) (inv_pos.mpr hJac)
  have hBoxRead (x : V) (hx : x ∈ Q) : physicalBoxRead (chartInv x) = back x := by
    have h := congrArg (fun y : V => L.symm (y-x0)) (hRight x hx)
    change L.symm (x0+L (physicalBoxRead (chartInv x))-x0) = back x at h
    simpa only [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply] using h
  have hOperator := same_original_fourier_graph_has_its_literal_periodic_operator_value A hA B hB c
  have hPull := affine_chart_transfers_ae volume Q chart chartInv hEmb
    (ENNReal.ofReal mass) (ne_of_gt (ENNReal.ofReal_pos.mpr hMass)) hMP hLeft _ hOperator
  filter_upwards [hPull,ae_restrict_mem hQ.measurableSet] with x hx hxQ
  change actualPeriodicFirstBodyOperator A hA B hB (actualBodyFourierCoefficients c)
      (chartInv x) =
    (∑ j : Fin 4,A j (physicalBoxRead (chartInv x))
      (fderiv ℝ (bodyDenseSmooth c) (physicalBoxRead (chartInv x))
        (EuclideanSpace.single j (1 : ℝ)))) +
      B (physicalBoxRead (chartInv x)) (bodyDenseSmooth c (physicalBoxRead (chartInv x))) at hx
  rw [hBoxRead x hxQ] at hx
  exact hx


/-- The already selected target return read keeps the actual periodic
operator output of each original Fourier test. The inverse affine Haar
chart and the same finite average are used, with no new target map. -/
theorem same_given_axis_target_read_keeps_its_literal_original_fourier_output
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [Fintype G]
    (center : V) (L : V ≃L[ℝ] V)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : V => center+L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set V) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : V => center+L x) ''
      {x : V | ∀ i : Fin 4,x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (A : Fin 4 → V → End12) (hA : ∀ j,Continuous (A j))
    (B : V → End12) (hB : Continuous B)
    (D : G →* (V ≃ₗᵢ[ℝ] V)) (Rho : G →* (F ≃ₗᵢ[ℝ] F))
    (hMP : ∀ g : G,MeasurePreserving ((D g).symm : V → V)
      ((volume : Measure V).restrict Q) ((volume : Measure V).restrict Q))
    (matrix : V → BodyValue →L[ℝ] F)
    (J : PeriodicBodyL2 →L[ℝ] Lp F 2 ((volume : Measure V).restrict Q))
    (hAll : ∀ u : PeriodicBodyL2,
      (fun x => J u x) =ᵐ[(volume : Measure V).restrict Q]
        OriginalASDMeasuredPRO002FiniteDeckFirstReads.deckSmoothAverage D Rho
          (fun x => matrix x (u (physicalToTorus (L.symm (x-center)))))) :
    ∀ c : BodyDenseCoefficients,
      let back := fun x : V => L.symm (x-center)
      let row := fun x : V => (∑ j : Fin 4,A j (back x)
        (fderiv ℝ (bodyDenseSmooth c) (back x) (EuclideanSpace.single j (1 : ℝ)))) +
          B (back x) (bodyDenseSmooth c (back x))
      (fun x => J (actualPeriodicFirstBodyOperator A hA B hB
        (actualBodyFourierCoefficients c)) x) =ᵐ[(volume : Measure V).restrict Q]
        OriginalASDMeasuredPRO002FiniteDeckFirstReads.deckSmoothAverage D Rho
          (fun x => matrix x (row x)) := by
  classical
  intro c back row
  have hActual := same_original_fourier_output_has_its_literal_affine_cover_value
    center L hJac hMap Q hQ hBox A hA B hB c
  filter_upwards [hAll (actualPeriodicFirstBodyOperator A hA B hB
      (actualBodyFourierCoefficients c)),
    ae_all_iff.mpr (fun g : G => (hMP g).quasiMeasurePreserving.ae hActual)] with x hx hg
  rw [hx]
  change (Fintype.card G : ℝ)⁻¹ •
      ∑ g : G,Rho g (matrix ((D g).symm x)
        (actualPeriodicFirstBodyOperator A hA B hB (actualBodyFourierCoefficients c)
          (physicalToTorus (back ((D g).symm x))))) =
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G,Rho g (matrix ((D g).symm x) (row ((D g).symm x)))
  apply congrArg ((Fintype.card G : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun y => Rho g (matrix ((D g).symm x) y)) (hg g)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFourierReferenceRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualFourierReferenceRows.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisReturnedFourierCores.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDMeasuredPRO002ActualAxisDenseReturnSpecs
open OriginalASDMeasuredPRO002ActualAxisDenseCoreReturn
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisReturnedFourierCores
universe u
abbrev V := Model 4
abbrev OneTensor := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup OneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ OneTensor := ContinuousMultilinearMap.normedSpace

/-- The already chosen actual native return maps every original finite
Fourier test to its literal compact averaged native core. Its whole native
jet is identified, using the original frame and native zero-jet faithfulness. -/
theorem same_given_axis_return_keeps_its_literal_original_fourier_cores
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (x0 : V) (L : V ≃L[ℝ] V),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let phi := ASDGeometry.uniformizingMap S.completion nu C.chart
      let back := fun x : V => L.symm (x-x0)
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1)
      let backward : BodyValue →L[ℝ] OneTensor :=
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      (∀ (j : ℤ) z,z ∈ Q → ASDAdjoint.deckCoordinates nu j z ∈ Q) →
      Q ⊆ (fun x : V => x0+L x) ''
        {x : V | ∀ i : Fin 4,x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let Native := originalNativeSobolevSubmodule S 1 1
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ j : ℤ,∃ h : Gamma,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      (∀ h : Gamma,MapsTo (D h : V → V) Q Q) →
      (∀ h : Gamma,MeasurePreserving ((D h).symm : V → V) flat flat) →
    ∀ (coord : OneTensor ≃L[ℝ] A) (Rho : Gamma →* (A ≃ₗᵢ[ℝ] A)),
      (∀ (h : Gamma) (T : OneTensor),Rho h (coord T) = coord
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
    ∀ (eta : V → ℝ),ContDiff ℝ ∞ eta → tsupport eta ⊆ Q →
    ∀ (J : actualRieszFirstBodyGraph →L[ℝ] Lp A 2 flat)
      (R : actualRieszFirstBodyGraph →L[ℝ] Native),
      (∀ u : actualRieszFirstBodyGraph,
        (fun x => J u x) =ᵐ[flat] deckSmoothAverage D Rho
          (fun x => eta x • coord
            (backward (actualRieszFirstBodyValue u (physicalToTorus (back x)))))) →
      (∀ u : actualRieszFirstBodyGraph,∀ᵐ q ∂S.measure,q.val ∉ phi '' Q →
        (R u : ASDDomains.JetSpace S.measure 1 1) 0 q = 0) →
      (∀ u : actualRieszFirstBodyGraph,
        (fun z : Z => (R u : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 1 (coord.symm (J u z.val)))) →
    ∀ c : BodyDenseCoefficients,
      let base := fun x : V => eta x • coord (backward (bodyDenseSmooth c (back x)))
      let theta := fun x : V => coord.symm (deckSmoothAverage D Rho base x)
      ContDiff ℝ ∞ theta ∧ tsupport theta ⊆ Q ∧
      (∀ (j : ℤ) (z : V) (v : Fin 1 → V),
        theta (ASDAdjoint.deckCoordinates nu j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
            C.isotropy j (theta z v)) ∧
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1,
        b.val.val = actualOriginalCoverTensorDescend S hGeom s 1 theta ∧
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 1 b : Native) = R (actualBodyFourierCoefficients c) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s x0 L C U Z pc phi back A backward Q hQ hQU hInv hBox flat rho cover Native
    Gamma _ hIntegers D hGroup hMP coord Rho hAction eta hEta hEtaQ J R hJ hOutside hNative c base theta
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap : Measure.map (fun x : V => x0+L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume :=
    same_affine_coordinate_pushes_volume_by_its_original_determinant x0 L
  have hEtaCompact : HasCompactSupport eta := hQ.of_isClosed_subset (isClosed_tsupport eta) hEtaQ
  let fiberBack := coord.toContinuousLinearMap.comp backward
  obtain ⟨_Jbase,_Wbase,hBaseSmooth,hBaseSupport,_hBaseZero,_hBaseFirst⟩ :=
    same_actual_affine_cutoff_body_has_bounded_dense_zero_and_first_reads
      x0 L hJac hMap Q hQ hBox eta hEta hEtaCompact hEtaQ fiberBack
  have hTheta : ContDiff ℝ ∞ theta :=
    coord.symm.contDiff.comp (deckSmoothAverage_smooth D Rho base (hBaseSmooth c))
  have hSupport : tsupport theta ⊆ Q :=
    (tsupport_comp_subset (map_zero coord.symm) (deckSmoothAverage D Rho base)).trans
      (deckSmoothAverage_support D Rho Q hQ.isClosed hGroup base (hBaseSupport c))
  have hDeck (j : ℤ) (z : V) (v : Fin 1 → V) :
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
          C.isotropy j (theta z v) := by
    obtain ⟨h,hD,hR⟩ := hIntegers j
    have hDerivative := same_literal_linear_deck_function_has_its_actual_source_derivative
      h.val.1 (ASDAdjoint.deckCoordinates nu j) hD
    have hCov := same_inverse_tensor_coordinates_restore_literal_covariant_equivariance
      coord (LinearIsometryEquiv.refl ℝ A) h.val.1 h.val.2 (Rho h) (hAction h)
      (deckSmoothAverage D Rho base)
      (fun x => deckSmoothAverage_equivariant D Rho h base x) z v
    change theta (h.val.1 z) (fun o => h.val.1 (v o)) = h.val.2 (theta z v) at hCov
    simpa only [hD,hR,hDerivative] using hCov
  let matrix : V → BodyValue →L[ℝ] A := fun x => eta x • fiberBack
  have hMatrix : ContDiff ℝ ∞ matrix := hEta.smul contDiff_const
  have hMatrixSupport : tsupport matrix ⊆ Q :=
    (tsupport_smul_subset_left eta (fun _ => fiberBack)).trans hEtaQ
  have hDense := same_given_all_vector_axis_read_retains_its_literal_original_dense_values
    x0 L hJac hMap Q hQ hBox matrix hMatrix
    (hQ.of_isClosed_subset (isClosed_tsupport matrix) hMatrixSupport) hMatrixSupport
    D Rho hMP J hJ c
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_hMapCover,_hCover,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  refine ⟨hTheta,hSupport,hDeck,?_⟩
  apply actual_source_frames_identify_the_same_smooth_axis_return_with_its_original_core
    S hFrame hGeom hP s 1 1 Q hQ hQU hInv theta hTheta hSupport hDeck
      (R (actualBodyFourierCoefficients c)) (hOutside _)
  filter_upwards [hNative (actualBodyFourierCoefficients c),hSub.ae hDense] with z hr hj
  change (R (actualBodyFourierCoefficients c) : ASDDomains.JetSpace S.measure 1 1) 0 (pc z) = _
  rw [hr,hj]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisReturnedFourierCores

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisReturnedFourierCores.lean -/
