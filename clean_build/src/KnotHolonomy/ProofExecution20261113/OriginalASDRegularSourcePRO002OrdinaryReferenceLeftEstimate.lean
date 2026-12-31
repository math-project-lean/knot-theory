import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualOrdinaryCompletedRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualNativeCutoffEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeLocalEstimate

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicBodyEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualOrdinaryCompletedRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualNativeCutoffEstimate
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeLocalEstimate
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private principalCoefficient rawCoefficient pair3 lowerCoefficient covariantCoefficient matrixRead_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryReferenceLeftEstimate
universe u

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Actual ordinary cells, the original smooth reference row, and the given
low target identification supply a native cutoff left estimate with a compact
remainder. All physical read, measure, orientation, and native norm links are
constructed here from the same Raw. This does not assert a fresh native return
of the physical inverse and is not the full two-sided Fredholm contract. -/
theorem same_original_smooth_reference_supplies_its_ordinary_native_cutoff_left_estimate
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
    (∀ q : ASDGeometry.Complement S.completion, 0 < S.weight q) →
    ∀ a : ASDGeometry.Complement S.completion,
    ∃ L : Model 4 ≃L[ℝ] Model 4,
    let c := extChartAt (𝓡 4) a
    let coord := fun z : Model 4 => c a + L z
    let qMap := fun z : Model 4 => c.symm (coord z)
    ∃ Uhat : Set (Model 4),
      IsOpen Uhat ∧ (0 : Model 4) ∈ Uhat ∧ IsCompact (closure Uhat) ∧
      closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
      closure Uhat ⊆ physicalOpenBox ∧
    ∀ (O Kc : Set (Model 4)), IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
      IsCompact Kc → Kc ⊆ O →
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → ASDDomains.OrbifoldScalar S.bundle S.atlas χ →
      tsupport χ ⊆ qMap '' Kc →
    ∀ (B0 B1 : ℝ), 0 ≤ B0 → 0 ≤ B1 →
      (∀ q, ‖χ q‖ ≤ B0) →
      (∀ q, ‖(WithLp.toLp 2 (fun i : Fin 4 =>
        mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame S.metricData.metric q i)) :
        EuclideanSpace ℝ (Fin 4))‖ ≤ B1) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (PRef : SX →L[ℝ] TY)
      (hPRef : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY PRef)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∃ (M : SX →L[ℝ] SX) (Jcompact : SX →L[ℝ] PeriodicBodyL2),
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1,
        ∃ bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint 1,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S 1 SX hPRef.1 b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hPRef.1 bχ) ∧
      IsCompactOperator Jcompact ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : SX,
        ‖M x‖ ≤ C * (‖PRef (M x)‖ + ‖Jcompact x‖) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro hWeight hWeightPos a
  let colorIdx := fun i : Fin 3 => Fin.cast color_dimension.symm i
  let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let κ := fun (i j l : Fin 3) =>
    basis.repr (originalModelCommutatorBilinear (basis (colorIdx j)) (basis (colorIdx l))) (colorIdx i)
  obtain ⟨δ, hδ, hPeriodicStage⟩ :=
    same_physical_reference_coefficients_supply_their_actual_periodic_primal_estimate κ
  obtain ⟨L, hCenter, hGram0, Uhat, hUhat, h0Uhat, hCompactUhat,
      hChartUhat, hBoxUhat, hGramCell, hCell⟩ :=
    same_original_ordinary_point_has_its_positive_normalized_physical_cell S hGeom a δ hδ
  refine ⟨L, ?_⟩
  intro c coord qMap
  refine ⟨Uhat, hUhat, h0Uhat, hCompactUhat, hChartUhat, hBoxUhat, ?_⟩
  let dir := fun (z : Model 4) (i : Fin 4) =>
    mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i 1)
  let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
  have hOriented : ∀ z ∈ Uhat,
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
        Matrix.det (fun i j : Fin 4 =>
          (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i) =
        Real.sqrt (Matrix.det (gram z)) := fun z hz => (hCell z (subset_closure hz)).2.2
  obtain ⟨gV, A₀, hGram, hPositiveGram, hMetric, hPhi, hPhiPos, hA₀, hA₀Value,
      hGamma, hRows⟩ :=
    same_original_Pa_has_its_actual_completed_ordinary_physical_rows
      S hGeom hWeight hWeightPos color_dimension a L Uhat hUhat hCompactUhat hChartUhat hOriented
  let Γ := fun (z : Model 4) (i j k : Fin 4) =>
    (originalCoverChristoffelLinear gV z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)).ofLp k
  let φ := fun z : Model 4 => S.weight (qMap z)
  obtain ⟨hPrincipal, hCompleted⟩ := hRows (fun _ => 0) (fun _ => 0)
  intro O Kc hO hCompactO hOUhat hKc hKO χ hχ hOrb hχSupport
    B0 B1 hB0 hB1 hχBound hdχBound SX TY PRef hPRef IY targetFrame hTargetRead
  have hOU : O ⊆ Uhat := subset_closure.trans hOUhat
  have hTargetUhat (z : Model 4) (hz : z ∈ Uhat) : coord z ∈ c.target :=
    (hChartUhat (subset_closure hz)).1
  have hTargetO (z : Model 4) (hz : z ∈ O) : coord z ∈ c.target := hTargetUhat z (hOU hz)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let ρ := fun z : Model 4 => jac * AdjointCoordinateDensity.density
    S.completion S.metricData.metric a (coord z)
  let Ω := c.source ∩ c ⁻¹' (coord '' O)
  let flat := (volume : Measure (Model 4)).restrict O
  let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z))
  obtain ⟨hjac, hρ, hρPos, _⟩ :=
    same_original_metric_volume_supplies_its_actual_affine_physical_measure
      S.completion S.metricData.metric S.measure hGeom.volume a L Uhat hUhat hTargetUhat
  have hMap : Measure.map qMap phys = S.measure.restrict Ω :=
    (same_original_metric_volume_supplies_its_actual_affine_physical_measure
      S.completion S.metricData.metric S.measure hGeom.volume a L O hO hTargetO).2.2.2
  have hCoord : Continuous coord := continuous_const.add L.continuous
  have hQMap : AEMeasurable qMap phys :=
    (((continuousOn_extChartAt_symm a).comp hCoord.continuousOn hTargetO).aemeasurable
      hO.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hΩ : MeasurableSet Ω := by
    have hImage : IsOpen (coord '' O) := (actualAffineCoordinateEquiv (c a) L).isOpenMap O hO
    exact ((continuousOn_extChartAt a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) hImage).measurableSet
  obtain ⟨Bρ, hBρ⟩ := hCompactO.exists_bound_of_continuousOn (hρ.continuousOn.mono hOUhat)
  have hDensityBound : ∀ᵐ z ∂flat, ENNReal.ofReal (ρ z) ≤ ENNReal.ofReal Bρ := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self (ρ z)).trans
      (by simpa only [Real.norm_eq_abs] using hBρ z (subset_closure hz)))
  have hFrozenZero :
      (fun q : P => (0 : ℝ) • (0 : ASDAdjoint.CovariantTensor S.bundle 1) q) =
        (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [ContinuousMultilinearMap.smul_apply, Pi.zero_apply,
      ContinuousMultilinearMap.zero_apply, smul_zero]
  have hPRefFrozen : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1 S.weight
      (fun q : P => (0 : ℝ) • (0 : ASDAdjoint.CovariantTensor S.bundle 1) q) SX TY PRef :=
    (congrArg (fun A : ASDAdjoint.CovariantTensor S.bundle 1 =>
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight A SX TY PRef) hFrozenZero).mpr hPRef
  obtain ⟨J0, JD, R, hCore, hWeak, hTargetPhysical, hPhysicalRow⟩ :=
    hCompleted O hO hCompactO hOUhat hρ hρPos hMap SX TY hPRef.1 hPRef.2.1 PRef
      hPRefFrozen
  have hCoreHom (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1) :
      let x := actualOriginalCoreInSourceSubmodule S 1 SX hPRef.1 b
      let f := fun z => affineBodyHomRead L
        (anchoredHomRead ASDAdjoint.AdjointModel a b.val.val (coord z))
      ((fun z => J0 x z) =ᵐ[flat] f) ∧
      ∀ i : Fin 4, (fun z => JD i x z) =ᵐ[flat]
        fun z => fderiv ℝ f z (EuclideanSpace.single i 1) := by
    intro x f
    obtain ⟨hSmooth, hJ0, hJD⟩ := hCore b x rfl
    have hSame := same_actual_ordinary_twelve_read_and_hom_field_have_the_same_first_derivative
      S.completion S.bundle S.adjoint color_dimension a L O hO hTargetO b.val.val
    constructor
    · filter_upwards [ae_restrict_mem hO.measurableSet, hJ0] with z hz hRead
      exact hRead.trans (hSame z hz).1
    · intro i
      filter_upwards [ae_restrict_mem hO.measurableSet, hJD i] with z hz hRead
      rw [hRead, (hSame z hz).2]
  obtain ⟨M, hMCore, hMValue⟩ :=
    same_original_low_target_supplies_the_actual_native_source_cutoff
      S hGeom TY hPRef.2.1 IY targetFrame hTargetRead χ hχ hOrb
      B0 B1 hB0 hB1 hχBound hdχBound SX hPRef.1
  let Kcoord := coord '' closure O
  have hKcoord : IsCompact Kcoord := hCompactO.image hCoord
  have hKcoordChart : Kcoord ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a := by
    rintro _ ⟨z, hz, rfl⟩
    exact hChartUhat (subset_closure (hOUhat hz))
  have hCoordO : ∀ z ∈ O, coord z ∈ Kcoord :=
    fun z hz => ⟨z, subset_closure hz, rfl⟩
  have hχΩ : tsupport χ ⊆ Ω := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := hχSupport hq
    refine ⟨c.map_target (hTargetO z (hKO hz)), ?_⟩
    change c (qMap z) ∈ coord '' O
    rw [c.right_inv (hTargetO z (hKO hz))]
    exact ⟨z, hKO hz, rfl⟩
  obtain ⟨Cnative, hCnative, hNative⟩ :=
    same_actual_native_cutoff_is_controlled_by_its_measured_ordinary_first_reads
      S hGeom a L O Kcoord hO hKcoord hKcoordChart hCoordO
      (fun z => ENNReal.ofReal (ρ z)) Ω hΩ hQMap hMap
      (ENNReal.ofReal Bρ) ENNReal.ofReal_ne_top hDensityBound
      SX hPRef.1 J0 JD
      (fun b => by simpa only [EuclideanSpace.basisFun_apply] using hCoreHom b)
      χ hχ hχΩ M hMCore
  have hSupport := same_original_native_cutoff_has_its_actual_five_physical_slot_supports
    S a L O Kc hO hKc hKO hTargetO SX hPRef.1 J0 JD hCoreHom χ hχSupport M hMCore
  obtain ⟨θ, hθ, hθCompact, hθSupport, hθUnit, hθOne, Aper, Bper,
      hAper, hBper, hPeriodic, hCoefficients, hSmall, hGraphCompact, cGraph, hcGraph, hGraphBound⟩ :=
    hPeriodicStage Uhat Kc gram Γ A₀ φ hUhat hKc (hKO.trans hOU)
      (subset_closure.trans hBoxUhat) hGram hGamma hA₀ hPhi
      (fun z hz => ⟨hPositiveGram z hz, (hCell z (subset_closure hz)).2.1, hPhiPos z hz⟩)
  let Rcut := R.comp (PRef.comp M)
  have hRow : ∀ x : SX, ∀ᵐ z ∂flat,
      Rcut x z = (∑ i : Fin 4,
        actualBodyPrincipalCoefficient (gram z) i (JD i (M x) z)) +
        actualBodyReferenceLowerCoefficient κ gram Γ A₀ φ z (J0 (M x) z) := by
    intro x
    simpa only [Rcut, ContinuousLinearMap.comp_apply, actualBodyPrincipalCoefficient,
      actualBodyReferenceLowerCoefficient, lowerCoefficient, covariantCoefficient,
      principalCoefficient, rawCoefficient, pair3, matrixRead_apply,
      gram, dir, qMap, coord, c, κ, basis, colorIdx, Γ, φ, flat, zero_mul, add_zero]
      using hPhysicalRow (M x)
  obtain ⟨periodize, restrictBody, read, hPeriodize, hRestrict, hInverse,
      hReadZero, hReadSlots, hRowSame, hPhysicalCompact, hCompact, C, hC, hBound⟩ :=
    same_supported_ordinary_row_supplies_its_native_local_compact_estimate
      O Kc hO (hOU.trans (subset_closure.trans hBoxUhat)) hKc hKO M
      (J0.comp M) (fun i => (JD i).comp M) Rcut
      (fun x => hWeak (M x)) hSupport Cnative hCnative hNative
      (fun i z => actualBodyPrincipalCoefficient (gram z) i) Aper
      (actualBodyReferenceLowerCoefficient κ gram Γ A₀ φ) Bper hAper hBper.continuous
      (fun z hz => (hCoefficients z hz).1) (fun z hz => (hCoefficients z hz).2) hSmall hRow
  let Jcompact := actualRieszFirstBodyValue.comp read
  let C' := C * (‖R‖ + 1)
  refine ⟨M, Jcompact, hMCore, hCompact, C', mul_pos hC (by positivity), ?_⟩
  intro x
  have hRBound := R.le_opNorm (PRef (M x))
  have hLeft : ‖R‖ * ‖PRef (M x)‖ ≤ (‖R‖ + 1) * ‖PRef (M x)‖ :=
    mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg _)
  have hRight : ‖Jcompact x‖ ≤ (‖R‖ + 1) * ‖Jcompact x‖ := by
    have hOne : (1 : ℝ) ≤ ‖R‖ + 1 := le_add_of_nonneg_left (norm_nonneg R)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (norm_nonneg (Jcompact x))
  calc
    ‖M x‖ ≤ C * (‖R (PRef (M x))‖ + ‖Jcompact x‖) := hBound x
    _ ≤ C * ((‖R‖ + 1) * (‖PRef (M x)‖ + ‖Jcompact x‖)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact (add_le_add (hRBound.trans hLeft) hRight).trans_eq (mul_add _ _ _).symm
    _ = C' * (‖PRef (M x)‖ + ‖Jcompact x‖) := by
      dsimp only [C']
      ring

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryReferenceLeftEstimate
