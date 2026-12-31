import KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledNativeCurvatureRecoversItsLinearAndBracketTermsInTheTrueEndFrame
import KnotHolonomy.ProofExecution20261113.OriginalTheActualScaledConnectionCarriesItsFullFirstDerivativeOnTheOpenTranslatedBand
import KnotHolonomy.ProofExecution20261113.OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisEndReferenceDifferenceWorksAtItsArbitraryCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalZeroReadIsInvariantUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private measured_tensor_readout_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open OriginalTheSameScaledNativeCurvatureRecoversItsLinearAndBracketTermsInTheTrueEndFrame OriginalTheActualScaledConnectionCarriesItsFullFirstDerivativeOnTheOpenTranslatedBand OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion
set_option maxHeartbeats 1350000000
set_option maxRecDepth 195000
set_option synthInstance.maxHeartbeats 6100000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTrueTranslatedTwoFormWorksForEveryWeakRepresentativeOfTheScaledNativeConfiguration

universe u

private theorem remove_normalization {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℝ) (hc : 0 < c) (D Q F : V)
    (h : (c / (1+c)) • D + (1-c / (1+c)) • Q = (c / (1+c)) • F) :
    F = D + c⁻¹ • Q := by
  let s := c / (1+c)
  have hs : s ≠ 0 := (div_pos hc (by positivity : 0 < 1+c)).ne'
  have hr : s⁻¹ * (1-s) = c⁻¹ := by
    dsimp only [s]
    field_simp; ring
  change s • D + (1-s) • Q = s • F at h
  have h' := congrArg (fun x : V => s⁻¹ • x) h.symm
  change s⁻¹ • (s • F) = s⁻¹ • (s • D + (1-s) • Q) at h'
  rw [smul_add, inv_smul_smul₀ hs, inv_smul_smul₀ hs, smul_smul, hr] at h'
  exact h'

theorem one_genuine_pullback_two_form_is_the_normalized_curvature_for_every_weak_realization_on_the_whole_open_middle_band :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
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
    let TF := ASDClosedGraph.TwoForm E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Weak := fun (a : H) (d : T 2) =>
      CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b a d
    let EqAt := fun (a : H) (d : T 2) (t : ℝ) (Y : TF) (q : P) =>
      ∀ v w : Tan q, Y q ![v,w] =
        d q ![v,w] - d q ![w,v] + t • originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w])
    S.GeometryConditions → Measured S → S.BoundaryIsFlat → 0 < k →
      ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
        f.source = U e → MapsTo f (U e) (U e) →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
          g.tensor p x y = g.tensor (f p)
            (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
            (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) →
        let push : P → P := by classical exact (U e).piecewise f id
        MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) →
        ∀ (u x : S.Configuration) (A B : H) (R : TF) (c : ℝ), 0 < c →
          Phys u A → Phys x B → sameNativeWeakCurvature S u R →
          (∀ p ∈ mid e, B p = c • originalActualAdjointTensorPullback E J e f A p) →
          let R' := originalActualAdjointTensorPullback E J e f (fun q => (R q).toContinuousMultilinearMap)
          ∃ Y : TF, (∀ p ∈ mid e, ∀ w, Y p w = c • R' p w) ∧
          ∀ (a : H) (d : T 2), Phys x a → Weak a d →
            (∀ᵐ p ∂μ, a p = B p) ∧
            ∀ᵐ p ∂μ.restrict (mid e), EqAt a d c⁻¹ Y p := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys g ad b T h Emap U mid
  let read := fun (m : ℕ) (A : T m) => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro TF Tan Weak EqAt hGeom hMeasured hFlat hk e t ht f hSource hMaps hf hfi
    hMetric hShift push hPres u x A B R c hc hA hB hR hValue R'
  let C (p : P) := originalActualAdjointEndCoefficientLinear E e p
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hRange : IsOpen {p : P | p.val ∈ Set.range (Emap e)} := by
    have emb : Topology.IsOpenEmbedding (Emap e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    exact emb.isOpen_range.preimage continuous_subtype_val
  have hU : IsOpen (U e) := hRange.inter (isOpen_lt continuous_const hh)
  have hMid : MeasurableSet (mid e) :=
    (hU.inter ((isOpen_lt continuous_const hh).inter
      (isOpen_lt hh continuous_const))).measurableSet
  have hCoord (p : P) (hp : p ∈ U e) :
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G e z hz = p := by
    obtain ⟨z, hz⟩ := hp.1
    have hn : Emap e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    exact ⟨z, hn, Subtype.ext hz⟩
  have hInvertible (p : P) (hp : p ∈ U e) : (C p).IsInvertible := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz

  -- Alternation is pointwise, independently of the weak equation.
  have hAlternating (p : P) (hp : p ∈ mid e) (v : Fin 2 → Tan p)
      (i j : Fin 2) (hij : v i = v j) (hne : i ≠ j) : R' p v = 0 := by
    let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) p
    let w : Fin 2 → Tan (f p) := fun k => L (v k)
    let curvature : T 2 := fun q => (R q).toContinuousMultilinearMap
    have hAt := original_actual_tensor_pullback_coefficient_at_vectors
      E J e f R' curvature p (hInvertible p hp.1) rfl v w (by intro k; rfl)
    have hPull : C p (R' p v) = C (f p) (curvature (f p) w) := by
      simpa only [C, original_actual_adjoint_end_coefficient_linear_full_value] using hAt.symm
    have hZero : curvature (f p) w = 0 :=
      (R (f p)).map_eq_zero_of_eq w (i := i) (j := j) (congrArg L hij) hne
    apply (hInvertible p hp.1).injective
    rw [hPull, hZero, map_zero, map_zero]
  let Y : TF := fun p =>
    if hp : p ∈ mid e then
      { toContinuousMultilinearMap := c • R' p
        map_eq_zero_of_eq' := by
          intro v i j heq hne
          change c • R' p v = 0
          rw [hAlternating p hp v i j heq hne, smul_zero] }
    else 0
  have hY (p : P) (hp : p ∈ mid e) (w : Fin 2 → Tan p) :
      Y p w = c • R' p w := by
    dsimp only [Y]
    rw [dite_eq_left hp]
    rfl
  refine ⟨Y, hY, ?_⟩

  -- Pin the first slot before selecting any weak representative.
  obtain ⟨B₀, DB, _, _, hRead, hUnique⟩ :=
    every_local_adjoint_derivative_passing_the_true_open_tests_is_the_same_first_native_slot
      S hGeom hk x
  obtain ⟨DA, hDA, hNormalize⟩ :=
    the_actual_flat_reference_and_the_same_weak_first_slot_give_the_normalized_curvature_identity_after_translation
      S hGeom hFlat hk u A R hA hR
  have hTransport : ∀ᵐ p ∂μ.restrict (mid e),
      DB p = c • originalActualAdjointTensorPullback E J e f DA p :=
    the_first_native_covariant_derivative_of_the_scaled_shifted_connection_is_the_same_shifted_tensor_in_the_entire_open_buffer
      S hGeom hMeasured hk e t ht f hSource hMaps hf hfi hMetric hShift hPres
      u x A B DA DB c hc hA hB (Eventually.of_forall hDA)
      (Eventually.of_forall (fun q => (hRead q).2)) hValue
  have hScaled := hNormalize e f hMaps hPres B DB c hc hValue hTransport
  have hEquation : ∀ᵐ p ∂μ.restrict (mid e), EqAt B DB c⁻¹ Y p := by
    filter_upwards [hScaled, ae_restrict_mem hMid] with p hEq hp
    intro v w
    rw [hY p hp]
    exact remove_normalization c hc _ _ _ (hEq v w)

  intro a d ha hWeak
  have hPhysical (X : H) (hX : Phys x X) : ∀ᵐ q ∂μ, read 1 X q = x.val 0 q := by
    have hBase : read 1 X =ᵐ[μ] (fun q => (x.val.ofLp 0) q) := by
      simpa only [Phys, ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul] using hX
    exact hBase
  have hMatch : ∀ᵐ q ∂μ, read 1 a q = x.val 0 q := hPhysical a ha
  have hSame : ∀ᵐ q ∂μ, a q = B q := by
    filter_upwards [hMatch, hPhysical B hB] with q h₁ h₂
    have hEq : read 1 a q = read 1 B q := h₁.trans h₂.symm
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) a q =
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) B q at hEq
    rw [unweighted_tensor_readout b g a q, unweighted_tensor_readout b g B q] at hEq
    exact measured_tensor_readout_injective (V := ASDAdjoint.Fiber E) (p := 1) ad g b q hEq
  have hPair : ∀ᵐ q ∂μ.restrict Set.univ, a q = B₀ q ∧ d q = DB q := by
    apply hUnique Set.univ a d isOpen_univ
    · refine ⟨hWeak.1, hWeak.2.1, ?_⟩
      intro q i β l test ht hc hs _
      exact hWeak.2.2 q i β l test ht hc hs
    · exact ae_restrict_of_ae hMatch
  rw [Measure.restrict_univ] at hPair
  refine ⟨hSame, ?_⟩
  filter_upwards [ae_restrict_of_ae hSame, ae_restrict_of_ae hPair, hEquation]
    with p ha' hd' heq
  intro v w
  rw [ha', hd'.2]
  exact heq v w

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTrueTranslatedTwoFormWorksForEveryWeakRepresentativeOfTheScaledNativeConfiguration
