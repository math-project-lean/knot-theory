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
open OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion
open private actual_end_coefficient_preserves_bracket from
  KnotHolonomy.ProofExecution20261113.OriginalASDAxisEndReferenceDifferenceWorksAtItsArbitraryCenter
open private original_reference_vanishes_at_flat_ends from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
set_option maxHeartbeats 740000000
set_option maxRecDepth 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledNativeCurvatureRecoversItsLinearAndBracketTermsInTheTrueEndFrame

universe u

private theorem model_bracket_value (x y : ASDAdjoint.AdjointModel) :
    originalAdjointCommutator SU2Model x y = originalModelCommutatorBilinear x y := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _ (originalAdjointCommutator SU2Model x y) =
    ASDAdjoint.AdjointFiber.toEnd _ (originalModelCommutatorBilinear x y)
  rw [originalModelCommutatorBilinear_full_value]
  apply ContinuousLinearMap.ext
  intro z
  rw [original_adjoint_commutator_toEnd_apply]
  rfl

private theorem model_bracket_scaled (c : ℝ) (x y : ASDAdjoint.AdjointModel) :
    originalAdjointCommutator SU2Model (c • x) (c • y) =
      (c*c) • originalAdjointCommutator SU2Model x y := by
  rw [model_bracket_value, model_bracket_value, map_smul,
    map_smul originalModelCommutatorBilinear, smul_apply, smul_smul]

private theorem normalized_model_equation
    (c : ℝ) (hc : 0 < c) (d₁ d₂ x y r : ASDAdjoint.AdjointModel)
    (hr : r = d₁ - d₂ + originalAdjointCommutator SU2Model x y) :
    let s := c / (1+c)
    s • (c • d₁ - c • d₂) +
      (1-s) • originalAdjointCommutator SU2Model (c • x) (c • y) =
      s • (c • r) := by
  intro s
  have hBalance : (1-s)*(c*c) = s*c := by
    dsimp only [s]
    have hDen : 1+c ≠ 0 := by positivity
    field_simp [hDen]
    ring
  rw [model_bracket_scaled, ← smul_sub, smul_smul, smul_smul, hBalance,
    ← smul_add, ← hr, smul_smul]

private theorem transfer_to_inner_strip
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {U M V : Set P} {push f : P → P}
    (hM : MeasurableSet M) (hMU : M ⊆ U)
    (hpres : MeasurePreserving push (μ.restrict U) (μ.restrict V))
    (hpush : ∀ p ∈ M, push p = f p)
    (Q : P → Prop) (hQ : ∀ᵐ q ∂μ, Q q) :
    ∀ᵐ p ∂μ.restrict M, Q (f p) := by
  have hU : ∀ᵐ p ∂μ.restrict U, Q (push p) :=
    hpres.quasiMeasurePreserving.ae (ae_restrict_of_ae hQ)
  have hStrip : ∀ᵐ p ∂μ.restrict M, Q (push p) :=
    ae_restrict_of_ae_restrict_of_subset hMU hU
  filter_upwards [hStrip, ae_restrict_mem hM] with p hp hm
  rwa [← hpush p hm]

theorem the_actual_flat_reference_and_the_same_weak_first_slot_give_the_normalized_curvature_identity_after_translation :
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
    let read := fun (m : ℕ) (A : T m) => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A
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
    S.GeometryConditions → S.BoundaryIsFlat → ∀ hk : 0 < k,
    ∀ (u : S.Configuration) (A : H) (R : TF), Phys u A → sameNativeWeakCurvature S u R →
      ∃ DA : T 2,
        (∀ q, read 2 DA q = u.val ⟨1,Nat.succ_lt_succ hk⟩ q) ∧
        ∀ (e : Bool) (f : OpenPartialHomeomorph P P), MapsTo f (U e) (U e) →
          let push : P → P := by classical exact (U e).piecewise f id
          MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) →
          ∀ (B : H) (DB : T 2) (c : ℝ), 0 < c →
            (∀ p ∈ mid e, B p = c • originalActualAdjointTensorPullback E J e f A p) →
            (∀ᵐ p ∂μ.restrict (mid e), DB p = c • originalActualAdjointTensorPullback E J e f DA p) →
            let s := c / (1+c)
            let R' := originalActualAdjointTensorPullback E J e f
              (fun p => (R p).toContinuousMultilinearMap)
            ∀ᵐ p ∂μ.restrict (mid e), ∀ v w : Tan p,
              s • (DB p ![v,w] - DB p ![w,v]) +
                (1-s) • originalAdjointCommutator (E.Fiber p) (B p ![v]) (B p ![w]) =
              s • (c • R' p ![v,w]) := by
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
  intro μ k H Phys g ad b T read h Emap U mid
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
  intro TF Tan hGeom hFlat hk u A R hA hR
  obtain ⟨A₀, DA, _, _, hRead, hUnique⟩ :=
    every_local_adjoint_derivative_passing_the_true_open_tests_is_the_same_first_native_slot
      S hGeom hk u
  refine ⟨DA, fun q => (hRead q).2, ?_⟩
  obtain ⟨a, da, Fref, ha, hWeak, hRef, hId⟩ := hR
  have hPhysical (X : H) (hX : Phys u X) : ∀ᵐ q ∂μ, read 1 X q = u.val 0 q := by
    have hBase : read 1 X =ᵐ[μ] (fun q => (u.val.ofLp 0) q) := by
      simpa only [Phys, ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul] using hX
    exact hBase
  have hMatch : ∀ᵐ q ∂μ, read 1 a q = u.val 0 q := hPhysical a ha
  have hSame : ∀ᵐ q ∂μ, a q = A q := by
    filter_upwards [hMatch, hPhysical A hA] with q h₁ h₂
    have hEq : read 1 a q = read 1 A q := h₁.trans h₂.symm
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) a q =
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A q at hEq
    rw [unweighted_tensor_readout b g a q, unweighted_tensor_readout b g A q] at hEq
    exact measured_tensor_readout_injective (V := ASDAdjoint.Fiber E) (p := 1) ad g b q hEq
  have hPair : ∀ᵐ q ∂μ.restrict Set.univ, a q = A₀ q ∧ da q = DA q := by
    apply hUnique Set.univ a da isOpen_univ
    · refine ⟨hWeak.1, hWeak.2.1, ?_⟩
      intro q i β l test ht hc hs _
      exact hWeak.2.2 q i β l test ht hc hs
    · exact ae_restrict_of_ae hMatch
  rw [Measure.restrict_univ] at hPair
  change ∀ᵐ q ∂μ, ∀ (v w : Tan q) (z : E.Fiber q),
    ASDAdjoint.AdjointFiber.toEnd _ (R q ![v,w]) z =
      ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) z +
      ASDAdjoint.AdjointFiber.toEnd _ (da q ![v,w] - da q ![w,v]) z +
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v])
        (ASDAdjoint.AdjointFiber.toEnd _ (a q ![w]) z) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![w])
        (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) z) at hId
  let curvature : T 2 := fun q => (R q).toContinuousMultilinearMap
  let equation (q : P) : Prop := ∀ v w : Tan q,
    curvature q ![v,w] = Fref q ![v,w] + (DA q ![v,w] - DA q ![w,v]) +
      originalAdjointCommutator (E.Fiber q) (A q ![v]) (A q ![w])
  have hEquation : ∀ᵐ q ∂μ, equation q := by
    filter_upwards [hSame, hPair, hId] with q hAq hDq hq
    intro v w
    rw [← hAq, ← hDq.2]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    have hAdd (x y : ASDAdjoint.Fiber E q) :
        ASDAdjoint.AdjointFiber.toEnd _ (x + y) z =
          ASDAdjoint.AdjointFiber.toEnd _ x z + ASDAdjoint.AdjointFiber.toEnd _ y z := rfl
    change ASDAdjoint.AdjointFiber.toEnd _ (R q ![v,w]) z =
      ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + (da q ![v,w] - da q ![w,v]) +
        originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w])) z
    rw [hq v w z, hAdd, hAdd, original_adjoint_commutator_toEnd_apply]
    abel
  intro e f hMaps push hpres B DB c hc hB hDB s R'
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
  have hSub : mid e ⊆ U e := fun _ hp => hp.1
  have hPush (p : P) (hp : p ∈ mid e) : push p = f p := by
    simp only [push, Set.piecewise, ite_eq_left (hSub hp)]
  have hTranslated : ∀ᵐ p ∂μ.restrict (mid e), equation (f p) :=
    transfer_to_inner_strip hMid hSub hpres hPush equation hEquation
  have hCoord (p : P) (hp : p ∈ U e) :
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G e z hz = p := by
    obtain ⟨z, hz⟩ := hp.1
    have hn : Emap e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    exact ⟨z, hn, Subtype.ext hz⟩
  have hZero (p : P) (hp : p ∈ U e) : Fref p = 0 := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp
    have ht : 1 < z.2.val := by
      have he : h (ASDGeometry.endPoint G e z hz) = z.2.val :=
        actualCompletedHeight_openEnd disk e z
      exact hp.2.trans_eq he
    exact original_reference_vanishes_at_flat_ends E S.boundary S.reference
      hFlat hGeom.ends Fref hRef e z ht hz
  let C (p : P) := originalActualAdjointEndCoefficientLinear E e p
  have hBracket (p : P) (hp : p ∈ U e) (x y : ASDAdjoint.Fiber E p) :
      C p (originalAdjointCommutator (E.Fiber p) x y) =
        originalAdjointCommutator SU2Model (C p x) (C p y) := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp
    exact actual_end_coefficient_preserves_bracket E e z hz x y
  have hInvertible (p : P) (hp : p ∈ U e) : (C p).IsInvertible := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
  filter_upwards [hTranslated, hDB, ae_restrict_mem hMid] with p hEq hDp hp
  intro v w
  have hpU := hSub hp
  have hfp := hMaps hpU
  let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) p
  let pull (m : ℕ) (X : T m) := originalActualAdjointTensorPullback E J e f X
  have hPull (m : ℕ) (X : T m) (i : Fin m → Tan p) (j : Fin m → Tan (f p))
      (hij : ∀ k, L (i k) = j k) :
      C p (pull m X p i) = C (f p) (X (f p) j) := by
    have hAt := original_actual_tensor_pullback_coefficient_at_vectors
      E J e f (pull m X) X p (hInvertible p hpU) rfl i j (by
        intro k
        first | exact hij k | exact (hij k).symm)
    simpa only [C, original_actual_adjoint_end_coefficient_linear_full_value] using hAt.symm
  have hOne (x : Tan p) : C p (B p ![x]) = c • C (f p) (A (f p) ![L x]) := by
    have hTransport := hPull 1 A ![x] ![L x] (by intro i; fin_cases i; rfl)
    rw [hB p hp, smul_apply, map_smul]
    exact congrArg (fun t : ad => c • t) hTransport
  have hTwo (x y : Tan p) :
      C p (DB p ![x,y]) = c • C (f p) (DA (f p) ![L x,L y]) := by
    have hTransport := hPull 2 DA ![x,y] ![L x,L y] (by intro i; fin_cases i <;> rfl)
    rw [hDp, smul_apply, map_smul]
    exact congrArg (fun t : ad => c • t) hTransport
  have hRpull : C p (R' p ![v,w]) = C (f p) (curvature (f p) ![L v,L w]) :=
    hPull 2 curvature ![v,w] ![L v,L w] (by intro i; fin_cases i <;> rfl)
  have hFull :
      C (f p) (curvature (f p) ![L v,L w]) =
        C (f p) (DA (f p) ![L v,L w]) - C (f p) (DA (f p) ![L w,L v]) +
          originalAdjointCommutator SU2Model
            (C (f p) (A (f p) ![L v])) (C (f p) (A (f p) ![L w])) := by
    have hFlatValue : Fref (f p) ![L v,L w] = 0 := by
      rw [hZero (f p) hfp]
      rfl
    rw [hEq (L v) (L w), hFlatValue, zero_add, map_add, map_sub, hBracket (f p) hfp]
  apply (hInvertible p hpU).injective
  rw [map_add, map_smul, map_sub, hTwo, hTwo, map_smul, hBracket p hpU,
    hOne, hOne, map_smul, map_smul, hRpull]
  exact normalized_model_equation c hc _ _ _ _ _ hFull

end KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledNativeCurvatureRecoversItsLinearAndBracketTermsInTheTrueEndFrame
