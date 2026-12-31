import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import Pro002V004.OriginalActualBodyHigherAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeClosureAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeFirstReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomTensorFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryPhysicalSourceRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySourceWeakReads
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
import Pro002V004.OriginalHigherNativeClosedGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSameSolutionLift
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002WeightContract
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import Pro002V004.CompactSplit20261204V001.Part05

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit2
section OrdinaryLocalProofUnit5
noncomputable section
open Set Function Filter MeasureTheory Manifold ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open Pro002V004.OriginalHigherNativeClosedGraph
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeLocalReferenceRelation
universe u

/-- Restricting the literal native reference residual to a fixed physical
region cuts out a closed subspace of the original three native carriers.
Actual local high admission then supplies one bounded return on this
relation by closed graph. No equation or commutator outside the fixed
region, and no uniform regularity estimate, is required. -/
theorem same_original_local_reference_equation_has_one_bounded_native_cutoff_return
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (Pref : SX →L[ℝ] TY) (W : Set P) (chi : P → ℝ) (M : SX →L[ℝ] SX),
      (∀ x : SX, (fun q => (M x).val 0 q) =ᵐ[S.measure]
        fun q => chi q • x.val 0 q) →
    let N1 := originalNativeSobolevSubmodule S 1 k
    let N0 := originalNativeSobolevSubmodule S 0 k
    let N2 := originalNativeSobolevSubmodule S 2 k
    let High := originalNativeSobolevSubmodule S 1 (k+1)
    let Data := N1 × (N0 × N2)
    (∀ (old : N1) (f0 : N0) (f2 : N2) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
      ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 q,
          (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict W]
        fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q)) →
      ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 (k+1),
        (fun q => high.val 0 q) =ᵐ[S.measure] fun q => ((chi q : ℝ) ^ (2 : ℕ)) • old.val 0 q) →
    ∃ (D : Submodule ℝ Data) (R : D →L[ℝ] High) (C : ℝ),
      IsClosed (D : Set Data) ∧ 0 < C ∧
      (∀ z : Data, z ∈ D ↔
        ∃ x : SX, x.val = actualOriginalJetRestriction S 1 1 k hk z.1.val ∧
          ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 q,
              (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict W]
            fun q => WithLp.toLp 2 (z.2.1.val 0 q,z.2.2.val 0 q))) ∧
      (∀ z : D, (fun q => (R z).val 0 q) =ᵐ[S.measure]
        fun q => ((chi q : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 q) ∧
      (∀ z : D, ‖R z‖ ≤ C * ‖z.val‖) ∧
      (∀ z : D, ‖R z‖ ≤ C *
        (‖z.val.1‖ + ‖z.val.2.1‖ + ‖z.val.2.2‖)) ∧
      ∀ (z : D) (high : High),
        ((fun q => high.val 0 q) =ᵐ[S.measure]
          fun q => ((chi q : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 q) → high = R z := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro k hk SX TY hSX Pref W chi M hM N1 N0 N2 High Data hNative
  letI dataNormed : NormedAddCommGroup Data := inferInstanceAs
    (NormedAddCommGroup (N1 × (N0 × N2)))
  letI : SeminormedAddCommGroup Data :=
    @NormedAddCommGroup.toSeminormedAddCommGroup Data dataNormed
  letI : NormedSpace ℝ Data := inferInstanceAs
    (NormedSpace ℝ (N1 × (N0 × N2)))
  letI : CompleteSpace N1 := inferInstanceAs
    (CompleteSpace (originalCoreJetRangeSubmodule S 1 k).topologicalClosure)
  letI : CompleteSpace N0 := inferInstanceAs
    (CompleteSpace (originalCoreJetRangeSubmodule S 0 k).topologicalClosure)
  letI : CompleteSpace N2 := inferInstanceAs
    (CompleteSpace (originalCoreJetRangeSubmodule S 2 k).topologicalClosure)
  letI : CompleteSpace High := inferInstanceAs
    (CompleteSpace (originalCoreJetRangeSubmodule S 1 (k+1)).topologicalClosure)
  let down : N1 →L[ℝ] SX :=
    ((actualOriginalJetRestriction S 1 1 k hk).comp N1.subtypeL).codRestrict SX
      (fun old => by
        change actualOriginalJetRestriction S 1 1 k hk old.val ∈ (SX : Set _)
        apply Eq.mpr (congrArg (fun A : Set (ASDLinearization.SourceSpace S.measure 1) =>
          actualOriginalJetRestriction S 1 1 k hk old.val ∈ A) hSX)
        apply actual_original_jet_restriction_maps_sobolev_set S 1 1 k hk
        exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 k) =>
          old.val ∈ A)
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k))
          old.property)
  let oldRead : Data →L[ℝ] N1 := ContinuousLinearMap.fst ℝ N1 (N0 × N2)
  let forceRead : Data →L[ℝ] N0 × N2 := ContinuousLinearMap.snd ℝ N1 (N0 × N2)
  let f0Read : Data →L[ℝ] N0 := (ContinuousLinearMap.fst ℝ N0 N2).comp forceRead
  let f2Read : Data →L[ℝ] N2 := (ContinuousLinearMap.snd ℝ N0 N2).comp forceRead
  let Jzero := fun p => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p 0
  let project (p ell : ℕ) : ASDDomains.JetSpace S.measure p ell →L[ℝ]
      Lp (Jzero p) 2 S.measure :=
    PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin (ell+1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) p j.val) 2 S.measure) 0
  let nativePa := TY.subtypeL.comp (Pref.comp (down.comp oldRead))
  let low0 : Data →L[ℝ] Lp (Jzero 0) 2 S.measure :=
    (project 0 0).comp ((actualOriginalTargetScalarJetProjection S 1).comp nativePa)
  let low2 : Data →L[ℝ] Lp (Jzero 2) 2 S.measure :=
    (project 2 0).comp ((actualOriginalTargetTwoFormJetProjection S 1).comp nativePa)
  let force0 : Data →L[ℝ] Lp (Jzero 0) 2 S.measure :=
    (project 0 k).comp (N0.subtypeL.comp f0Read)
  let force2 : Data →L[ℝ] Lp (Jzero 2) 2 S.measure :=
    (project 2 k).comp (N2.subtypeL.comp f2Read)
  have hDom : S.measure.restrict W ≤ (1 : ℝ≥0∞) • S.measure := by
    simpa only [one_smul] using Measure.restrict_le_self (μ := S.measure) (s := W)
  let restrict (p : ℕ) : Lp (Jzero p) 2 S.measure →L[ℝ]
      Lp (Jzero p) 2 (S.measure.restrict W) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hDom
  have hRestrict (p : ℕ) (f : Lp (Jzero p) 2 S.measure) :
      (fun q => restrict p f q) =ᵐ[S.measure.restrict W] fun q => f q :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hDom f
  have hRestrictEq (p : ℕ) (f g : Lp (Jzero p) 2 S.measure) :
      restrict p f = restrict p g ↔
        (fun q => f q) =ᵐ[S.measure.restrict W] fun q => g q := by
    constructor
    · intro h
      filter_upwards [Lp.ext_iff.mp h,hRestrict p f,hRestrict p g] with q he hf hg
      exact hf.symm.trans (he.trans hg)
    · intro h
      apply Lp.ext
      filter_upwards [h,hRestrict p f,hRestrict p g] with q he hf hg
      exact hf.trans (he.trans hg.symm)
  let residual := ((restrict 0).comp low0-(restrict 0).comp force0).prod
    ((restrict 2).comp low2-(restrict 2).comp force2)
  let D : Submodule ℝ Data := residual.ker
  have hD : IsClosed (D : Set Data) := residual.isClosed_ker
  have hEquation (z : Data) : z ∈ D ↔
      ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref (down z.1)).val).1 0 q,
          (WithLp.ofLp (Pref (down z.1)).val).2 0 q)) =ᵐ[S.measure.restrict W]
        fun q => WithLp.toLp 2 (z.2.1.val 0 q,z.2.2.val 0 q)) := by
    have hPair : z ∈ D ↔
        restrict 0 (low0 z) = restrict 0 (force0 z) ∧
          restrict 2 (low2 z) = restrict 2 (force2 z) := by
      change ((restrict 0 (low0 z)-restrict 0 (force0 z),
        restrict 2 (low2 z)-restrict 2 (force2 z)) = (0,0)) ↔ _
      simp only [Prod.mk.injEq,sub_eq_zero]
    rw [hPair,hRestrictEq,hRestrictEq]
    constructor
    · rintro ⟨h0,h2⟩
      filter_upwards [h0,h2] with q h0q h2q
      change (WithLp.ofLp (Pref (down z.1)).val).1 0 q = z.2.1.val 0 q at h0q
      change (WithLp.ofLp (Pref (down z.1)).val).2 0 q = z.2.2.val 0 q at h2q
      rw [h0q,h2q]
    · intro h
      constructor
      · filter_upwards [h] with q hq
        exact congrArg (fun v => (WithLp.ofLp v).1) hq
      · filter_upwards [h] with q hq
        exact congrArg (fun v => (WithLp.ofLp v).2) hq
  have hMembership (z : Data) : z ∈ D ↔
      ∃ x : SX, x.val = actualOriginalJetRestriction S 1 1 k hk z.1.val ∧
        ((fun q => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 q,
            (WithLp.ofLp (Pref x).val).2 0 q)) =ᵐ[S.measure.restrict W]
          fun q => WithLp.toLp 2 (z.2.1.val 0 q,z.2.2.val 0 q)) := by
    rw [hEquation]
    constructor
    · intro hz
      exact ⟨down z.1,rfl,hz⟩
    · rintro ⟨x,hx,hEq⟩
      have hSame : down z.1 = x := Subtype.ext hx.symm
      rw [hSame]
      exact hEq
  let Zero := Lp (CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 1 0) 2 S.measure
  let highZero : High →L[ℝ] Zero :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin (k+1+1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 0).comp High.subtypeL
  have hFaithful : Injective highZero := by
    intro x y hxy
    let nx : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) :=
      ⟨x.val,by
        exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
          x.val ∈ A)
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
          x.property⟩
    let ny : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) :=
      ⟨y.val,by
        exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
          y.val ∈ A)
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
          y.property⟩
    have hSame : nx = ny := AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
        1 (k+1) hGeom.volume hxy
    exact Subtype.ext (congrArg Subtype.val hSame)
  let lowZero : SX →L[ℝ] Zero :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 0).comp SX.subtypeL
  let cutoffZero : Data →L[ℝ] Zero :=
    lowZero.comp (M.comp (M.comp (down.comp oldRead)))
  have hCutoff (z : Data) : (fun q => cutoffZero z q) =ᵐ[S.measure]
      fun q => ((chi q : ℝ) ^ (2 : ℕ)) • z.1.val 0 q := by
    filter_upwards [hM (M (down z.1)),hM (down z.1)] with q hOuter hInner
    change (M (M (down z.1))).val 0 q = _
    rw [hOuter,hInner]
    change chi q • (chi q • z.1.val 0 q) = _
    rw [smul_smul,pow_two]
  have hAdmission (z : D) : ∃ high : High, highZero high = cutoffZero z.val := by
    have compactPacketP06L256 := hNative z.val.1 z.val.2.1 z.val.2.2 (down z.val.1)
      rfl ((hEquation z.val).mp z.property)
    -- BEGIN SAME_PACKET_CANDIDATE P06L256
    let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1) := compactPacketP06L256.choose
    have hHigh : (fun q => high.val 0 q) =ᵐ[S.measure]
        fun q => ((chi q : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 q := compactPacketP06L256.choose_spec
    -- END SAME_PACKET_CANDIDATE P06L256
    let high' : High := ⟨high.val,by
      exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 (k+1)) =>
        high.val ∈ A)
        (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (k+1)))
        high.property⟩
    refine ⟨high',?_⟩
    apply Lp.ext
    exact hHigh.trans (hCutoff z.val).symm
  have compactPacketP06L266 :=
    same_closed_solution_relation_has_one_native_high_return_bound
      D hD highZero hFaithful cutoffZero hAdmission
  -- BEGIN SAME_PACKET_CANDIDATE P06L266
  let R : D →L[ℝ] High := compactPacketP06L266.choose
  have hRead : highZero.comp R = cutoffZero.comp D.subtypeL := compactPacketP06L266.choose_spec.1
  have _hUnique : ∀ R' : D →L[ℝ] High,
      highZero.comp R' = cutoffZero.comp D.subtypeL → R' = R := compactPacketP06L266.choose_spec.2.1
  have hNorm : ∀ (z : D) (high : High), highZero high = cutoffZero z.val →
      high = R z ∧ ‖high‖ ≤ ‖R‖ * ‖z‖ := compactPacketP06L266.choose_spec.2.2
  -- END SAME_PACKET_CANDIDATE P06L266
  let C : ℝ := max 1 ‖R‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hReadAt (z : D) : highZero (R z) = cutoffZero z.val :=
    congrArg (fun L : D →L[ℝ] Zero => L z) hRead
  have hBound (z : D) : ‖R z‖ ≤ C * ‖z.val‖ :=
    le_trans (R.le_opNorm z)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))
  refine ⟨D,R,C,hD,hC,hMembership,?_,hBound,?_,?_⟩
  · intro z
    exact (Lp.ext_iff.mp (hReadAt z)).trans (hCutoff z.val)
  · intro z
    refine le_trans (hBound z) ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    change max ‖z.val.1‖ (max ‖z.val.2.1‖ ‖z.val.2.2‖) ≤ _
    have h1 := norm_nonneg z.val.1
    have h0 := norm_nonneg z.val.2.1
    have h2 := norm_nonneg z.val.2.2
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · intro z high hHigh
    apply hFaithful
    exact (Lp.ext (hHigh.trans (hCutoff z.val).symm)).trans (hReadAt z).symm

#print axioms same_original_local_reference_equation_has_one_bounded_native_cutoff_return
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeLocalReferenceRelation
end
end OrdinaryLocalProofUnit5
end CompactLocalReferenceProofUnit2
