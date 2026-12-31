import KnotHolonomy.ProofExecution20261113.OriginalAlignedEscapeRetainsItsOneClassifiedNativeBoundary

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 82000000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology Bundle

open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency

local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

open private cubicAndClassificationsOnTheSameAnchors from
  KnotHolonomy.ProofExecution20261113.OriginalAlignedEscapeRetainsItsOneClassifiedNativeBoundary

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryGivenNativeBoundaryCarriesItsOwnFlatClassificationsAndCubicLattice

/-- Classify against the input connection itself. The paths start at a collar
point on the unknot and the gauge acts on the given incoming anchor. -/
private theorem incomingAtGivenAnchor :
  ∀ (ν ell : ℕ) (q : ℝ), 0 < (ν : ℝ) → (ν : ℝ) * q = (ell : ℝ) →
    let U : Representative := unknotRepresentative
    ∀ I₀ : FlatConnection U, BoundaryModel.NormalForm U ν ell I₀.val →
      (∀ A : FlatConnection U,
        MemLp (fun p => formRows ν A.val p - formRows ν I₀.val p) 2 (patchedConeMeasure U (ν : ℝ)) →
        ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge U, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g I₀.val = A.val) := by
  intro ν ell q hν hcompat U I₀ hI A hL
  let y := collarComplementCover U 0
  let paths : (p : KnotHolonomy.Family.KnotComplement.Complement U) → Path.Homotopic.Quotient y p :=
    fun p => (canonicalCollarReferencePaths U y).symm.trans (canonicalCollarReferencePaths U p)
  obtain ⟨_, _, g, hg, _⟩ :=
    (the_true_flat_limit_is_meridional_and_is_the_unique_based_gauge_transform_on_the_incoming_end
      U ν ell q hν hcompat A I₀ hI hL y paths).2 rfl
  exact ⟨g, hg.2⟩

/-- Compute the two periods independently at the supplied native anchors.
The action contribution occurs precisely in the full residue branch. -/
private theorem cubicAtGivenAnchors :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m),
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let U : Representative := unknotRepresentative
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let μ := fun k : Representative => patchedConeMeasure k (ν : ℝ)
    let L := fun (k : Representative) (A B : FlatConnection k) =>
      MemLp (fun p => formRows ν A.val p - formRows ν B.val p) 2 (μ k) ∧
      MemLp (quadraticRows ν A.val B.val) 2 (μ k)
    let D := fun (k : Representative) (A B : FlatConnection k) =>
      -(1/3 : ℝ) * ∫ p, inner ℝ (formRows ν A.val p - formRows ν B.val p)
        (quadraticRows ν A.val B.val p) ∂μ k
    ∀ (I₀ : FlatConnection U) (R F : FlatConnection K),
      R.val.val = (referenceB m hm x.val).form →
      F.val.val = (residueB m hm (oldResidue m x)).form →
      (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius U ∧
        NativeCollarNormalForm U I₀.val.val x.val β r) →
      (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
        NativeCollarNormalForm K R.val.val x.val β r) →
      (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
        NativeCollarNormalForm K F.val.val x.val β r) →
      (∀ A : FlatConnection U,
        MemLp (fun p => formRows ν A.val p - formRows ν I₀.val p) 2 (patchedConeMeasure U (ν : ℝ)) →
        ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge U, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g I₀.val = A.val) →
      (∀ A : FlatConnection K,
        MemLp (fun p => formRows ν A.val p - formRows ν R.val p) 2 (patchedConeMeasure K (ν : ℝ)) →
        ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
          (J = R ∨ J = F) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val) →
      (∀ A : FlatConnection U, L U A I₀ →
        ∀ C : FlatConnection K, L K C R →
          ∃ σ z : ℤ, (σ = 0 ∨ σ = 1) ∧
            D K C R - D U A I₀ = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
                2 * (z : ℝ) / (ν : ℝ))) := by
  intro m hm x ν ell hν hcompat U K μ L D I₀ R F hR hF hI hNR hNF hin hout
  have diagonal (k : Representative) (B : FlatConnection k) : D k B B = 0 := by
    simp [D]
  have haction : D K F R =
      2 * Real.pi ^ 2 * (KnotHolonomy.concretePhaseModel m hm).action x.val := by
    have h :=
      the_original_full_minus_reference_cubic_is_two_pi_squared_times_the_actual_integral_action_on_the_whole_closed_interval
        m hm ν hν x R.val F.val hR hF
    rw [integral_const_mul] at h
    exact h
  intro A hA C hC
  obtain ⟨gI, hgI⟩ := hin A hA.1
  obtain ⟨J, gO, hJ, hgO⟩ := hout C hC.1
  have hshiftI : ∃ z : ℤ, D U A I₀ = D U I₀ I₀ + 2 * Real.pi ^ 2 * (2 * (z : ℝ) / (ν : ℝ)) :=
    the_original_weak_finite_gauge_shift_between_two_actual_anchors_has_the_integral_four_pi_squared_over_nu_period
      U ν hν ell x.val hcompat I₀ I₀ A gI hI hI hA hgI
  obtain ⟨zi, hi⟩ := hshiftI
  rw [diagonal U I₀, zero_add] at hi
  have hshiftO : ∃ z : ℤ, D K C R = D K J R + 2 * Real.pi ^ 2 * (2 * (z : ℝ) / (ν : ℝ)) := by
    refine the_original_weak_finite_gauge_shift_between_two_actual_anchors_has_the_integral_four_pi_squared_over_nu_period
      K ν hν ell x.val hcompat R J C gO hNR ?_ hC hgO
    rcases hJ with he | he
    · rw [he]
      exact hNR
    · rw [he]
      exact hNF
  obtain ⟨zo, ho⟩ := hshiftO
  rcases hJ with he | he
  · refine ⟨0, zo - zi, Or.inl rfl, ?_⟩
    rw [ho, hi, he, diagonal K R, Int.cast_zero, Int.cast_sub]
    ring
  · refine ⟨1, zo - zi, Or.inr rfl, ?_⟩
    rw [ho, hi, he, haction, Int.cast_one, Int.cast_sub]
    ring

theorem everyGivenNativeBoundaryCarriesItsOwnFlatClassificationsAndCubicLattice :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form →
      ASDReference.BoundaryNormalForm ν ell bd →
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) →
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) →
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) →
      (((B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) ∧
      (let βR : CircleForm := sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
       let rR := min (SourceOriginalCollarGaugeNormalization.r0 m hm) (innerRadius K)
       BetaSmooth βR ∧ 0 < rR ∧ rR ≤ innerRadius K ∧
       NativeCollarNormalForm K (bd true).val x.val βR rR) ∧
      (∃ F : FlatConnection K,
        F.val.val = (residueB m hm (oldResidue m x)).form ∧
        BoundaryModel.NormalForm K ν ell F.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F.val.val x.val β r) ∧
        (∀ A : FlatConnection unknotRepresentative,
          MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) ∧
        (∀ A : FlatConnection K,
          MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
          ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
            (J = B true ∨ J = F) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val)
      )) ∧
      (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (bd e) y
          let Q := quadraticRows ν (C e) (bd e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
                2 * (z : ℝ) / (ν : ℝ)))) := by
  intro m hm x hx ν ell hν hcompat K B bd hR hN hdiag hIperiod hnative
  have hin := incomingAtGivenAnchor ν ell x.val hν hcompat (B false) (hN false)
  -- Transport only the outgoing anchor. No identification of incoming forms is used.
  obtain ⟨_, R₀, F, hR₀, hF, _, _, _, _, hFn, _, _, hNF,
    hRexact, _, hout, _⟩ :=
    cubicAndClassificationsOnTheSameAnchors m hm x hx ν ell hν hcompat
  have hsame : R₀ = B true := by
    apply Subtype.ext
    apply Subtype.ext
    exact hR₀.trans hR.symm
  rw [hsame] at hRexact hout
  refine ⟨⟨hR, hN, hdiag, hIperiod, hnative, hRexact, F, hF, hFn, hNF, hin, hout⟩, ?_⟩
  have hres := cubicAtGivenAnchors m hm x ν ell hν hcompat (B false) (B true) F
    hR hF (hnative false) (hnative true) hNF hin hout
  intro C Γ hC
  obtain ⟨hi, hQi, hΓi, A, hA⟩ := hC false
  obtain ⟨ho, hQo, hΓo, D, hD⟩ := hC true
  rw [← hA] at hi hQi hΓi
  rw [← hD] at ho hQo hΓo
  obtain ⟨σ, z, hσ, hz⟩ := hres A ⟨hi, hQi⟩ D ⟨ho, hQo⟩
  refine ⟨σ, z, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> norm_num
  · rw [hΓo, hΓi]
    exact hz

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form →
      ASDReference.BoundaryNormalForm ν ell bd →
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) →
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) →
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) →
      (((B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) ∧
      (let βR : CircleForm := sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
       let rR := min (SourceOriginalCollarGaugeNormalization.r0 m hm) (innerRadius K)
       BetaSmooth βR ∧ 0 < rR ∧ rR ≤ innerRadius K ∧
       NativeCollarNormalForm K (bd true).val x.val βR rR) ∧
      (∃ F : FlatConnection K,
        F.val.val = (residueB m hm (oldResidue m x)).form ∧
        BoundaryModel.NormalForm K ν ell F.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F.val.val x.val β r) ∧
        (∀ A : FlatConnection unknotRepresentative,
          MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) ∧
        (∀ A : FlatConnection K,
          MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
          ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
            (J = B true ∨ J = F) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val)
      )) ∧
      (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (bd e) y
          let Q := quadraticRows ν (C e) (bd e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
                2 * (z : ℝ) / (ν : ℝ)))) := everyGivenNativeBoundaryCarriesItsOwnFlatClassificationsAndCubicLattice

end KnotHolonomy.ProofExecution20261113.OriginalEveryGivenNativeBoundaryCarriesItsOwnFlatClassificationsAndCubicLattice
