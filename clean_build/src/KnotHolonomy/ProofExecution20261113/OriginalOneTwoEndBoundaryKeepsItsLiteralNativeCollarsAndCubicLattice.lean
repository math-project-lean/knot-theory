import KnotHolonomy.ProofExecution20261113.OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
import KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
import KnotHolonomy.ProofExecution20261113.OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
import KnotHolonomy.ProofExecution20261113.OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
set_option maxHeartbeats 24200000

open KnotHolonomy.ProofExecution20261113
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 26700000
set_option synthInstance.maxHeartbeats 1240000
open KnotHolonomy.ProofExecution20261113
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option maxHeartbeats 34700000
set_option maxRecDepth 19000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
set_option maxHeartbeats 28400000

open Bundle
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice

universe u

/-! Use the original finite-flat classification, gauge-shift, and signed cubic
    on the precise incoming witness whose preferred real period was computed. -/

private def IncomingInput (q : ℝ) : Prop :=
  ∃ A : FlatConnection unknotRepresentative,
    (∀ (x : Complement unknotRepresentative) (v : TangentSpace (𝓡 3) x),
      ∃ c : ℝ, A.val.val x v = c • BoundaryModel.generator) ∧
    (∀ ν ell : ℕ, (ν : ℝ) * q = (ell : ℝ) →
      BoundaryModel.NormalForm unknotRepresentative ν ell A.val) ∧
    (∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
      0 < r ∧ r ≤ innerRadius unknotRepresentative ∧
      NativeCollarNormalForm unknotRepresentative A.val.val q β r) ∧
    ∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
      incomingPreferredRealPeriod A.val.val a = 0

private theorem refinedClassifications :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) → IncomingInput x.val →
    let U : Representative := unknotRepresentative
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let N := fun (k : Representative) (A : FlatConnection k) =>
      ∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius k ∧
        NativeCollarNormalForm k A.val.val x.val β r
    ∃ (I₀ : FlatConnection U) (R F : FlatConnection K),
      R.val.val = (referenceB m hm x.val).form ∧
      F.val.val = (residueB m hm (oldResidue m x)).form ∧
      (∀ (x : Complement U) (v : TangentSpace (𝓡 3) x),
        ∃ c : ℝ, I₀.val.val x v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius U →
        incomingPreferredRealPeriod I₀.val.val a = 0) ∧
      BoundaryModel.NormalForm U ν ell I₀.val ∧
      BoundaryModel.NormalForm K ν ell R.val ∧ BoundaryModel.NormalForm K ν ell F.val ∧
      N U I₀ ∧ N K R ∧ N K F ∧
      (∀ A : FlatConnection U,
        MemLp (fun p => formRows ν A.val p - formRows ν I₀.val p) 2 (patchedConeMeasure U (ν : ℝ)) →
        ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge U, act g I₀.val = A.val) ∧
      (∀ A : FlatConnection K,
        MemLp (fun p => formRows ν A.val p - formRows ν R.val p) 2 (patchedConeMeasure K (ν : ℝ)) →
        ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
          (J = R ∨ J = F) ∧ act g J.val = A.val) := by
  intro m hm x hx ν ell hν hcompat hIncoming U K N
  obtain ⟨I₀, hIdiag, hInormal, hIN, hIperiod⟩ := hIncoming
  have hI := hInormal ν ell hcompat
  let lam := oldResidue m x
  obtain ⟨R, F, hR, hF, _, _, hsR, hsF, hr, hcR, hcF, hnormal, hclass⟩ :=
    every_original_source_meridional_flat_comes_from_the_same_two_actual_normalized_representatives_with_the_exact_gauge_equation
      m hm lam
  obtain ⟨hRn, hFn⟩ := hnormal ν ell hcompat
  let r := min (r0 m hm) (innerRadius K)
  have hp : 0 < r := lt_min hr (innerRadius_pos K)
  have hi : r ≤ innerRadius K := min_le_right _ _
  have hle : r ≤ r0 m hm := min_le_left _ _
  have hRN : N K R :=
    ⟨sourceBeta m hm lam.val (targetReferenceBeta m hm lam.val), r, hsR, hp, hi,
      fun y hy => hcR y (lt_of_lt_of_le hy hle)⟩
  have hFN : N K F :=
    ⟨sourceBeta m hm lam.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lam)),
      r, hsF, hp, hi, fun y hy => hcF y (lt_of_lt_of_le hy hle)⟩
  refine ⟨I₀, R, F, hR, hF, hIdiag, hIperiod, hI, hRn, hFn, hIN, hRN, hFN, ?_, ?_⟩
  · intro A hL
    let y := collarComplementCover U 0
    let paths : (q : Complement U) → Path.Homotopic.Quotient y q :=
      fun q => (canonicalCollarReferencePaths U y).symm.trans (canonicalCollarReferencePaths U q)
    obtain ⟨_, _, g, hg, _⟩ :=
      (the_true_flat_limit_is_meridional_and_is_the_unique_based_gauge_transform_on_the_incoming_end
        U ν ell x.val hν hcompat A I₀ hI hL y paths).2 rfl
    exact ⟨g, hg.2⟩
  · intro A hL
    have hmer :=
      (the_true_flat_limit_is_meridional_and_is_the_unique_based_gauge_transform_on_the_incoming_end
        K ν ell x.val hν hcompat A R hRn hL (SourceCanonicalHolonomyReadback.sourceBasepoint m)
          (canonicalCollarReferencePaths K)).1
    obtain ⟨J, _, hJ, _, g, hg, _⟩ := hclass hx.1 A hmer
    exact ⟨J, g, hJ, hg.2.1⟩

private theorem refinedCubicResidues :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) → IncomingInput x.val →
    let U : Representative := unknotRepresentative
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let μ := fun k : Representative => patchedConeMeasure k (ν : ℝ)
    let L := fun (k : Representative) (A B : FlatConnection k) =>
      MemLp (fun p => formRows ν A.val p - formRows ν B.val p) 2 (μ k) ∧
      MemLp (quadraticRows ν A.val B.val) 2 (μ k)
    let D := fun (k : Representative) (A B : FlatConnection k) =>
      -(1/3 : ℝ) * ∫ p, inner ℝ (formRows ν A.val p - formRows ν B.val p)
        (quadraticRows ν A.val B.val p) ∂μ k
    ∃ (I₀ : FlatConnection U) (R F : FlatConnection K),
      R.val.val = (referenceB m hm x.val).form ∧
      F.val.val = (residueB m hm (oldResidue m x)).form ∧
      (∀ (x : Complement U) (v : TangentSpace (𝓡 3) x),
        ∃ c : ℝ, I₀.val.val x v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius U →
        incomingPreferredRealPeriod I₀.val.val a = 0) ∧
      BoundaryModel.NormalForm U ν ell I₀.val ∧
      BoundaryModel.NormalForm K ν ell R.val ∧ BoundaryModel.NormalForm K ν ell F.val ∧
      (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius U ∧
        NativeCollarNormalForm U I₀.val.val x.val β r) ∧
      (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
        NativeCollarNormalForm K R.val.val x.val β r) ∧
      (∀ A : FlatConnection U, L U A I₀ →
        ∀ C : FlatConnection K, L K C R →
          ∃ σ z : ℤ, (σ = 0 ∨ σ = 1) ∧
            D K C R - D U A I₀ = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
                2 * (z : ℝ) / (ν : ℝ))) := by
  intro m hm x hx ν ell hν hcompat hIncoming U K μ L D
  obtain ⟨I₀, R, F, hR, hF, hIdiag, hIperiod, hIn, hRn, hFn, hI, hNR, hNF, hin, hout⟩ :=
    refinedClassifications
      m hm x hx ν ell hν hcompat hIncoming
  refine ⟨I₀, R, F, hR, hF, hIdiag, hIperiod, hIn, hRn, hFn, hI, hNR, ?_⟩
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

theorem the_same_exact_two_end_boundary_retains_both_literal_native_forms_and_the_actual_cubic_lattice :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val β r) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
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
                2 * (z : ℝ) / (ν : ℝ)) := by
  intro m hm x hx ν ell hν hcompat K
  obtain ⟨I₀, R, _, hR, _, hIdiag, hIperiod, hI₀, hRn, _, hIN, hRN, hres⟩ :=
    refinedCubicResidues
      m hm x hx ν ell hν hcompat
      (the_original_incoming_reference_has_its_own_exact_real_preferred_longitude_period x.val)
  let B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e) := by
    intro e
    cases e
    · exact I₀
    · exact R
  refine ⟨B, ?_⟩
  intro bd
  refine ⟨hR, ?_, ?_, hIperiod, ?_, ?_, ?_⟩
  · intro e
    cases e
    · exact hI₀
    · exact hRn
  · intro e y v
    cases e
    · exact hIdiag y v
    · change ∃ c : ℝ, R.val.val y v = c • BoundaryModel.generator
      rw [hR]
      exact OriginalASDEndHessianCylinderParametrix.CartanDetails.normalized_reference_diagonal
        m hm (oldResidue m x) y v
  · intro e
    cases e
    · exact hIN
    · exact hRN
  · intro disk S hbd e y v w
    rw [hbd]
    change KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.curvature
      (B e).val y v w = 0
    rw [(B e).property y]
    rfl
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

end KnotHolonomy.ProofExecution20261113.OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
