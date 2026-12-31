import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFullAxisEquationGainsTwoJetsOnEverySmallerBall
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDLiteralHigherOperatorAndEndEnergiesAssembleTheSameInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisScalarInverseBootstrapsTheSameSolution
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularInverseTakesTheSameHighTargetAllTheWay
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFiniteBodyAtlasReturnsTheSameHighInverseBody
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped MatrixOrder InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyHighNativeReturn
universe u

private def recordBodyReturnBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn ("B1526:" ++ stage ++ ":NOT_PASS")
  stderr.flush

run_cmd recordBodyReturnBoundary "BEGIN"

private theorem cutoff_from_literal_values
    {M C : Type*} (endMap : Bool → C → M) (residual : C → ℝ)
    {w w' : M → ℝ}
    (hEnd : ∀ e z, w (endMap e z) = residual z)
    (hEnd' : ∀ e z, w' (endMap e z) = residual z)
    (hMiddle : ∀ p ∉ range (endMap false) ∪ range (endMap true), w p = 1)
    (hMiddle' : ∀ p ∉ range (endMap false) ∪ range (endMap true), w' p = 1) :
    w = w' := by
  funext p
  by_cases hp : p ∈ range (endMap false) ∪ range (endMap true)
  · rcases hp with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact (hEnd false z).trans (hEnd' false z).symm
    · exact (hEnd true z).trans (hEnd' true z).symm
  · exact (hMiddle p hp).trans (hMiddle' p hp).symm

private theorem continuous_operator_eq_on_core
    {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] [T2Space Y]
    {Core : Type*} (core : Core → A)
    (hDense : DenseRange core) {F G : A → Y}
    (hF : Continuous F) (hG : Continuous G)
    (hCore : ∀ a, F (core a) = G (core a)) : F = G := by
  funext x
  have hsubset : closure (range core) ⊆ {x | F x = G x} :=
    closure_minimal (fun _ ⟨a, ha⟩ => ha ▸ hCore a) (isClosed_eq hF hG)
  exact hsubset (hDense x)

private theorem literal_extended_low_operator_eq
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F F' : X →L[ℝ] Y) (g g' : ℝ →L[ℝ] Y)
    (R R' : WithLp 2 (X × ℝ) ≃L[ℝ] Y)
    (hF : F = F') (hg : g = g')
    (hR : ∀ d, R d = F (WithLp.ofLp d).1 + g (WithLp.ofLp d).2)
    (hR' : ∀ d, R' d = F' (WithLp.ofLp d).1 + g' (WithLp.ofLp d).2) :
    R = R' := by
  ext d
  rw [hR, hR', hF, hg]

private theorem ordered_word_sum_bound
    {V A : Type*} [MeasurableSpace V] [NormedAddCommGroup A]
    {μ : Measure V} {k : ℕ}
    (jets : List (Fin 4) → Lp A 2 μ) (C t : ℝ)
    (hJet : ∀ w, w.length ≤ k → ‖jets w‖ ≤ C * t) :
    (∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖) ≤
      ((∑ j : Fin (k + 1), (Fintype.card (Fin j.val → Fin 4) : ℝ)) * C) * t := by
  calc
    _ ≤ ∑ j : Fin (k + 1), ∑ _a : Fin j.val → Fin 4, C * t := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro a _
      apply hJet
      simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp j.isLt
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, Finset.sum_mul]

private theorem compact_affine_cutoff
    {V P : Type*} [NormedAddCommGroup V]
    (coord : V ≃ₜ V) (fromCoord : V → P)
    (W Q : Set V) (χ₀ : V → ℝ) (χ : P → ℝ)
    (hQ : IsCompact Q) (hSmall : Q ⊆ coord '' W)
    (hLocal : ∀ z ∈ coord '' W, χ₀ z = χ (fromCoord z))
    (hSupport : tsupport χ₀ ⊆ Q) :
    ∃ Qhat : Set V,
      Qhat = coord.symm '' Q ∧ IsCompact Qhat ∧ Qhat ⊆ W ∧
      tsupport (χ₀ ∘ coord) ⊆ Qhat ∧
      (∀ z ∈ W, (χ₀ ∘ coord) z = χ (fromCoord (coord z))) := by
  refine ⟨coord.symm '' Q, rfl, hQ.image coord.symm.continuous, ?_, ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hSmall hx
    simpa only [Homeomorph.symm_apply_apply] using hp
  · have hComp : tsupport (χ₀ ∘ coord) ⊆ coord ⁻¹' Q := by
      apply closure_minimal _ (hQ.isClosed.preimage coord.continuous)
      intro z hz
      exact hSupport (subset_closure hz)
    intro z hz
    exact ⟨coord z, hComp hz, coord.symm_apply_apply z⟩
  · intro z hz
    exact hLocal (coord z) ⟨z, hz, rfl⟩

private theorem radial_plateau
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (center : V) (r : ℝ) (hr : 0 < r) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Metric.closedBall center r ∧
      (∀ x ∈ Metric.ball center (r / 2), χ x = 1) ∧
      ∀ (d : V ≃ₗᵢ[ℝ] V), d center = center → ∀ x, χ (d x) = χ x := by
  let χ : V → ℝ := fun x =>
    Real.smoothTransition ((r ^ 2 - ‖x - center‖ ^ 2) / (r ^ 2 - (r / 2) ^ 2))
  have hden : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith [sq_pos_of_pos hr]
  have hDiff : ContDiff ℝ ∞ χ := by
    have hNorm : ContDiff ℝ ∞ (fun x : V => ‖x - center‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hNorm).div_const _)
  refine ⟨χ, hDiff, closure_minimal ?_ Metric.isClosed_closedBall, ?_, ?_⟩
  · intro x hx
    by_contra hNot
    apply hx
    apply Real.smoothTransition.zero_of_nonpos
    rw [Metric.mem_closedBall, dist_eq_norm] at hNot
    push Not at hNot
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - center)]) hden.le
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hden]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    nlinarith [norm_nonneg (x - center)]
  · intro d hd x
    have hNorm : ‖d x - center‖ = ‖x - center‖ := by
      calc
        _ = ‖d x - d center‖ := congrArg (fun t => ‖d x - t‖) hd.symm
        _ = ‖x - center‖ := by rw [← map_sub, d.norm_map]
    simp only [χ, hNorm]

private theorem supported_finite_native_sum
    {P I : Type*} [MeasurableSpace P] {μ : Measure P} [Fintype I]
    {J : Type*} [Fintype J]
    {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (X : Submodule ℝ (PiLp 2 (fun j : J => Lp (V j) 2 μ))) (i₀ : J)
    (χ : I → P → ℝ) (β : P → ℝ) (z : P → V i₀)
    (piece : I → X) (bound : I → ℝ)
    (hBound : ∀ i, ‖piece i‖ ≤ bound i)
    (hEach : ∀ i, (fun q : P => (piece i).val.ofLp i₀ q) =ᵐ[μ] fun q => (χ i q)^2 • z q)
    (hSquare : ∀ q, (∑ i, (χ i q)^2) = β q) :
    ∃ body : X, ‖body‖ ≤ ∑ i, bound i ∧
      (fun q : P => body.val.ofLp i₀ q) =ᵐ[μ] fun q => β q • z q := by
  classical
  let body : X := ∑ i, piece i
  refine ⟨body, (norm_sum_le Finset.univ piece).trans (Finset.sum_le_sum fun i _ => hBound i), ?_⟩

  have hVal : body.val = ∑ i, (piece i).val :=
    map_sum X.subtype piece Finset.univ
  have hRead (s : Finset I) :
      (fun q : P => (∑ i ∈ s, (piece i).val).ofLp i₀ q) =ᵐ[μ]
        fun q => ∑ i ∈ s, (piece i).val.ofLp i₀ q := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, PiLp.zero_apply]
      filter_upwards [Lp.coeFn_zero (V i₀) (2 : ℝ≥0∞) μ] with q hq
      exact hq
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, PiLp.add_apply]
      filter_upwards [Lp.coeFn_add ((piece i).val.ofLp i₀) ((∑ j ∈ s, (piece j).val).ofLp i₀), ih] with q hq hq'
      exact hq.trans (congrArg ((piece i).val.ofLp i₀ q + ·) hq')
  rw [hVal]
  filter_upwards [hRead Finset.univ, ae_all_iff.mpr hEach] with q hq hi
  rw [hq, Finset.sum_congr rfl (fun i _ => hi i), ← Finset.sum_smul, hSquare]

run_cmd recordBodyReturnBoundary "FINITENESS_AND_LITERAL_VALUES"




set_option linter.style.haveILetI false in
theorem the_same_literal_compact_body_has_its_high_native_piece_for_the_original_low_inverse :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat → 4 ≤ S.order →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    (∀ e, Measurable (r e)) →
    ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
    let Jet0 := ASDDomains.JetSpace S.measure 0 0;
    let Native0 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 0;
    let Jet2 := ASDDomains.JetSpace S.measure 0 2;
    let Native2 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 2;
    ∀ (X : Submodule ℝ Jet2) [CompleteSpace X]
      (Y : Submodule ℝ Jet0),
      (X : Set Jet2) = Native2 → (Y : Set Jet0) = Native0 →
    ∀ (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ y : Y, (encY y).val = y.val) →
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core2) =>
        encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core2) (p : P) => S.weight p • a.val.val p;
      (∀ a : Core2, readX (liftCore a) = physicalCore a ∧
        CovariantSobolev.SmoothTensor ad (physicalCore a)) →
      ∀ (Nref : X →L[ℝ] Y) (Qref : Y →L[ℝ] X),
        (∀ a : Core2, ∀ᵐ p ∂S.measure,
          readY (Nref (liftCore a)) p 0 = Δref (physicalCore a) p 0) →
        IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp Nref : X →L[ℝ] X) →
        IsCompactOperator (ContinuousLinearMap.id ℝ Y - Nref.comp Qref : Y →L[ℝ] Y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q (fun _ => v) = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      (∀ q ∈ region false,
        OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle false q
          (ζ q 0) = AdjointModelIdentification.modelIdentification.val.symm FixedCone.referenceColor) →
    ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
      let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
      let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
      let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
      let EndR := fun e : Bool => Lp SU2HilbertTrace.HilbertSU2 2 (μb e);
      let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
      let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2;
      let V := lp (fun _ : ℕ => ℂ) 2;
      ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
        (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
        (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → V →ₗ.[ℂ] V),
        (∀ e x, let xy := WithLp.ofLp (readScalar e x);
          readScalar e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
        (∀ e (f : EndR e), (fun y : B e => ι e f y) =ᵐ[μb e]
          fun y => FixedCone.zeroFormInclusion (f y)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔
          let xx := WithLp.ofLp (readScalar e x);
          let yy := WithLp.ofLp (readScalar e y);
          (∃ z : EndH e, (ι e xx.1,z) ∈ (H e).graph ∧ (z,ι e yy.1) ∈ (H e).graph) ∧
          (∃ z : EndH e, (ι e xx.2,z) ∈ (H e).graph ∧ (z,ι e yy.2) ∈ (H e).graph)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔ ∀ j : ℕ,
          b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        ∀ γ : ℝ, 0 < γ → 0 < S.delta false → S.delta false < γ →
          freq false 0 = 0 →
          (∀ e j, γ ≤ freq e j ∨ e = false ∧ j = 0 ∧ freq e j = 0) →
        let color := FixedCone.referenceColor;
        ∀ hc : MemLp (fun _ : B false => color) 2 (μb false),
          let fR := hc.toLp (fun _ : B false => color);
          0 < ‖fR‖⁻¹ →
          readScalar false (b 0) = WithLp.toLp 2 (‖fR‖⁻¹ • fR,0) →
        let step : Bool → ℝ → P → ℝ := by
          classical
          exact fun e a q =>
            if q ∈ region e then Real.smoothTransition (r e q-a) else 0;
        let cR : Tensor 0 := fun q => step false 2 q • ζ q;
        ∀ (L₀ : X →L[ℝ] Y) (gR : ℝ →L[ℝ] Y) (Rlow : D ≃L[ℝ] Y),
          (∀ a : Core2, ∀ᵐ p ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0) →
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gR c) p 0 = ΔA (c • cR) p 0) →
          (∀ x : D, Rlow x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) →
          (∀ x : X, (encX x).val = x.val) →
          let k := S.order + 1;
          let h := S.order - 1;
          let Jet := fun j : ℕ => ASDDomains.JetSpace μ 0 j;
          let Native := fun j : ℕ => ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 0 j;
          let M := Completion.Ambient disk;
          let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
          ∀ (bodyWeight : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ bodyWeight → HasCompactSupport bodyWeight →
            (∀ (e : Bool) (z : cyl), bodyWeight (em e z) =
              Real.cos ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2))) →
            (∀ q ∉ Set.range (em false) ∪ Set.range (em true), bodyWeight q = 1) →
            ∀ (XA : Submodule ℝ (ASDDomains.JetSpace μ 1 S.order)),
              (XA : Set (ASDDomains.JetSpace μ 1 S.order)) =
                ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 1 S.order →
            ∀ (Xhigh : Submodule ℝ (Jet k)) (Yhigh : Submodule ℝ (Jet h)),
              (Xhigh : Set (Jet k)) = Native k → (Yhigh : Set (Jet h)) = Native h →
              ∀ (loY : Yhigh →L[ℝ] Y), (∀ y : Yhigh, (loY y).val.ofLp 0 = y.val.ofLp 0) →
            (∀ s : Completion.Surface disk,
              let C := S.atlas.charts s;
              let V := Model 4;
              let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
              let φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
              let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart;
              let pc := ASDAdjoint.coverPoint ν C.chart;
              let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
              let nF := Module.finrank ℝ ad;
              let F := EuclideanSpace ℝ (Fin nF);
              let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
              let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
              let vol := (volume : Measure V);
              let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
              let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
              ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (finiteΓ : Fintype Gamma)
                (q₀ : P) (R : ℝ), 0 < R ∧
                let ec := originalComplementAdaptedChart S.completion C.chart q₀;
                let isDeck := fun (a : Gamma) (j : ℤ) =>
                  (∀ x : V, a.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                  (∀ v : ad, a.val.2 v = C.isotropy j v);
                let act := fun (a : Gamma) (f : V → ad) (x : V) => a.val.2 (f (a.val.1.symm x));
                let B := Metric.ball x₀ R;
                let flat := vol.restrict B;
                let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
                let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                  (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' B);
                (∀ a : Gamma, ∃ j : ℤ, isDeck a j) ∧ (∀ j : ℤ, ∃ a : Gamma, isDeck a j) ∧
                (∀ a : Gamma, a.val.1 x₀ = x₀) ∧
                x₀ ∈ U ∧ φ x₀ = Completion.surfaceMap disk s ∧
                Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
                (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) ∧
                (∀ r : ℝ, 0 < r → r < R →
                  let Q := Metric.closedBall x₀ r;
                  let Ph := {q : P | q.val ∈ φ '' Q};
                  Ph ⊆ ec.target ∧ (∀ z : Off, pc z ∈ Ph ↔ z.val ∈ Q)) ∧
                ∃ A > (0 : ℝ), ∀ y : Yhigh,
                  let x := (WithLp.ofLp (Rlow.symm (loY y))).1;
                  let T := fun q : P => (S.weight q)⁻¹ • readX x q;
                  ∃ (u : Lp ad 2 phys) (jets : List (Fin 4) → Lp F 2 flat),
                    (∀ a : Gamma, act a (fun p : V => u p) =ᵐ[phys] (fun p : V => u p)) ∧
                    ((fun z : Off => u z.val) =ᵐ[mZ] fun z => C.fiberIsometry z (T (pc z) 0)) ∧
                    ((fun p : V => jets [] p) =ᵐ[flat] fun p => e (u p)) ∧
                    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                      ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
                        (∫ p : V, inner ℝ (jets (i :: word) p) (v p) ∂flat) =
                          -(∫ p : V, inner ℝ (jets word p) (δ i v p) ∂flat)) ∧
                    ∀ word, word.length ≤ k → ‖jets word‖ ≤ A * ‖y‖) →
                ∃ Dbody > (0 : ℝ), ∀ y : Yhigh,
                  let x := (WithLp.ofLp (Rlow.symm (loY y))).1;
                  ∃ body : Xhigh, ‖body‖ ≤ Dbody * ‖y‖ ∧
                    (fun q : P => body.val.ofLp 0 q) =ᵐ[μ]
                      fun q => (bodyWeight q.val)^2 • x.val.ofLp 0 q := by
  classical
  intro K disk ν omega S hGeom hFlat hOrder hRegular P
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    W Tensor Phys cyl off g ad region time hOpen hDisj hRegion hTime hTimeMeas
    aSol aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    Jet0 Native0 Jet2 Native2 X _ Y hX hY encX encY readX readY
    hEncY hPhysX hPhysY hLinearX hLinearY Δref ΔA Core2 liftCore physicalCore
    hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit μ coefficientBasis D hζValue
    hν z₀ Kb B μb EndR EndH H spectral b freq readScalar ι TB
    hRot hι hNativeGraph hDiag γ hγ hδ hGap hFreqZero hFreqGap color hc fR hfInv hb
    step cR L₀ gR Rlow hL₀ hGR hRlow hEncX k h Jet Native M em
    bodyWeight hBodySmooth hBodyCompact hBodyEnd hBodyMiddle XA hXA Xhigh Yhigh hXhigh hYhigh loY hLoY
    hAxisWindows
  let E := S.bundle
  let J := S.adjoint
  let V := Model 4
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let val (T : Tensor 0) (q : P) : Z :=
    CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      ad g q coefficientBasis (T q)
  obtain ⟨hWeightEnd, hWeightSmooth, hWeightRange, _⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hPos (q : P) : 0 < S.weight q := (hWeightRange q).1
  have hReadY (y : Y) : val (readY y) =ᵐ[μ] fun q => S.weight q • y.val.ofLp 0 q := by
    have hy := hPhysY y
    change (fun q => CovariantWeakSobolev.weightedTensor ad g coefficientBasis
      (fun _ => 1) (readY y) q) =ᵐ[μ] fun q => S.weight q • (encY y).val.ofLp 0 q at hy
    rw [hEncY y] at hy
    filter_upwards [hy] with q hq
    change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      ad g q coefficientBasis (readY y q) = _
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hq
  have hYfaith (v v' : Y)
      (hv : ∀ᵐ q ∂μ, readY v q 0 = readY v' q 0) : v = v' := by
    have hzero : (fun q : P => v.val.ofLp 0 q) =ᵐ[μ] fun q => v'.val.ofLp 0 q := by
      filter_upwards [hv, hReadY v, hReadY v'] with q hq h₁ h₂
      have hTensor : readY v q = readY v' q := by
        apply ContinuousMultilinearMap.ext
        intro p
        have hp : p = 0 := funext fun j => Fin.elim0 j
        rwa [hp]
      have hRead : val (readY v) q = val (readY v') q :=
        congrArg (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
          ad g q coefficientBasis) hTensor
      calc
        _ = (S.weight q)⁻¹ • (S.weight q • v.val.ofLp 0 q) := by
          rw [smul_smul, inv_mul_cancel₀ (hPos q).ne', one_smul]
        _ = (S.weight q)⁻¹ • (S.weight q • v'.val.ofLp 0 q) := by
          rw [← h₁, ← h₂, hRead]
        _ = _ := by rw [smul_smul, inv_mul_cancel₀ (hPos q).ne', one_smul]
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = (0 : Fin 1) := Fin.eq_zero _
    subst i
    exact Lp.ext hzero
  have hDenseLift : DenseRange liftCore := by
    have hBase : DenseRange (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2) := by
      rw [DenseRange, Subtype.dense_iff]
      rintro v hv
      change v ∈ closure (range (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2)) at hv
      apply closure_mono _ hv
      rintro _ ⟨a, rfl⟩
      exact ⟨ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a, ⟨a, rfl⟩, rfl⟩
    exact encX.symm.surjective.denseRange.comp hBase encX.symm.continuous
  have hSameLow (L' : X →L[ℝ] Y) (g' : ℝ →L[ℝ] Y) (R' : D ≃L[ℝ] Y)
      (hL' : ∀ a : Core2, ∀ᵐ p ∂μ, readY (L' (liftCore a)) p 0 = ΔA (physicalCore a) p 0)
      (hg' : ∀ c : ℝ, ∀ᵐ p ∂μ, readY (g' c) p 0 = ΔA (c • cR) p 0)
      (hR' : ∀ d : D, R' d = L' (WithLp.ofLp d).1 + g' (WithLp.ofLp d).2) :
      R' = Rlow := by
    have hClosed : L' = L₀ := by
      apply ContinuousLinearMap.ext
      intro x
      have heq (a : Core2) : L' (liftCore a) = L₀ (liftCore a) := by
        apply hYfaith
        filter_upwards [hL' a, hL₀ a] with q hq hq'
        exact hq.trans hq'.symm
      exact congrFun (continuous_operator_eq_on_core liftCore hDenseLift L'.continuous L₀.continuous heq) x
    have hCartan : g' = gR := by
      apply ContinuousLinearMap.ext
      intro c
      apply hYfaith
      filter_upwards [hg' c, hGR c] with q hq hq'
      exact hq.trans hq'.symm
    exact literal_extended_low_operator_eq L' L₀ g' gR R' Rlow hClosed hCartan hR' hRlow
  run_tac liftM (recordBodyReturnBoundary "SAME_ACTUAL_LOW")
  have regular :=
    OriginalASDActualRegularInverseTakesTheSameHighTargetAllTheWay.the_actual_regular_scalar_inverse_gains_the_required_two_orders_from_its_same_native_high_target
      S hGeom hFlat hOrder hRegular hFrames region time hOpen hDisj hRegion hTime hTimeMeas
      aSol aRef aH hAReal hAWeighted Aactual hAc DA model X Y hX hY encX encY readX readY
      hEncY hPhysX hPhysY hLinearX hLinearY hCore Nref Qref hNref hQx hQy
      ζ hζ hPar hUnit hζValue hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
      γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb
  obtain ⟨Lreg, gReg, gRefReg, opReg, opRefReg, hCartanReg, hLReg, hgReg, hgRefReg,
    hOpReg, hOpRefReg, hCompReg, hFredReg, hFredRefReg, hCokerReg, hRgReg, hRgRefReg,
    hIdxReg, hIdxRefReg, RrangeReg, Rreg, hRrangeReg, hRreg, hInvReg,
    hRightReg, hLeftReg, Creg, hCreg, hCregRange, hCregFull, hWeakReg, hRegWindows⟩ := regular
  have hEqReg : Rreg = Rlow :=
    hSameLow Lreg gReg Rreg hLReg hgReg (fun d => (hRreg d).trans (hOpReg d))
  let input (y : Yhigh) := (WithLp.ofLp (Rlow.symm (loY y))).1
  let T (y : Yhigh) : Tensor 0 := fun q => (S.weight q)⁻¹ • readX (input y) q
  have hT (y : Yhigh) : MemLp (val (T y)) 2 μ ∧ val (T y) =ᵐ[μ] fun q => (input y).val.ofLp 0 q := by
    have ht := hPhysX (input y)
    change (fun q => CovariantWeakSobolev.weightedTensor ad g coefficientBasis
      (fun _ => 1) (readX (input y)) q) =ᵐ[μ]
      fun q => S.weight q • (encX (input y)).val.ofLp 0 q at ht
    rw [hEncX (input y)] at ht
    have ht' : val (readX (input y)) =ᵐ[μ] fun q => S.weight q • (input y).val.ofLp 0 q := by
      filter_upwards [ht] with q hq
      change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
        ad g q coefficientBasis (readX (input y) q) = _
      simpa only [CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hq
    have hTzero : val (T y) =ᵐ[μ] fun q => (input y).val.ofLp 0 q := by
      filter_upwards [ht'] with q hq
      change (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
        ad g q coefficientBasis) ((S.weight q)⁻¹ • readX (input y) q) = (input y).val.ofLp 0 q
      rw [map_smul]
      change (S.weight q)⁻¹ • val (readX (input y)) q = (input y).val.ofLp 0 q
      rw [hq, smul_smul, inv_mul_cancel₀ (hPos q).ne', one_smul]
    exact ⟨(Lp.memLp ((input y).val.ofLp 0)).ae_eq hTzero.symm, hTzero⟩
  run_tac liftM (recordBodyReturnBoundary "REGULAR_INVERSE_MATCHED")
  obtain ⟨_, _, _, _, _, _, _, _, _, endWeight, nativeBody, _, hNativeBodySmooth,
    hNativeBodyCompact, _, hNativeBodyNonneg, hNativeBodyEnd, hNativeBodyMid, hNativePartition,
    _, _, hNativeBodyLift⟩ :=
    OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets
      S hGeom
  have hSameBody : nativeBody = bodyWeight :=
    cutoff_from_literal_values em
      (fun z : cyl => Real.cos ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2)))
      (fun e z => (hNativeBodyEnd e z).2.2) hBodyEnd
      (fun q hq => (hNativeBodyMid q hq).1) hBodyMiddle
  let supportBody := tsupport nativeBody
  let β := fun q : P => nativeBody q.val
  let C := S.atlas.charts
  let U (s : Completion.Surface disk) := ASDGeometry.uniformizingSource G ν (C s).chart
  let cover (s : Completion.Surface disk) := ASDGeometry.uniformizingMap G ν (C s).chart
  let Lift (f : P → ℝ) (s : Completion.Surface disk) (v : V → ℝ) :=
    ContDiffOn ℝ ∞ v (U s) ∧
    (∀ (j : ℤ) (x : V), x ∈ U s → v (ASDAdjoint.deckCoordinates ν j x) = v x) ∧
    ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
      v z.val = f (ASDAdjoint.coverPoint ν (C s).chart z)
  have hβSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β :=
    hNativeBodySmooth.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hβOff (q : P) (hq : q.val ∉ supportBody) : β q = 0 := by
    by_contra hne
    exact hq (subset_closure hne)
  have hβLift (s : Completion.Surface disk) :
      ∃ f : V → ℝ, Lift β s f ∧ ∀ x ∈ U s, cover s x ∉ supportBody → f x = 0 := by
    obtain ⟨hSmooth, _, hDeck, hOff, _⟩ := hNativeBodyLift s
    exact ⟨nativeBody ∘ cover s, ⟨hSmooth, fun j x hx => (hDeck j).1 hx, fun _ => rfl⟩, hOff⟩
  let Return (site : Option (Completion.Surface disk)) (Q : Set V) (wide : Set M) :=
    ∀ (χ : P → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) →
      (∀ q : P, q.val ∉ wide → χ q = 0) →
      (∀ s, site = some s → ∃ ci : V → ℝ, Lift χ s ci ∧ ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ Q) →
      ∃ D > (0 : ℝ), ∀ y : Yhigh, ∃ out : Xhigh, ‖out‖ ≤ D * ‖y‖ ∧
        (fun q : P => out.val.ofLp 0 q) =ᵐ[μ] fun q => (χ q)^2 • (input y).val.ofLp 0 q
  have hNativeRead (χ : P → ℝ) (y : Yhigh) (out : Xhigh)
      (hzero : (fun q : P => out.val.ofLp 0 q) =ᵐ[μ] val (fun q => (χ q)^2 • T y q)) :
      (fun q : P => out.val.ofLp 0 q) =ᵐ[μ] fun q => (χ q)^2 • (input y).val.ofLp 0 q := by
    filter_upwards [hzero, (hT y).2] with q hq hq'
    have hsmul : val (fun p => (χ p)^2 • T y p) q = (χ q)^2 • val (T y) q :=
      (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
        ad g q coefficientBasis).map_smul ((χ q)^2) (T y q)
    exact hq.trans (hsmul.trans (congrArg ((χ q)^2 • ·) hq'))
  let wordCount : ℝ := ∑ j : Fin (k+1), (Fintype.card (Fin j.val → Fin 4) : ℝ)
  have hWordCount : 0 ≤ wordCount := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hAtlasAtoms : ∀ x : M,
      ∃ (site : Option (Completion.Surface disk)) (Q : Set V) (seed : V → ℝ)
        (plate wide : Set M) (Φ : M → ℝ),
        IsOpen plate ∧ x ∈ plate ∧ (∀ x ∈ plate, Φ x = 1) ∧
        Continuous Φ ∧ (∀ x, 0 ≤ Φ x) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
        IsCompact wide ∧ (∀ x ∉ wide, Φ x = 0) ∧
        (∀ s, ∃ f : V → ℝ, Lift (fun p : P => Φ p.val) s f ∧
          Set.EqOn f (Φ ∘ cover s) (U s)) ∧
        (∀ s, site = some s → IsCompact Q ∧ Q ⊆ U s ∧ wide ⊆ cover s '' Q ∧
          Lift (fun p : P => Φ p.val) s seed ∧ ContDiff ℝ ∞ seed ∧ tsupport seed ⊆ Q) ∧
        Return site Q wide := by
    intro x
    by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
    · rcases hx with ⟨s, rfl⟩
      obtain ⟨Γ, finiteΓ, q₀, R, hR, hFromDeck, hToDeck, hCenterDeck, hCenterU, hCenter,
        hClosedU, hBox, hChart, hPhysical, Dwin, hDwin, hJets⟩ := hAxisWindows s
      letI : Fintype Γ := finiteΓ
      let x₀ := (C s).chart.chart.symm (Completion.surfaceMap disk s)
      let r := R / 2
      let Q := Metric.closedBall x₀ r
      have hr : 0 < r := half_pos hR
      have hrR : r < R := half_lt_self hR
      have hQ : IsCompact Q := isCompact_closedBall x₀ r
      have hQU : Q ⊆ U s := (Metric.closedBall_subset_closedBall hrR.le).trans hClosedU
      obtain ⟨radial, hRadial, hRadialSupp, hBallOne, hRadialIso⟩ := radial_plateau x₀ r hr
      have hRadialDeck (j : ℤ) (z : V) : radial (ASDAdjoint.deckCoordinates ν j z) = radial z := by
        obtain ⟨a, ha, _⟩ := hToDeck j
        rw [← ha z]
        exact hRadialIso a.val.1 (hCenterDeck a) z
      obtain ⟨_, _, _, bumpData⟩ :=
        OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient.same_full_axis_scalar_bump_has_the_literal_ambient_plateau_and_all_its_native_lifts
          S hGeom s
      obtain ⟨hWide, hΦSmooth, _, _, _, Φ, hΦCont, _, hΦSupport, hΦNonneg, hΦEq, hΦRead,
        hPlateOpen, hΦOne, hΦLift⟩ := bumpData Q hQ hQU radial hRadial hRadialSupp hRadialDeck
      let wide := cover s '' tsupport radial
      let plate := cover s '' (U s ∩ interior {z : V | radial z = 1})
      let seed : V → ℝ := fun z => (radial z)^2
      have hPlateCenter : Completion.surfaceMap disk s ∈ plate := by
        have hIn : Metric.ball x₀ (r/2) ⊆ interior {z : V | radial z = 1} :=
          interior_maximal hBallOne Metric.isOpen_ball
        exact ⟨x₀, ⟨hCenterU, hIn (Metric.mem_ball_self (half_pos hr))⟩, hCenter⟩
      have hΦOff (x : M) (hx : x ∉ wide) : Φ x = 0 := by
        by_contra hne
        exact hx (hΦSupport (subset_closure hne))
      have hSelectedLift : Lift (fun p : P => Φ p.val) s seed := by
        refine ⟨(hRadial.pow 2).contDiffOn, ?_, ?_⟩
        · intro j z hz
          exact congrArg (fun t : ℝ => t^2) (hRadialDeck j z)
        · intro z
          exact (hΦRead z.val z.property.1).symm
      refine ⟨some s, Q, seed, plate, wide, Φ, hPlateOpen, hPlateCenter, hΦOne,
        hΦCont, hΦNonneg, hΦSmooth.congr hΦEq, hWide, hΦOff, ?_, ?_, ?_⟩
      · intro t
        obtain ⟨ft, hft, _, hDeckft, hReadft, _, hEqft⟩ := hΦLift t
        exact ⟨ft, ⟨hft, hDeckft, fun z => (hReadft z).trans (hΦEq _).symm⟩, hEqft⟩
      · intro t hst
        have he : s = t := Option.some.inj hst
        subst t
        have hSeedSupp : tsupport seed ⊆ Q := by
          simp only [seed, pow_two]
          exact (tsupport_mul_subset_left (f := radial) (g := radial)).trans hRadialSupp
        exact ⟨hQ, hQU, Set.image_mono hRadialSupp, hSelectedLift, hRadial.pow 2, hSeedSupp⟩
      · intro χ hχ hχRange hχOff hχLift
        obtain ⟨cut, ⟨hCutOn, hCutDeckRaw, hCutOff⟩, hCut, hCutSupp⟩ := hχLift s rfl
        have hUMap (a : Γ) : MapsTo (a.val.1 : V → V) (U s) (U s) := by
          obtain ⟨j, hj, _⟩ := hFromDeck a
          intro z hz
          rw [hj z]
          exact (C s).deck_source j z hz
        have hCutZero (z : V) (hz : z ∉ U s) : cut z = 0 := by
          by_contra hne
          exact hz (hQU (hCutSupp (subset_closure hne)))
        have hCutDeck (a : Γ) (z : V) : cut (a.val.1 z) = cut z := by
          by_cases hz : z ∈ U s
          · obtain ⟨j, hj, _⟩ := hFromDeck a
            rw [hj z]
            exact hCutDeckRaw j z hz
          · have hi : a.val.1 z ∉ U s := by
              intro h
              have h' := hUMap a⁻¹ h
              apply hz
              simpa only [Subgroup.coe_inv, Prod.fst_inv, LinearIsometryEquiv.inv_def,
                LinearIsometryEquiv.symm_apply_apply] using h'
            rw [hCutZero _ hi, hCutZero _ hz]
        let cutSq := fun z : V => (cut z)^2
        have hCutSqSupp : tsupport cutSq ⊆ Q := by
          simp only [cutSq, pow_two]
          exact (tsupport_mul_subset_left (f := cut) (g := cut)).trans hCutSupp
        have hSquareRange (q : P) : 0 ≤ (χ q)^2 ∧ (χ q)^2 ≤ 1 := by
          have hq := hχRange q
          exact ⟨sq_nonneg _, by nlinarith only [hq.1, hq.2, mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]⟩
        obtain ⟨hPhEc, hPhOff⟩ := hPhysical r hr hrR
        obtain ⟨Dret, hDret, hRet⟩ :=
          OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch.the_same_compact_equivariant_scalar_solution_returns_its_actual_native_higher_patch
            S (by exact_mod_cast hν) hGeom (fun p => (hFrames p).1) (fun p => (hFrames p).2.2.2)
            s Γ hFromDeck hToDeck q₀ k x₀ R r hr hrR hCenterDeck hClosedU hBox hChart
            hPhEc hPhOff (fun q => (χ q)^2) cutSq ((hχ.continuous.pow 2).measurable)
            hSquareRange (fun q hq => by
              rw [hχOff q (fun hqw => hq (Set.image_mono hRadialSupp hqw))]
              simp)
            (hCut.pow 2) hCutSqSupp
            (fun a z => congrArg (fun t : ℝ => t^2) (hCutDeck a z))
            (fun z => congrArg (fun t : ℝ => t^2) (hCutOff z)) Xhigh hXhigh
        let d := Dret * (wordCount * Dwin + 1)
        have hd : 0 < d :=
          mul_pos hDret (add_pos_of_nonneg_of_pos (mul_nonneg hWordCount hDwin.le) zero_lt_one)
        refine ⟨d, hd, ?_⟩
        intro y
        obtain ⟨u, jets, hAct, hURead, hZero, hWeak, hEst⟩ := hJets y
        obtain ⟨out, _, _, hBound, _, hOut0⟩ := hRet u (T y) hAct (hT y).1 hURead jets hZero hWeak
        refine ⟨out, hBound.trans ?_, hNativeRead χ y out hOut0⟩
        have hSum := ordered_word_sum_bound jets Dwin ‖y‖ hEst
        have hScale := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (a := wordCount * Dwin) zero_le_one) (norm_nonneg y)
        simpa only [d, mul_assoc] using mul_le_mul_of_nonneg_left (hSum.trans hScale) hDret.le
    · let a : P := ⟨x, hx⟩
      let c := extChartAt (𝓡 4) a
      let toAmbient := (Subtype.val : P → M) ∘ c.symm
      obtain ⟨L, R, Uhat, hUhat, _, hComp, hInside, _, _, hWeightChart, _,
        _, gram, lower, zero, _, _, _, _, _, _, _, radius, hRadius, hClosedBall,
        hHigher⟩ := hRegWindows a
      let rOut := radius / 2
      let rSmall := rOut / 2
      have hRout : 0 < rOut := half_pos hRadius
      have hSmall : 0 < rSmall := half_pos hRout
      have hrLess : rOut < radius := half_lt_self hRadius
      have hBall : Metric.closedBall (0 : V) rSmall ⊆ Uhat :=
        (Metric.closedBall_subset_closedBall (le_trans (half_le_self hRout.le) hrLess.le)).trans hClosedBall
      let coord (z : V) := c a + L z
      let σ : V ≃ₜ V := L.toHomeomorph.trans (Homeomorph.addLeft (c a))
      have hσ (z : V) : σ z = coord z := rfl
      let W := Metric.ball (0 : V) rSmall
      let coordWindow := σ '' W
      have hCoordWindow : IsOpen coordWindow := σ.isOpenMap _ Metric.isOpen_ball
      have haCoord : c a ∈ coordWindow := by
        refine ⟨0, Metric.mem_ball_self hSmall, ?_⟩
        simp only [hσ, coord, map_zero, add_zero]
      obtain ⟨Q, seed, η, Φ, Ψ, plate, hQ, hQV, _, hSeed, _, _, _, _, hSeedIn,
        hWideCompact, _, hSmoothAmbient, _, hRange, hAmbientSupport, _,
        _, hPlate, haPlate, _, hPlateOne, hLift⟩ :=
        OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads.same_regular_chart_yields_nested_physical_bumps_with_every_actual_native_lift
          S a Set.univ coordWindow isOpen_univ (mem_univ _) hCoordWindow haCoord
      let wide := toAmbient '' tsupport seed
      have hOffΦ (x : M) (hx : x ∉ wide) : Φ x = 0 := by
        by_contra hne
        exact hx (hAmbientSupport (subset_closure hne))
      have hLiftΦ (s : Completion.Surface disk) :
          ∃ f : V → ℝ, Lift (fun p : P => Φ p.val) s f ∧ Set.EqOn f (Φ ∘ cover s) (U s) := by
        obtain ⟨hDiff, _, hDeck, hRead⟩ := hLift s
        refine ⟨Φ ∘ cover s, ⟨hDiff, ?_, fun z => (hRead z).1⟩, ?_⟩
        · exact fun j z hz => (hDeck j).1 hz
        · exact fun _ _ => rfl
      refine ⟨none, Q, seed, plate, wide, Φ, hPlate, haPlate, hPlateOne,
        hSmoothAmbient.continuous, (fun x => (hRange x).1.1),
        hSmoothAmbient.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)),
        hWideCompact, hOffΦ, hLiftΦ, (by simp), ?_⟩
      intro χ hχ hχRange hχOff _
      have hQTarget : Q ⊆ c.target := hQV.trans inter_subset_left
      have hQWindow : Q ⊆ coordWindow := hQV.trans inter_subset_right
      have hSeedQ : tsupport seed ⊆ Q := hSeedIn.trans interior_subset
      have hχOffCoord : ∀ q : P, c q ∉ Q → χ q = 0 := by
        intro p hp
        apply hχOff p
        rintro ⟨z, hz, hz'⟩
        have hq : c.symm z = p := Subtype.ext hz'
        apply hp
        rw [← hq, c.right_inv (hQTarget (hSeedQ hz))]
        exact hSeedQ hz
      let f : V → ℝ := c.target.indicator (χ ∘ c.symm)
      have hLocalF : Set.EqOn f (χ ∘ c.symm) c.target :=
        fun z hz => Set.indicator_of_mem hz _
      have hFoff (z : V) (hz : z ∉ Q) : f z = 0 := by
        by_cases ht : z ∈ c.target
        · rw [hLocalF ht]
          apply hχOffCoord
          rwa [c.right_inv ht]
        · exact Set.indicator_of_notMem ht _
      have hFTsupport : tsupport f ⊆ Q :=
        closure_minimal (fun z hz => by by_contra hq; exact hz (hFoff z hq)) hQ.isClosed
      have hf : ContDiff ℝ ∞ f := by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases ht : z ∈ c.target
        · have hc : ContDiffOn ℝ ∞ (χ ∘ c.symm) c.target :=
            (hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
          exact (hc.contDiffAt ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds ht)).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds ht) hLocalF)
        · have hz : z ∉ Q := fun hq => ht (hQTarget hq)
          exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hQ.isClosed.isOpen_compl.mem_nhds hz) (fun x hx => hFoff x hx))
      have hWTarget : coord '' W ⊆ c.target := by
        rintro _ ⟨z, hz, rfl⟩
        exact (hInside (subset_closure (hBall (Metric.ball_subset_closedBall hz)))).1.1
      obtain ⟨Qhat, hQhatEq, hQhat, hQhatW, hSuppHat, hHatEq⟩ :=
        compact_affine_cutoff σ c.symm W Q f χ hQ hQWindow
          (fun _ hz => hLocalF (hWTarget hz)) hFTsupport
      have hχOut (q : P) (hq : q ∉ c.symm '' (coord '' Qhat)) : χ q = 0 := by
        apply hχOff q
        rintro ⟨z, hz, hval⟩
        have hzQ := hSeedQ hz
        exact hq ⟨z, ⟨σ.symm z, by rw [hQhatEq]; exact ⟨z, hzQ, rfl⟩, σ.apply_symm_apply z⟩, Subtype.ext hval⟩
      let cut := f ∘ σ
      have hσSmooth : ContDiff ℝ ∞ (σ : V → V) := contDiff_const.add L.contDiff
      have hCutSqSupp : tsupport (fun z => (cut z)^2) ⊆ Qhat := by
        simp only [pow_two]
        exact (tsupport_mul_subset_left (f := cut) (g := cut)).trans hSuppHat
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
      have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
      have hHaar : Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume := by
        have hmap : Measure.map (L : V → V) (volume : Measure V) =
            ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| • volume :=
          Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
        have ht : Measurable (c a + ·) := measurable_const.add measurable_id
        change Measure.map ((c a + ·) ∘ L) _ = ENNReal.ofReal jac⁻¹ • volume
        rw [← Measure.map_map ht L.continuous.measurable, hmap, Measure.map_smul _ ht.aemeasurable,
          (measurePreserving_add_left (volume : Measure V) (c a)).map_eq, abs_inv]
      obtain ⟨Qout, _, _, _, Dret, hDret, hRet⟩ :=
        OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff.the_actual_regular_high_native_return_has_the_same_normalized_zeroth_value
          S hGeom (fun p => (hFrames p).1) (fun p => (hFrames p).2.2.2)
          a L R rSmall hSmall (abs_pos.mpr hdet) hHaar
          (fun _ hz => (hInside (subset_closure (hBall hz))).2)
          (by rintro _ ⟨z,hz,rfl⟩; exact (hInside (subset_closure (hBall hz))).1)
          (hWeightChart.mono (Metric.ball_subset_closedBall.trans hBall))
          hWeightSmooth.continuous.measurable hPos Qhat hQhat hQhatW
          (fun q => (χ q)^2) (fun z => (cut z)^2)
          ((hχ.continuous.pow 2).measurable)
          (fun q hq => by rw [hχOut q hq]; simp)
          ((hf.comp hσSmooth).pow 2) hCutSqSupp
          (fun z hz => congrArg (fun t : ℝ => t^2) (hHatEq z hz))
          k Xhigh hXhigh
      obtain ⟨Dwin, hDwin, hWin⟩ := hHigher rOut hRout hrLess Yhigh hYhigh loY hLoY
      let d := Dret * (wordCount * Dwin + 1)
      have hd : 0 < d :=
        mul_pos hDret (add_pos_of_nonneg_of_pos (mul_nonneg hWordCount hDwin.le) zero_lt_one)
      refine ⟨d, hd, ?_⟩
      intro y
      obtain ⟨_, _, jets, hZero, hWeak, hEst⟩ := hWin y
      rw [hEqReg] at hZero
      obtain ⟨out, _, _, hBound, _, hOut0⟩ :=
        hRet (T y) (hT y).1 jets hZero (fun w i hw v hv hvc hvs => hWeak w i hw v ⟨hv,hvc,hvs⟩)
      refine ⟨out, hBound.trans ?_, hNativeRead χ y out hOut0⟩
      have hSum := ordered_word_sum_bound jets Dwin ‖y‖ hEst
      have hScale := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (a := wordCount * Dwin) zero_le_one) (norm_nonneg y)
      simpa only [d, mul_assoc] using mul_le_mul_of_nonneg_left (hSum.trans hScale) hDret.le
  run_tac liftM (recordBodyReturnBoundary "SAME_ANALYTIC_WINDOWS_WITH_COMPATIBLE_ATOMS")
  choose site Q seed plate wide Φ hPlate hCenter hPlateOne hContinuous hNonneg hSmooth hCompact hOff
    hLift hSeed hReturn using hAtlasAtoms
  have hCover : supportBody ⊆ ⋃ i : ULift.{u} M, plate i.down :=
    fun x _ => Set.mem_iUnion_of_mem (ULift.up x) (hCenter x)
  obtain ⟨n, idx, _, hχSmooth, hχOff, hχPartition, _, hχLift⟩ :=
    OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition.the_actual_compact_body_has_a_finite_native_square_partition_from_its_same_open_plateaus
      S supportBody hNativeBodyCompact β (fun e q => endWeight e q.val) hβSmooth
      (fun q => (hNativeBodyNonneg q.val).1) hβOff (fun q => hNativePartition q.val) hβLift
      (ULift.{u} M) (fun i => plate i.down) (fun i => Φ i.down) (fun i => wide i.down)
      (fun i => ⟨hPlate i.down, hPlateOne i.down⟩) hCover
      (fun i => ⟨hContinuous i.down, hNonneg i.down, hSmooth i.down⟩)
      (fun i => ⟨hCompact i.down, hOff i.down⟩) (fun i => hLift i.down)
      (fun i => site i.down) (fun i => Q i.down) (fun i => seed i.down)
      (fun i => hSeed i.down)
  let ψ (i : Fin n) (q : P) := Φ (idx i).down q.val
  let χ (i : Fin n) (q : P) := β q * ψ i q / Real.sqrt (∑ j, (ψ j q)^2)
  have hSquare (q : P) : (∑ i, (χ i q)^2) = (bodyWeight q.val)^2 := by
    have hp := hNativePartition q.val
    rw [hSameBody] at hp
    have hq := hχPartition q
    change (∑ i, (χ i q)^2) + (endWeight false q.val)^2 + (endWeight true q.val)^2 = 1 at hq
    linarith only [hp, hq]
  have hFinite (i : Fin n) :
      ∃ D > (0 : ℝ), ∀ y : Yhigh, ∃ out : Xhigh, ‖out‖ ≤ D * ‖y‖ ∧
        (fun q : P => out.val.ofLp 0 q) =ᵐ[μ] fun q => (χ i q)^2 • (input y).val.ofLp 0 q :=
    hReturn (idx i).down (χ i) (hχSmooth i).1 (hχSmooth i).2
      (fun q hq => hχOff i q (fun h => hq h.2)) (hχLift i)
  choose Dpiece hDpiece hPiece using hFinite
  let Dbody := 1 + ∑ i, Dpiece i
  have hDbody : 0 < Dbody :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hDpiece i).le)
  refine ⟨Dbody, hDbody, ?_⟩
  intro y x
  choose piece hBound hRead using (fun i => hPiece i y)
  obtain ⟨body, hNorm, hReadBody⟩ :=
    supported_finite_native_sum Xhigh 0 χ (fun q => (bodyWeight q.val)^2)
      (fun q => (input y).val.ofLp 0 q) piece (fun i => Dpiece i * ‖y‖)
      hBound hRead hSquare
  have hTotal : (∑ i, Dpiece i * ‖y‖) ≤ Dbody * ‖y‖ := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [Dbody]; linarith) (norm_nonneg y)
  exact ⟨body, hNorm.trans hTotal, hReadBody⟩

run_cmd recordBodyReturnBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyHighNativeReturn
