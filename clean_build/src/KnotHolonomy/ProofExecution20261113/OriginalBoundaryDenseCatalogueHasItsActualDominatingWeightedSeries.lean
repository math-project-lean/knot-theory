import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
import KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries

open private diskSet zeroOutsideActualDisk actual_disk_zero_extended_integrable_restrict actual_disk_set_compact from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets

private theorem b2892_continuous_eval_zero_jet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Fin 0 → E) :
    Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ => L u) := by
  let L₀ : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun L => L u
      map_add' := by intro L₁ L₂; rfl
      map_smul' := by intro a L; rfl }
  have hB (L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ) : ‖L₀ L‖ ≤ (1 : ℝ) * ‖L‖ := by
    change ‖L u‖ ≤ (1 : ℝ) * ‖L‖
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul]
      using L.le_opNorm u
  exact (L₀.mkContinuous 1 hB).continuous

private theorem b2892_exact_same_native_disk_integrand
    {K : Representative} {r m : ℕ} (G : ActualFixedArityCylinder K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (c : NativeParameters m) :
    intrinsicIntegrand G.toOriginal (affineConnection A V c) =
      zeroOutsideActualDisk (fun z => actualNativeSignedClassRow G A V z c) := by
  change actualSignedOriginalRow G A V c = _
  funext z
  by_cases hz : ‖z‖ ≤ 1
  · simp only [actualSignedOriginalRow,intrinsicIntegrand,dite_eq_left hz,zeroOutsideActualDisk,
      actualNativeSignedClassRow,actualSignedDiskObservation,ContinuousMap.coe_mk,actualNativeClassRow]
    let U := intrinsicHolonomyTuple G.toOriginal (affineConnection A V c) z hz
    change G.signedDisk.density z * G.profile.scalar U =
      G.signedDisk.density z * G.profileRealization.scalar (fun i => (U i : Matrix2))
    rw [actual_captured_profile_realizes_the_native_class K r G U]
  · simp [actualSignedOriginalRow,intrinsicIntegrand,zeroOutsideActualDisk,hz]

private theorem b2892_actual_signed_disk_integrable_on_full_measure
    {K : Representative} (P : IntrinsicGenerator K) (A : SmoothConnection K) :
    Integrable (intrinsicIntegrand P A) (volume : Measure ℂ) := by
  let G := captureActualFixedArityCylinder P
  have hG : G.toOriginal = P := capture_fixed_arity_has_the_same_original_cylinder K P
  let V : Fin 1 → SmoothConnection K := fun _ => A
  let c : NativeParameters 1 := 0
  have hc : affineConnection A V c = A := by
    apply Subtype.ext
    change A.val + (∑ i : Fin 1, c i • (V i).val) = A.val
    simp [c]
    all_goals
      funext x
      apply ContinuousLinearMap.ext
      intro u
      change (0 : ℝ) • ((V 0).val x u) = (0 : Matrix2)
      exact zero_smul ℝ _
  let f : ActualDisk → ℝ := fun z => actualNativeSignedClassRow G A V z c
  have hLat : Continuous (fun z : ActualDisk =>
      iteratedFDeriv ℝ 0 (actualNativeSignedClassRow G A V z) c) :=
    (the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous K P.arity 1 G A V 0).comp
      (continuous_const.prodMk continuous_id)
  let u₀ : Fin 0 → NativeParameters 1 := fun _ => 0
  let evaluate : (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => NativeParameters 1) ℝ) → ℝ :=
    fun F => F u₀
  have hEval : Continuous evaluate := b2892_continuous_eval_zero_jet u₀
  have hf : Continuous f := by
    have he : evaluate ∘ (fun z : ActualDisk =>
        iteratedFDeriv ℝ 0 (actualNativeSignedClassRow G A V z) c) = f := by
      funext z
      change iteratedFDeriv ℝ 0 (actualNativeSignedClassRow G A V z) c u₀ =
        actualNativeSignedClassRow G A V z c
      rfl
    rw [← he]
    exact hEval.comp hLat
  have hI : IntegrableOn (zeroOutsideActualDisk f) diskSet :=
    actual_disk_zero_extended_integrable_restrict hf
  have hMeas : MeasurableSet diskSet := actual_disk_set_compact.measurableSet
  have hs : diskSet.indicator (zeroOutsideActualDisk f) = zeroOutsideActualDisk f := by
    funext z
    by_cases hz : ‖z‖ ≤ 1
    · exact Set.indicator_of_mem (show z ∈ diskSet from hz) _
    · rw [Set.indicator_of_notMem (show z ∉ diskSet from hz), zeroOutsideActualDisk, dif_neg hz]
  have hNative : Integrable (zeroOutsideActualDisk f) (volume : Measure ℂ) := by
    rw [← hs]
    exact (integrable_indicator_iff hMeas).2 hI
  have hExact : intrinsicIntegrand G.toOriginal (affineConnection A V c) = zeroOutsideActualDisk f :=
    b2892_exact_same_native_disk_integrand G A V c
  rw [hG,hc] at hExact
  rw [hExact]
  exact hNative

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue (the_actual_original_atom_affine_scalar_is_smooth the_original_cylinder_density_is_supplied_by_one_countable_catalogue)

private theorem original_native_actual_atom_basics
    (K : Representative) (P : IntrinsicGenerator K) :
    IntrinsicGeneratorBasicGoal P :=
  ⟨b2892_actual_signed_disk_integrable_on_full_measure P,
   fun g A => KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity.actual_intrinsic_value_is_invariant_under_the_native_gauge P g A,
   fun _ A V => the_actual_original_atom_affine_scalar_is_smooth P A V⟩

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian (actualPhysicalTestL2)
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (testNormSquare)

open private original_bounded_value_hasSum from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation

/-- Exactly the first four clauses of the original SeriesAnalyticGoal; its
unrestricted smoothness clause is not asserted here. -/
def ActualOriginalWeightedSeriesFirstFour {K : Representative} (Q : WeightedFamily K) : Prop :=
  (∀ i, IntrinsicGeneratorBasicGoal (Q.generator i)) ∧
  WeightedNormIdentityGoal Q ∧
  (∀ (p : Perturbation) (A : SmoothConnection K), Summable (seriesTerm Q p A)) ∧
  (∀ (p : Perturbation) (g : SmoothGauge K) (A : SmoothConnection K),
    seriesValue Q p (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g A) =
      seriesValue Q p A)

private theorem b2892_native_parameter_hasSum_abs (p : Perturbation) :
    HasSum (fun i : ℕ => |p i|) ‖p‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    lp.hasSum_norm (p := (1 : ENNReal)) (by simp) p

theorem original_rescaled_l1_parameter_has_its_exact_weighted_norm
    {K : Representative} (Q : WeightedFamily K) :
    WeightedNormIdentityGoal Q := by
  intro p
  calc
    ‖p‖ = ∑' i : ℕ, |p i| := (b2892_native_parameter_hasSum_abs p).tsum_eq.symm
    _ = ∑' i : ℕ, |coefficient Q p i| * Q.weight i := by
      apply tsum_congr
      intro i
      rw [coefficient, abs_div, abs_of_pos (Q.weight_pos i),
        div_mul_cancel₀ _ (Q.weight_pos i).ne']

theorem same_native_catalogue_compact_first_budget_survives_larger_weights
    {K : Representative} (ν : ℕ) (P₁ Q : WeightedFamily K)
    (hGen : Q.generator = P₁.generator) (hW : ∀ i, P₁.weight i ≤ Q.weight i)
    (hP₁ : ActualOriginalCompactFirstBudget ν P₁) :
    ActualOriginalCompactFirstBudget ν Q := by
  constructor
  · intro i A
    rw [congrFun hGen i]
    exact (hP₁.1 i A).trans (hW i)
  · intro i A H hH s t
    rw [congrFun hGen i]
    exact (hP₁.2 i A H hH s t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hW i) ENNReal.toReal_nonneg)
        (abs_nonneg _))

private theorem b2892_native_absolute_series_term_le_same_l1_coordinate
    {K : Representative} (ν : ℕ) (Q : WeightedFamily K) (hQ : ActualOriginalCompactFirstBudget ν Q)
    (p : Perturbation) (A : SmoothConnection K) (i : ℕ) :
    |seriesTerm Q p A i| ≤ |p i| := by
  rw [seriesTerm, abs_mul, coefficient, abs_div, abs_of_pos (Q.weight_pos i)]
  calc
    _ ≤ |p i| / Q.weight i * Q.weight i :=
      mul_le_mul_of_nonneg_left (hQ.1 i A) (div_nonneg (abs_nonneg _) (Q.weight_pos i).le)
    _ = _ := div_mul_cancel₀ _ (Q.weight_pos i).ne'

theorem same_native_dominating_weights_supply_all_four_series_clauses
    {K : Representative} (ν : ℕ) (Q : WeightedFamily K)
    (hQ : ActualOriginalCompactFirstBudget ν Q) :
    ActualOriginalWeightedSeriesFirstFour Q ∧
     (∀ (p : Perturbation) (A : SmoothConnection K), Summable (fun i => |seriesTerm Q p A i|)) := by
  have hGenerator (i : ℕ) : IntrinsicGeneratorBasicGoal (Q.generator i) :=
    original_native_actual_atom_basics K (Q.generator i)
  have hAbs (p : Perturbation) (A : SmoothConnection K) :
      Summable (fun i => |seriesTerm Q p A i|) :=
    Summable.of_nonneg_of_le (fun i => abs_nonneg _) (b2892_native_absolute_series_term_le_same_l1_coordinate ν Q hQ p A)
      (b2892_native_parameter_hasSum_abs p).summable
  refine ⟨⟨hGenerator,original_rescaled_l1_parameter_has_its_exact_weighted_norm Q,
    fun p A => (original_bounded_value_hasSum ν Q hQ p A).summable,?_⟩,hAbs⟩
  intro p g A
  unfold seriesValue
  apply tsum_congr
  intro i
  exact congrArg (fun x : ℝ => coefficient Q p i * x) ((hGenerator i).2.1 g A)

theorem actual_same_weighted_series_has_its_full_physical_compact_first_secant
    {K : Representative} (ν : ℕ) (Q : WeightedFamily K)
    (hQ : ActualOriginalCompactFirstBudget ν Q)
    (p : Perturbation) (A H : SmoothConnection K) (hH : HasCompactSupport (testNormSquare ν H))
    (s t : ℝ) :
    |seriesValue Q p (affineLine A H t) - seriesValue Q p (affineLine A H s)| ≤
      ‖p‖ * actualPhysicalTestL2 ν H * |t-s| := by
  let d := actualPhysicalTestL2 ν H
  let f := fun i => seriesTerm Q p (affineLine A H t) i - seriesTerm Q p (affineLine A H s) i
  have hL : HasSum (fun i => |p i| * d * |t-s|) (‖p‖ * d * |t-s|) :=
    ((b2892_native_parameter_hasSum_abs p).mul_right d).mul_right |t-s|
  have hD (i : ℕ) : ‖f i‖ ≤ |p i| * d * |t-s| := by
    dsimp only [f,seriesTerm]
    rw [← mul_sub, Real.norm_eq_abs,abs_mul,coefficient,abs_div,abs_of_pos (Q.weight_pos i)]
    calc
      _ ≤ |p i| / Q.weight i * (Q.weight i * d * |t-s|) :=
        mul_le_mul_of_nonneg_left (hQ.2 i A H hH s t)
          (div_nonneg (abs_nonneg _) (Q.weight_pos i).le)
      _ = _ := by rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (Q.weight_pos i).ne']
  have hSumN : Summable (fun i => ‖f i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hD hL.summable
  have ht := original_bounded_value_hasSum ν Q hQ p (affineLine A H t)
  have hs := original_bounded_value_hasSum ν Q hQ p (affineLine A H s)
  have hVal : seriesValue Q p (affineLine A H t) - seriesValue Q p (affineLine A H s) =
      ∑' i, f i :=
    (ht.sub hs).tsum_eq.symm
  rw [hVal, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hSumN).trans
    ((hSumN.tsum_le_tsum hD hL.summable).trans_eq hL.tsum_eq)

def ExpectedB2892OriginalDenseCatalogueAndDominatingPhysicalSeries : Prop :=
  ∀ K : Representative, ∃ Gs : ℕ → IntrinsicGenerator K,
    ∀ ν : ℕ, 0 < (ν : ℝ) → ∃ P₁ : WeightedFamily K,
    P₁.generator = Gs ∧ (∀ i, (1 : ℝ) ≤ P₁.weight i) ∧
    ∀ Q : WeightedFamily K, Q.generator = Gs → (∀ i, P₁.weight i ≤ Q.weight i) →
      CylinderDensityGoal Q ∧ ActualOriginalCompactFirstBudget ν Q ∧
      ActualOriginalWeightedSeriesFirstFour Q ∧
      (∀ (p : Perturbation) (A : SmoothConnection K), Summable (fun i => |seriesTerm Q p A i|)) ∧
      (∀ (p : Perturbation) (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
        ∀ s : ℝ, HasDerivAt (fun t : ℝ => seriesValue Q p (affineLine A H t))
             (originalSignedCompactFirstRate Q p A H s) s ∧
          Summable (fun i : ℕ => |coefficient Q p i *
             deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A H t)) s|) ∧
          (∑' i : ℕ, |coefficient Q p i *
             deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A H t)) s|) ≤
              actualPhysicalTestL2 ν H * ‖p‖) ∧
      ∀ (p : Perturbation) (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
        ∀ s t : ℝ, |seriesValue Q p (affineLine A H t) - seriesValue Q p (affineLine A H s)| ≤
          ‖p‖ * actualPhysicalTestL2 ν H * |t-s|

theorem the_original_dense_catalogue_has_its_actual_dominating_weighted_series_and_compact_variation :
    ExpectedB2892OriginalDenseCatalogueAndDominatingPhysicalSeries := by
  intro K
  obtain ⟨Gs,hDensity⟩ := the_original_cylinder_density_is_supplied_by_one_countable_catalogue K
  refine ⟨Gs,?_⟩
  intro ν hν
  let P₀ : WeightedFamily K := ⟨Gs,fun _ => 1,fun _ => zero_lt_one⟩
  obtain ⟨P₁,hP₁,hBase,hBudget⟩ := one_same_original_catalogue_has_its_absolute_compact_first_weights K ν hν P₀
  have hG₁ : P₁.generator = Gs := hP₁
  refine ⟨P₁,hG₁,hBase,?_⟩
  intro Q hQG hQW
  have hQ := same_native_catalogue_compact_first_budget_survives_larger_weights ν P₁ Q
    (hQG.trans hG₁.symm) hQW hBudget
  obtain ⟨hFour,hAbs⟩ := same_native_dominating_weights_supply_all_four_series_clauses ν Q hQ
  refine ⟨hDensity Q hQG,hQ,hFour,hAbs,?_,
    actual_same_weighted_series_has_its_full_physical_compact_first_secant ν Q hQ⟩
  intro p A H hH s
  obtain ⟨hd,hs,hn⟩ :=
    original_fixed_family_has_its_actual_compact_test_first_series_derivative ν Q hQ p A H hH s
  exact ⟨hd,hs,hn⟩

open Lean in
run_cmd do
  let home := `KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
  let root := `KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries.the_original_dense_catalogue_has_its_actual_dominating_weighted_series_and_compact_variation
  let expected : Array (Name × String × Nat) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue, "the_original_cylinder_density_is_supplied_by_one_countable_catalogue", 1),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation, "one_same_original_catalogue_has_its_absolute_compact_first_weights", 4),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation, "original_fixed_family_has_its_actual_compact_test_first_series_derivative", 9),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation, "original_bounded_value_hasSum", 6),
    (`KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity, "actual_intrinsic_value_is_invariant_under_the_native_gauge", 4),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue, "the_actual_original_atom_affine_scalar_is_smooth", 5),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets, "the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous", 7),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets, "actual_disk_zero_extended_integrable_restrict", 4),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability, "capture_fixed_arity_has_the_same_original_cylinder", 2),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability, "actual_captured_profile_realizes_the_native_class", 4)]
  let env ← getEnv
  let seen ← IO.mkRef (#[root] : Array Name)
  let work ← IO.mkRef (#[root] : Array Name)
  let hits ← IO.mkRef (#[] : Array (Name × Nat))
  for _ in List.range 400 do
    let entries ← work.get
    if entries.isEmpty then break
    let n := entries.back!
    work.set entries.pop
    let some item := env.find? n | throwError "B2892_WHOLE_ROOT_MISSING {n}"
    let some proof := item.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := proof.forEach fun t => do
      if let .const child _ := t then
        let s := child.toString
        if s.startsWith home.toString || s.startsWith ("_private." ++ home.toString ++ ".") then
          unless (← seen.get).contains child do
            seen.modify (·.push child)
            work.modify (·.push child)
      if t.isApp then
        if let .const head _ := t.getAppFn then
          if expected.any (fun z => head.toString.endsWith ("." ++ z.2.1)) then
            hits.modify (·.push (head,t.getAppNumArgs'))
    liftM walk
  unless (← work.get).isEmpty do throwError "B2892_WHOLE_PROOF_WALK_INCOMPLETE"
  let h ← hits.get
  let mut failed := false
  for (owner,leaf,exactArity) in expected do
    let hh := h.filter (fun t => t.1.toString.endsWith ("." ++ leaf))
    if hh.isEmpty then
      failed := true
      logInfo m!"B2892_WHOLE_MISSING_ACTUAL_HEAD {leaf} expected argv={exactArity}"
      continue
    let applied := hh.foldl (fun n row => max n row.2) 0
    let mut rowInvalid := false
    for (name,argc) in hh.filter (fun z => z.2 == applied) do
      let some v := env.find? name | throwError "B2892_WHOLE_ACTUAL_HEAD_MISSING {name}"
      let mut known := 0
      let mut cursor := v.type
      let mut stopped := false
      for _ in List.range 400 do
        match cursor with
        | .forallE _ _ b _ => known := known + 1; cursor := b
        | .letE _ _ v b _ => cursor := b.instantiate1 v
        | .mdata _ b => cursor := b
        | _ => stopped := true; break
      unless stopped do throwError "B2892_WHOLE_ACTUAL_TYPE_CENSUS_INCOMPLETE {name}"
      let origin := (env.getModuleIdxFor? name).map (fun i => env.header.moduleNames[i]!)
      unless origin == some owner && known == exactArity && argc == known do
        rowInvalid := true
        logInfo m!"B2892_WHOLE_ACTUAL_BAD_ROW {name} raw={known} fixed={exactArity} applied={argc} owner={origin}"
    if rowInvalid then
      failed := true
    else
      logInfo m!"B2892_WHOLE_ORIGINAL_ACTUAL {leaf} argv={applied} module={owner}"
  if failed then throwError "B2892_WHOLE_NATIVE_ACTUAL_FULL_APPLICATION_AUDIT_REJECTED"
  let aa ← Lean.collectAxioms root
  unless aa.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
    throwError "B2892_WHOLE_NONSTANDARD_AXIOMS {root} {aa}"
  logInfo m!"B2892_WHOLE_STD3 {root} {aa}"


end KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
