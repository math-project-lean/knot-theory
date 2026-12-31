import KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryL1SeriesHasItsActualUniformSecondVariation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open scoped Matrix Matrix.Norms.Elementwise Classical
attribute [local instance] LieRing.ofAssociativeRing
open KnotHolonomy.Family.KnotComplement
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalPerturbationUncutGradientMeasure
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 64000
set_option maxHeartbeats 240000000
set_option synthInstance.maxSize 5600
set_option synthInstance.maxHeartbeats 4500000

open OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity
open OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
open OriginalBoundaryL1SeriesHasItsActualUniformSecondVariation
open OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap
open OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices

private theorem one_zero_boundary_generator (K : Representative) :
    ∃ G : IntrinsicGenerator K, (∀ x, G.class_function.scalar x = 0) ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → G.disk_density.density z = 0 := by
  obtain ⟨Gs, hGs, _⟩ := the_original_interior_disk_catalogue_has_its_actual_full_density K
  obtain ⟨r, hr, hr₁, _, _, _, hrz, _⟩ := hGs 0
  let f : IntrinsicClassFunction (Gs 0).arity :=
    ⟨fun _ => 0, fun _ _ _ => contDiff_const, fun _ _ => rfl⟩
  exact ⟨{ Gs 0 with class_function := f }, fun _ => rfl, r, hr, hr₁, hrz⟩

private theorem zero_boundary_series {K : Representative} (P : WeightedFamily K)
    (hp : ∀ i x, (P.generator i).class_function.scalar x = 0) :
    SeriesAnalyticGoal P ∧ (∀ p A, seriesValue P p A = 0) := by
  have integrand (i : ℕ) (A : SmoothConnection K) : intrinsicIntegrand (P.generator i) A = 0 := by
    funext z
    by_cases hz : ‖z‖ ≤ 1 <;> simp [intrinsicIntegrand, hz, hp]
  have value (i : ℕ) (A : SmoothConnection K) : intrinsicValue (P.generator i) A = 0 := by
    unfold intrinsicValue
    rw [integrand]
    exact integral_zero _ _
  have term (p : Perturbation) (A : SmoothConnection K) : seriesTerm P p A = 0 := by
    funext i
    simp only [seriesTerm, value, mul_zero, Pi.zero_apply]
  have series (p : Perturbation) (A : SmoothConnection K) : seriesValue P p A = 0 := by
    simp [seriesValue, term]
  refine ⟨⟨?_, original_rescaled_l1_parameter_has_its_exact_weighted_norm P, ?_, ?_, ?_⟩, series⟩
  · intro i
    refine ⟨?_, fun _ A => (value i _).trans (value i A).symm, ?_⟩
    · intro A
      rw [integrand]
      exact integrable_zero _ _ _
    · intro m A W
      simp only [value]
      exact contDiff_const
  · intro p A
    rw [term]
    exact summable_zero
  · intro p g A
    exact (series p _).trans (series p A).symm
  · intro p m A W
    simp only [series]
    exact contDiff_const

private theorem zero_boundary_family (K : Representative) (ν : ℕ) :
    ∃ (P : WeightedFamily K) (_V : SmoothGradientOutput ν P),
      (∀ i, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ z : ℂ, r ≤ ‖z‖ → (P.generator i).disk_density.density z = 0) ∧
      (∀ Q : WeightedFamily K, Q.generator = P.generator → SeriesAnalyticGoal Q) := by
  obtain ⟨G, hG, hr⟩ := one_zero_boundary_generator K
  let P : WeightedFamily K := ⟨fun _ => G, fun _ => 1, fun _ => zero_lt_one⟩
  have hp (i : ℕ) : ∀ x, (P.generator i).class_function.scalar x = 0 := hG
  have hs := (zero_boundary_series P hp).2
  let Z := originalZeroConnection K
  have htrace (A : SmoothConnection K) : tracePairingDensity ν Z A = 0 := by
    funext y
    simp [tracePairingDensity, Z, originalZeroConnection]
  refine ⟨P, ⟨fun _ _ => Z, ?_, ?_⟩, fun _ => hr, ?_⟩
  · intro p A W _
    rw [htrace]
    exact integrable_zero _ _ _
  · intro p A W _
    simp only [hs, htrace, integral_zero, Pi.zero_apply]
    exact hasDerivAt_const _ _
  · intro Q hQ
    exact (zero_boundary_series Q (by rw [hQ]; exact hp)).1

/-- These are genuine original families and a nonzero compactly supported time bump.
Only the parameter and the scalar test are zero. -/
private theorem the_two_actual_zero_families_keep_their_series_after_every_reweighting
    (K : Representative) (ν : ℕ) :
    ∃ (P₀ : CobordismPerturbations.Data K)
      (_V : ∀ e, SmoothGradientOutput ν (P₀.family e)),
      P₀.CutoffConditions ∧
      (∀ e i, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) ∧
      ∀ e (Q : WeightedFamily (ASDGeometry.endKnot (K := K) e)),
        Q.generator = (P₀.family e).generator → SeriesAnalyticGoal Q := by
  choose P V h using fun e : Bool =>
    zero_boundary_family (ASDGeometry.endKnot (K := K) e) ν
  let cut := fun t : ℝ => Real.smoothTransition (t - 1)
  let bump : ContDiffBump (2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let P₀ : CobordismPerturbations.Data K :=
    ⟨P, fun _ => 0, fun _ => 0, fun _ => cut, fun _ => bump⟩
  refine ⟨P₀, V, ?_, fun e => (h e).1, fun e => (h e).2⟩
  refine ⟨fun _ => Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const),
    fun _ => bump.contDiff, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ ht => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
  · intro e t ht
    exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1)
  · exact fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro e
    change tsupport bump ⊆ Set.Ioo (1 : ℝ) 3
    rw [bump.tsupport_eq]
    intro t ht
    have hb : dist t (2 : ℝ) ≤ 1 / 2 := Metric.mem_closedBall.mp ht
    rw [Real.dist_eq, abs_le] at hb
    exact ⟨by linarith, by linarith⟩
  · intro e
    refine ⟨2, ?_⟩
    change bump 2 ≠ 0
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
    exact one_ne_zero

/-- There is an actual body table with empty support. Neither compactness nor
the kappa identity requires any nonempty body support. The intrinsic boundary
generators above retain their positive arity, independently of this body atom. -/
private theorem an_actual_empty_loop_atom_is_available_before_the_configuration_is_chosen.{u}
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
    ∃ Z : ℕ → Atom S,
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ (∅ : Set (Completion.Ambient disk))) ∧
      ∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  obtain ⟨c, _, _, _⟩ := actual_uncut_gradient_coordinates_preserve_the_same_native_measure S hG
  let y : EndBase K true := Classical.choice (complement_nonempty K)
  let a : NativeP S := (c true (endTimeCylinder K true (2, y))).val
  have hzero : ASDAdjoint.modelMatrix (0 : ASDAdjoint.AdjointModel) = (0 : Matrix2) := by
    funext i j
    rfl
  let ζ : NativeP S → ℝ := fun _ => 0
  have hs : tsupport ζ = ∅ := by
    unfold tsupport
    have he : Function.support ζ = ∅ := by
      ext x
      simp [Function.support, ζ]
    rw [he, closure_empty]
  have hread : ∀ q ∈ tsupport ζ,
      q ∈ (extChartAt (𝓡 4) a).source ∧ (extChartAt (𝓡 4) a) q ∈ (∅ : Set (Model 4)) := by
    rw [hs]
    exact fun _ h => False.elim h
  have hdual : ∀ q : NativeP S,
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        ((0 : ASDGeometry.TwoForm S.completion) q) =
        (0 : ASDGeometry.TwoForm S.completion) q := by
    intro q
    apply ContinuousAlternatingMap.ext
    intro v
    simp [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply]
  let X : Atom S := {
    arity := 0
    baseChart := a
    frameChart := a
    ζ := ζ
    η := 0
    Φ := fun _ => 0
    Φambient := fun _ => 0
    parameterOpen := ∅
    parameterTimeOpen := ∅
    Q := fun i => Fin.elim0 i
    parameter_isOpen := isOpen_empty
    time_isOpen := isOpen_empty
    time_covers_core := fun _ h => False.elim h.1
    stableΦ := fun _ => rfl
    smoothΦ := contDiff_const
    equivariantΦ := by
      intro g z
      change ASDAdjoint.modelMatrix 0 =
        (g : Matrix2) * ASDAdjoint.modelMatrix 0 * (g⁻¹ : SU2)
      rw [hzero, mul_zero, zero_mul]
    compactζ := by
      change IsCompact (tsupport ζ)
      rw [hs]
      exact isCompact_empty
    smoothζ := contMDiff_const
    selfDualη := hdual
    smoothη := by intro d index; exact contDiffOn_const
    support_reads := hread
    smoothQ := by intro i; exact Fin.elim0 i
    smoothSlices := by intro i; exact Fin.elim0 i
    commonBase := by intro _chart q hq i; exact Fin.elim0 i
    actualLoopImage_in_normalizing_chart := by intro _chart q hq i; exact Fin.elim0 i
    actualOutput_in_normalizing_chart := by rw [hs]; exact empty_subset _
  }
  refine ⟨fun _ => X, ?_, ?_⟩
  · intro i q hq
    obtain ⟨j, _⟩ := mem_iUnion.mp hq
    exact Fin.elim0 j
  · intro _ q hq
    change q ∈ tsupport ζ at hq
    rw [hs] at hq
    exact False.elim hq

/-- The remaining spatial estimate. The pointwise bound on the displacement
may depend on A. The threshold and D do not depend on that bound or A. -/
private def OriginalFlatSliceEstimate (K : Representative) (ν : ℕ) (b : SmoothConnection K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  let μ := patchedConeMeasure K (ν : ℝ)
  ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
    ∀ A : SmoothConnection K,
      (∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖formRows ν A y - formRows ν b y‖ ≤ M) →
    ∀ U : Lp Triples 2 μ, ((fun y => U y) =ᵐ[μ] spatialRows ν A) → ‖U‖ < ε →
    ∃ (A₀ : SmoothConnection K) (v : Lp Triples p μ),
      (∀ y, spatialRows ν A₀ y = 0) ∧
      ((fun y => v y) =ᵐ[μ] fun y => formRows ν A y - formRows ν A₀ y) ∧
      ‖v‖ ≤ D * ‖U‖

private theorem multiply_by_actual_one.{u} {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] :
    ∃ K : ℝ, 0 < K ∧ ∀ v : Lp Triples q μ,
      ∃ a : Lp Triples r μ, ((fun y => a y) =ᵐ[μ] v) ∧ ‖a‖ ≤ K * ‖v‖ := by
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := Triples)
  let g := fun _ : X => (1 : ℝ)
  have hg : MemLp g p μ := memLp_const 1
  let e := hg.toLp g
  refine ⟨1 + ‖B‖ * ‖e‖, by positivity, fun v => ⟨B.holder r e v, ?_, ?_⟩⟩
  · filter_upwards [B.coeFn_holder (r := r) e v, hg.coeFn_toLp] with y hy he
    rw [hy]
    change e y • v y = v y
    have h : e y = 1 := he
    rw [h, one_smul]
  · exact (B.norm_holder_apply_apply_le (r := r) e v).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg v))

/-- The existing spatial L⁶ target is sufficient. The direct consumer only needs L⁴. -/
private theorem the_same_sixth_power_estimate_gives_the_fourth_power_estimate
    (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)) (b : SmoothConnection K)
    (h : @OriginalFlatSliceEstimate K ν b 6 ⟨by norm_num⟩) :
    OriginalFlatSliceEstimate K ν b 4 := by
  let μ := patchedConeMeasure K (ν : ℝ)
  let _ : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  let _ : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : ENNReal.HolderTriple (12 : ℝ≥0∞) 6 4 := ⟨by
    change ((12 : NNReal) : ℝ≥0∞)⁻¹ + ((6 : NNReal) : ℝ≥0∞)⁻¹ = ((4 : NNReal) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    norm_num⟩
  obtain ⟨C, hC, toLower⟩ := multiply_by_actual_one μ 12 6 4
  obtain ⟨ε, D, hε, hD, near⟩ := h
  refine ⟨ε, C * D, hε, mul_pos hC hD, ?_⟩
  intro A hA U hU hsmall
  obtain ⟨A₀, v, hcurv, hv, hbound⟩ := near A hA U hU hsmall
  obtain ⟨a, ha, ha'⟩ := toLower v
  exact ⟨A₀, a, hcurv, ha.trans hv,
    ha'.trans ((mul_le_mul_of_nonneg_left hbound hC.le).trans_eq (mul_assoc _ _ _).symm)⟩

private theorem absorb_square (P M f a q g : ℝ) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (hf : 0 ≤ f) (hsmall : f < 1 / (4 * (M * P^2)))
    (ha : a ≤ P * f) (hq : q ≤ M * f^2) (htri : f ≤ g + q) :
    a ≤ P * f ∧ P * f ≤ 2 * P * g ∧ q ≤ M * (P * f)^2 ∧ 2 * P * M * (P * f) ≤ 1/2 := by
  have hP₀ := zero_lt_one.trans_le hP
  have hM₀ := zero_lt_one.trans_le hM
  have hbudget : f * (4 * (M * P^2)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hsmall.le
  have hq' : q ≤ M * (P * f)^2 := by
    rw [mul_pow]
    exact hq.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hP)) hM₀.le)
  have hq'' : q ≤ f / 4 := by
    linarith only [hq', mul_le_mul_of_nonneg_right hbudget hf]
  refine ⟨ha, ?_, hq', by linarith only [hbudget]⟩
  calc P * f ≤ P * (2 * g) :=
         mul_le_mul_of_nonneg_left (by linarith only [hq'', htri, hf]) hP₀.le
       _ = 2 * P * g := by ring

private theorem the_same_zero_parameter_has_zero_matrix_and_zero_physical_gradient
    {K : Representative} {ν : ℕ} (hν : 0 < (ν : ℝ))
    (P : WeightedFamily K) (V : SmoothGradientOutput ν P) (hP : SeriesAnalyticGoal P)
    (A : SmoothConnection K) :
    (V.gradient 0 A).val = 0 ∧ ∀ y, formRows ν (V.gradient 0 A) y = 0 := by
  have h := (actualGradientKeepsItsActualFiniteLinearity.{0} P hP hν.ne' V A).1
  refine ⟨h, fun y => ?_⟩
  apply WithLp.ofLp_injective 2
  funext i
  simp [formRows, traceRows, h]

/-- Scales are fixed once per end. Both L² readings are taken from the very same flat A₀. -/
theorem a_fourth_power_flat_comparison_supplies_every_actual_unforced_slice_input :
    ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) → ∀ (b : SmoothConnection K),
    (let μ := patchedConeMeasure K (ν : ℝ)
      ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
        ∀ A : SmoothConnection K,
          (∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖formRows ν A y - formRows ν b y‖ ≤ M) →
        ∀ U : Lp Triples 2 μ, ((fun y => U y) =ᵐ[μ] spatialRows ν A) → ‖U‖ < ε →
        ∃ (A₀ : SmoothConnection K) (v : Lp Triples 4 μ),
          (∀ y, spatialRows ν A₀ y = 0) ∧
          ((fun y => v y) =ᵐ[μ] fun y => formRows ν A y - formRows ν A₀ y) ∧
          ‖v‖ ≤ D * ‖U‖) →
    let μ := patchedConeMeasure K (ν : ℝ)
    ∃ ε C M : ℝ, 0 < ε ∧ 0 ≤ C ∧ 0 ≤ M ∧
    ∀ (P₀ : WeightedFamily K) (V : SmoothGradientOutput ν P₀), SeriesAnalyticGoal P₀ →
    ∀ A : SmoothConnection K,
      (∃ N : ℝ, 0 ≤ N ∧ ∀ y, ‖formRows ν A y - formRows ν b y‖ ≤ N) →
    ∀ U : Lp Triples 2 μ, ((fun y => U y) =ᵐ[μ] spatialRows ν A) →
      sliceAnalyticInputs V 0 A ε C M 0 0 U 0 := by
  intro K ν hν b h μ
  let _ : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  let _ : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    change ((4 : NNReal) : ℝ≥0∞)⁻¹ + ((4 : NNReal) : ℝ≥0∞)⁻¹ = ((2 : NNReal) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    norm_num⟩
  obtain ⟨Q, _, hQ⟩ :=
    one_fixed_continuous_bilinear_map_on_physical_rows_reads_the_actual_commutator
  obtain ⟨C, hC, toLower⟩ := multiply_by_actual_one μ 4 4 2
  obtain ⟨ε₀, D, hε₀, hD, near⟩ := h
  let P := 1 + C * D
  let M := 1 + ‖Q‖ * D^2
  have hP : 1 ≤ P := le_add_of_nonneg_right (by positivity)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hP₀ := zero_lt_one.trans_le hP
  have hM₀ := zero_lt_one.trans_le hM
  let ε := min ε₀ (1 / (4 * (M * P^2)))
  refine ⟨ε, 2 * P, M, lt_min hε₀ (by positivity), by positivity, hM₀.le, ?_⟩
  intro P₀ V hP₀' A hA U hU
  have hz := the_same_zero_parameter_has_zero_matrix_and_zero_physical_gradient hν P₀ V hP₀'
  refine ⟨hU, ?_, by simp, ?_⟩
  · filter_upwards [Lp.coeFn_zero (E := Triples) (p := 2) (μ := μ)] with y hy
    exact hy.trans ((hz A).2 y).symm
  intro hsmall
  obtain ⟨A₀, v, hcurv, hv, hbound⟩ :=
    near A hA U hU (hsmall.trans_le (min_le_left _ _))
  obtain ⟨a, ha, ha'⟩ := toLower v
  let q : Lp Triples 2 μ := Q.holder 2 v v
  have hq : (fun y => q y) =ᵐ[μ] quadraticRows ν A A₀ := by
    filter_upwards [Q.coeFn_holder (r := 2) v v, hv] with y hy hvy
    exact hy.trans (by rw [hvy]; exact hQ K ν A A₀ y)
  have hcost : ‖q‖ ≤ M * ‖U‖^2 := by
    calc ‖q‖ ≤ ‖Q‖ * ‖v‖ * ‖v‖ := Q.norm_holder_apply_apply_le (r := 2) v v
         _ ≤ ‖Q‖ * (D * ‖U‖) * (D * ‖U‖) :=
           mul_le_mul (mul_le_mul_of_nonneg_left hbound (norm_nonneg Q)) hbound
             (norm_nonneg _) (by positivity)
         _ = (‖Q‖ * D^2) * ‖U‖^2 := by ring
         _ ≤ M * ‖U‖^2 := mul_le_mul_of_nonneg_right
           (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  have haU : ‖a‖ ≤ P * ‖U‖ := by
    calc ‖a‖ ≤ C * ‖v‖ := ha'
         _ ≤ C * (D * ‖U‖) := mul_le_mul_of_nonneg_left hbound hC.le
         _ = C * D * ‖U‖ := (mul_assoc _ _ _).symm
         _ ≤ P * ‖U‖ := mul_le_mul_of_nonneg_right
           (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  obtain ⟨ha₁, hsub, hsq, hhalf⟩ :=
    absorb_square P M ‖U‖ ‖a‖ ‖q‖ ‖U - q‖ hP hM (norm_nonneg _)
      (hsmall.trans_le (min_le_right _ _)) haU hcost (norm_le_norm_sub_add U q)
  exact ⟨A₀, P * ‖U‖, a, q, hcurv, (hz A₀).2, ha.trans hv, hq,
    ha₁, hsub, hsq, hhalf, by simp⟩

private theorem checkedExpected :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) → ∀ (b : SmoothConnection K),
    (let μ := patchedConeMeasure K (ν : ℝ)
      ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
        ∀ A : SmoothConnection K,
          (∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖formRows ν A y - formRows ν b y‖ ≤ M) →
        ∀ U : Lp Triples 2 μ, ((fun y => U y) =ᵐ[μ] spatialRows ν A) → ‖U‖ < ε →
        ∃ (A₀ : SmoothConnection K) (v : Lp Triples 4 μ),
          (∀ y, spatialRows ν A₀ y = 0) ∧
          ((fun y => v y) =ᵐ[μ] fun y => formRows ν A y - formRows ν A₀ y) ∧
          ‖v‖ ≤ D * ‖U‖) →
    let μ := patchedConeMeasure K (ν : ℝ)
    ∃ ε C M : ℝ, 0 < ε ∧ 0 ≤ C ∧ 0 ≤ M ∧
    ∀ (P₀ : WeightedFamily K) (V : SmoothGradientOutput ν P₀), SeriesAnalyticGoal P₀ →
    ∀ A : SmoothConnection K,
      (∃ N : ℝ, 0 ≤ N ∧ ∀ y, ‖formRows ν A y - formRows ν b y‖ ≤ N) →
    ∀ U : Lp Triples 2 μ, ((fun y => U y) =ᵐ[μ] spatialRows ν A) →
      sliceAnalyticInputs V 0 A ε C M 0 0 U 0 := a_fourth_power_flat_comparison_supplies_every_actual_unforced_slice_input

end KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices
