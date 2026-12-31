import KnotHolonomy.ProofExecution20261113.OriginalOneActualCoreSubsequencePreservesEveryMovingEnergyWindow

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
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxHeartbeats 5000000
open KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
open OriginalOneActualCoreSubsequencePreservesEveryMovingEnergyWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalOfActualCoresHasUniformlySmallFullCurvatureTails

universe u

/-- For each fixed row, height is real-valued everywhere. Thus the pointwise
indicator tends to zero without requiring a uniform bound on height or a
finite ambient measure. -/
private theorem one_integrable_height_tail {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {h : P → ℝ} (hm : ∀ t : ℝ, MeasurableSet {q | t ≤ h q})
    {f : P → ℝ} (hf : Integrable f μ) :
    Tendsto (fun t : ℝ => ∫ q in {q | t ≤ h q}, f q ∂μ) atTop (𝓝 0) := by
  classical
  let U := fun t : ℝ => {q | t ≤ h q}
  let G := fun t : ℝ => (U t).indicator f
  have hmeas : ∀ᶠ t in atTop, AEStronglyMeasurable (G t) μ :=
    Eventually.of_forall fun t => hf.aestronglyMeasurable.indicator (hm t)
  have hbound : ∀ᶠ t in atTop, ∀ᵐ q ∂μ, ‖G t q‖ ≤ ‖f q‖ := by
    refine Eventually.of_forall fun t => Eventually.of_forall fun q => ?_
    by_cases hq : q ∈ U t
    · simp [G, hq]
    · simp [G, hq]
  have hpoint : ∀ᵐ q ∂μ, Tendsto (fun t => G t q) atTop (𝓝 (0 : ℝ)) := by
    refine Eventually.of_forall fun q => ?_
    have hzero : (fun t => G t q) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (h q)] with t ht
      simp [G, U, not_le.mpr ht]
    exact tendsto_const_nhds.congr' hzero.symm
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := G) (f := fun _ => (0 : ℝ)) (fun q => ‖f q‖) hmeas hbound hf.norm hpoint
  rw [integral_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  exact integral_indicator (f := f) (μ := μ) (hm t)

/-- The index J is chosen independently of time. Only the first J density
functions require their own cutoff, and a single maximum handles those
cutoffs and the supplied one for the limiting densities. -/
private theorem transfer_uniform_height_tails {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {h : P → ℝ} (hm : ∀ t : ℝ, MeasurableSet {q | t ≤ h q})
    {f g : ℕ → P → ℝ} {δ : ℕ → ℝ}
    (hf : ∀ j, Integrable (f j) μ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ j, ∀ D : Set P,
      |(∫ q in D, f j q ∂μ) - (∫ q in D, g j q ∂μ)| < δ j)
    (ht : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
      (∫ q in {q | t ≤ h q}, g j q ∂μ) < η) :
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
      (∫ q in {q | t ≤ h q}, f j q ∂μ) < η := by
  intro η hη
  have hhalf : 0 < η / 2 := half_pos hη
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hhalf))
  obtain ⟨R, hR, hsmall⟩ := ht (η / 2) hhalf
  have hfront : ∀ᶠ t : ℝ in atTop, ∀ j ∈ Finset.range J,
      (∫ q in {q | t ≤ h q}, f j q ∂μ) < η := by
    apply (eventually_all_finset (Finset.range J)).2
    intro j _
    exact (one_integrable_height_tail hm (hf j)).eventually (gt_mem_nhds hη)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hfront
  refine ⟨max R R₀, hR.trans (le_max_left _ _), ?_⟩
  intro j t ht'
  obtain ⟨htR, htR₀⟩ := max_le_iff.mp ht'
  rcases lt_or_ge j J with hj | hj
  · exact hR₀ t htR₀ j (Finset.mem_range.mpr hj)
  · have hleft := (abs_lt.mp (hd j {q | t ≤ h q})).2
    have hright := hsmall j t htR
    have herr : δ j < η / 2 := hJ j hj
    exact (sub_lt_iff_lt_add.mp (hleft.trans herr)).trans_le
      ((add_le_add le_rfl hright.le).trans_eq (add_halves η))

/-- Compare on restricted measures first. This allows an arbitrary subset
of the tail, even when its indicator need not be measurable. -/
private theorem square_mass_of_arbitrary_subsets {P : Type*} [MeasurableSpace P]
    {μ : Measure P} (v : P → ℝ) (hv : ∀ q, 0 ≤ v q)
    (hi : Integrable (fun q => v q ^ 2 / (2 : ℝ)) μ)
    {D U : Set P} (hDU : D ⊆ U) {η : ℝ} (hη : 0 < η)
    (hsmall : (∫ q in U, v q ^ 2 / (2 : ℝ) ∂μ) < η / 2) :
    (∫⁻ q in D, (ENNReal.ofReal (v q))^2 ∂μ) < ENNReal.ofReal η := by
  have hle : (∫ q in D, v q ^ 2 / (2 : ℝ) ∂μ) ≤
      (∫ q in U, v q ^ 2 / (2 : ℝ) ∂μ) :=
    setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall fun q => div_nonneg (sq_nonneg _) (by norm_num))
      (Eventually.of_forall fun _ hq => hDU hq)
  have heq : (fun q => v q ^ 2) = (fun q => 2 * (v q ^ 2 / (2 : ℝ))) := by
    funext q
    ring
  have hsq : Integrable (fun q => v q ^ 2) μ := by
    rw [heq]
    exact hi.const_mul 2
  have hstrict : (∫ q in D, v q ^ 2 ∂μ) < η := by
    calc
      _ = ∫ q in D, 2 * (v q ^ 2 / (2 : ℝ)) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => congrFun heq q
      _ = 2 * (∫ q in D, v q ^ 2 / (2 : ℝ) ∂μ) :=
        integral_const_mul _ _
      _ < 2 * (η / 2) :=
        mul_lt_mul_of_pos_left (hle.trans_lt hsmall) (by norm_num)
      _ = η := by ring
  calc
    _ = ∫⁻ q in D, ENNReal.ofReal (v q ^ 2) ∂μ := by
      apply lintegral_congr
      intro q
      exact (ENNReal.ofReal_pow (hv q) 2).symm
    _ = ENNReal.ofReal (∫ q in D, v q ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hsq.integrableOn
        (Eventually.of_forall fun q => sq_nonneg _)).symm
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr hstrict

theorem one_diagonal_has_uniform_actual_tails_on_every_higher_subset :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
      (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
      (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
      (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
      (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b
        (x j) (a j) (z j) (F j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
      let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
        ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
      let h := fun q : NativeP S => actualCompletedHeight disk q.val
      let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
      Tendsto δ atTop (𝓝 0) →
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
      ∃ (k : ℕ → ℕ) (raw : S.Configuration → PhysicalBodyRead S),
        let c := fun j => actualCoreOf S (a j (k j))
        let f := fun j => F j (k j)
        let E := fun j => ∫ q, |d (f j) q - d (H j) q| ∂S.measure
        StrictMono k ∧ Continuous raw ∧
        (∀ y U, sameNativeWeakCurvature S y U →
          (fun q => raw y q) =ᵐ[S.measure] readOriginalFullCurvature S U) ∧
        (∀ P : ℕ → ℕ → Prop, (∀ j n, P j n) → ∀ j, P j (k j)) ∧
        (∀ P : ℕ → ℕ → Prop, (∀ᶠ j in atTop, ∀ n ≥ j, P j n) →
          ∀ᶠ j in atTop, P j (k j)) ∧
        (∀ j,
          fullCoreRows S «Π₀» V path γ ε C M L B Ω b
            (a j (k j)) (z j (k j)) (f j) (W j (k j)) ∧
          (∃ A : ASDConfiguration.SmoothSU2Connection S.bundle,
            sameNativeSmoothPrototype S (a j (k j)) A (f j)) ∧
          sameNativeWeakCurvature S (c j) (f j) ∧
          ((fun q => raw (c j) q) =ᵐ[S.measure] readOriginalFullCurvature S (f j)) ∧
          ((fun q => raw (x j) q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
          Integrable (d (H j)) S.measure ∧ Integrable (d (f j)) S.measure ∧
          dist (c j) (x j) < δ j ∧ dist (raw (c j)) (raw (x j)) < δ j ∧
          E j < δ j ∧
          ∀ D : Set (NativeP S),
            |(∫ q in D, d (f j) q ∂S.measure) -
              (∫ q in D, d (H j) q ∂S.measure)| < δ j) ∧
        (
          Tendsto (fun j => dist (c j) (x j)) atTop (𝓝 0) ∧
          Tendsto (fun j => dist (raw (c j)) (raw (x j))) atTop (𝓝 0) ∧
          Tendsto E atTop (𝓝 0) ∧
          ∀ D : ℕ → Set (NativeP S),
            Tendsto (fun j => |(∫ q in D j, d (f j) q ∂S.measure) -
              (∫ q in D j, d (H j) q ∂S.measure)|) atTop (𝓝 0)) ∧
        ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
          (∫ q in {q | t ≤ h q}, d (f j) q ∂S.measure) < η ∧
          ∀ D : Set (NativeP S), D ⊆ {q | t ≤ h q} →
            (∫⁻ q in D, (ENNReal.ofReal ‖readOriginalFullCurvature S (f j) q‖)^2
              ∂S.measure) < ENNReal.ofReal η := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hNormal hFlat hFrames «Π₀» V path γ ε C M L B Ω b x a z F W H htrace hH δ hδ d h T htδ ht
  obtain ⟨k, raw, hk, hraw, hread, hkeep, hevent, hrows, hlim⟩ :=
    the_same_actual_rows_approximate_every_moving_energy_window
      S hν hG hNormal hFlat hFrames «Π₀» V path γ ε C M L B Ω b
      x a z F W H htrace hH δ hδ
  refine ⟨k, raw, hk, hraw, hread, hkeep, hevent, hrows, hlim htδ, ?_⟩
  let f := fun j => F j (k j)
  let _ := S.completion.ambientT2
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hm (t : ℝ) : MeasurableSet {q | t ≤ h q} :=
    (isClosed_le continuous_const hh).measurableSet
  have hi (j : ℕ) : Integrable (d (f j)) S.measure := by
    obtain ⟨_, _, _, _, _, _, hi', _⟩ := hrows j
    exact hi'
  have hd (j : ℕ) (D : Set (NativeP S)) :
      |(∫ q in D, d (f j) q ∂S.measure) -
        (∫ q in D, d (H j) q ∂S.measure)| < δ j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hd'⟩ := hrows j
    exact hd' D
  intro η hη
  obtain ⟨R,hR,hsmall⟩ := transfer_uniform_height_tails
    (μ := S.measure) (h := h) (f := fun j => d (f j)) (g := fun j => d (H j))
    hm hi htδ hd ht (η / 2) (half_pos hη)
  refine ⟨R,hR,?_⟩
  intro j t htR
  have hs := hsmall j t htR
  refine ⟨hs.trans (half_lt_self hη), ?_⟩
  intro D hD
  exact square_mass_of_arbitrary_subsets
    (μ := S.measure) (fun q => ‖readOriginalFullCurvature S (f j) q‖)
    (fun _ => norm_nonneg _) (hi j) hD hη hs

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
      (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
      (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
      (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
      (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b
        (x j) (a j) (z j) (F j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
      let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
        ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
      let h := fun q : NativeP S => actualCompletedHeight disk q.val
      let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
      Tendsto δ atTop (𝓝 0) →
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
      ∃ (k : ℕ → ℕ) (raw : S.Configuration → PhysicalBodyRead S),
        let c := fun j => actualCoreOf S (a j (k j))
        let f := fun j => F j (k j)
        let E := fun j => ∫ q, |d (f j) q - d (H j) q| ∂S.measure
        StrictMono k ∧ Continuous raw ∧
        (∀ y U, sameNativeWeakCurvature S y U →
          (fun q => raw y q) =ᵐ[S.measure] readOriginalFullCurvature S U) ∧
        (∀ P : ℕ → ℕ → Prop, (∀ j n, P j n) → ∀ j, P j (k j)) ∧
        (∀ P : ℕ → ℕ → Prop, (∀ᶠ j in atTop, ∀ n ≥ j, P j n) →
          ∀ᶠ j in atTop, P j (k j)) ∧
        (∀ j,
          fullCoreRows S «Π₀» V path γ ε C M L B Ω b
            (a j (k j)) (z j (k j)) (f j) (W j (k j)) ∧
          (∃ A : ASDConfiguration.SmoothSU2Connection S.bundle,
            sameNativeSmoothPrototype S (a j (k j)) A (f j)) ∧
          sameNativeWeakCurvature S (c j) (f j) ∧
          ((fun q => raw (c j) q) =ᵐ[S.measure] readOriginalFullCurvature S (f j)) ∧
          ((fun q => raw (x j) q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
          Integrable (d (H j)) S.measure ∧ Integrable (d (f j)) S.measure ∧
          dist (c j) (x j) < δ j ∧ dist (raw (c j)) (raw (x j)) < δ j ∧
          E j < δ j ∧
          ∀ D : Set (NativeP S),
            |(∫ q in D, d (f j) q ∂S.measure) -
              (∫ q in D, d (H j) q ∂S.measure)| < δ j) ∧
        (
          Tendsto (fun j => dist (c j) (x j)) atTop (𝓝 0) ∧
          Tendsto (fun j => dist (raw (c j)) (raw (x j))) atTop (𝓝 0) ∧
          Tendsto E atTop (𝓝 0) ∧
          ∀ D : ℕ → Set (NativeP S),
            Tendsto (fun j => |(∫ q in D j, d (f j) q ∂S.measure) -
              (∫ q in D j, d (H j) q ∂S.measure)|) atTop (𝓝 0)) ∧
        ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
          (∫ q in {q | t ≤ h q}, d (f j) q ∂S.measure) < η ∧
          ∀ D : Set (NativeP S), D ⊆ {q | t ≤ h q} →
            (∫⁻ q in D, (ENNReal.ofReal ‖readOriginalFullCurvature S (f j) q‖)^2
              ∂S.measure) < ENNReal.ofReal η := one_diagonal_has_uniform_actual_tails_on_every_higher_subset.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalOfActualCoresHasUniformlySmallFullCurvatureTails
