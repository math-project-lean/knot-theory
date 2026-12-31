import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalApproximationHasTheWholeCubicEndCost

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
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSamePhysicalApproximationHasTheWholeCubicEndCost

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSamplePaysEveryRealProjectionBudgetOnBothEnds

universe u

-- Only squares of the two projection constants enter the comparison.
private theorem compare_both_ends (c : Bool → ℝ) :
    let A := fun e => 3 + 4 * (2 * c e) ^ 2
    let A₀ := 3 + 4 * (2 * c false) ^ 2 + 4 * (2 * c true) ^ 2
    0 < A₀ ∧ ∀ e, 0 ≤ A e ∧ A e ≤ A₀ := by
  intro A A₀
  have hf : 0 ≤ 4 * (2 * c false) ^ 2 := by positivity
  have ht : 0 ≤ 4 * (2 * c true) ^ 2 := by positivity
  constructor
  · dsimp [A₀]
    positivity
  intro e
  constructor
  · dsimp [A]
    positivity
  cases e
  · exact le_add_of_nonneg_right ht
  · change 3 + 4 * (2 * c true) ^ 2 ≤
      3 + 4 * (2 * c false) ^ 2 + 4 * (2 * c true) ^ 2
    exact add_le_add (le_add_of_nonneg_right hf) le_rfl

-- A fixed admissible left endpoint need not tend to infinity.  This estimate
-- only uses the unit bound on the original tail, with no restriction on n.
private theorem fixed_endpoint_bound
    (D t : ℝ) (hD : 0 < D) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (n : ℕ)
    (A : Bool → ℝ) (A₀ : ℝ) (hA : ∀ e, 0 ≤ A e ∧ A e ≤ A₀) :
    let η := D * t + 16 * (1 / 2 : ℝ) ^ n
    0 ≤ η ∧ ∀ e, A e * η ≤ A₀ * (D + 16) := by
  intro η
  have hp : (1 / 2 : ℝ) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hη : 0 ≤ η := by
    dsimp [η]
    positivity
  have hη₁ : η ≤ D + 16 := by
    calc
      η ≤ D * 1 + 16 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left ht₁ hD.le)
          (mul_le_mul_of_nonneg_left hp (by norm_num))
      _ = _ := by ring
  refine ⟨hη, ?_⟩
  intro e
  exact mul_le_mul (hA e).2 hη₁ hη ((hA e).1.trans (hA e).2)

-- The threshold is real.  A natural cutoff for the geometric error is
-- incorporated into it without rounding the actual left endpoint.
private theorem small_on_every_late_window
    (T : ℕ → ℝ → ℝ) (hT : ∀ j t, 0 ≤ T j t)
    (htight : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η)
    (R₀ D : ℝ) (hD : 0 < D) (A : Bool → ℝ) (A₀ : ℝ)
    (hA₀ : 0 < A₀) (hA : ∀ e, 0 ≤ A e ∧ A e ≤ A₀) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, R₀ ≤ r ∧
      ∀ (j n : ℕ) (a : ℝ), r ≤ a → a ≤ (n : ℝ) →
        ∀ e, A e * (D * T j a + 16 * (1 / 2 : ℝ) ^ n) < ε := by
  intro ε hε
  let q := ε / A₀
  have hq : 0 < q := div_pos hε hA₀
  obtain ⟨R, _, hR⟩ := htight (q / 2 / D) (by positivity)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hevent : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < q / 2 / 16 :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk⟩ := eventually_atTop.1 hevent
  refine ⟨max R₀ (max R (k : ℝ)), le_max_left _ _, ?_⟩
  intro j n a ha han e
  have hpair : R ≤ a ∧ (k : ℝ) ≤ a := max_le_iff.mp (max_le_iff.mp ha).2
  have hkn : k ≤ n := by
    exact_mod_cast hpair.2.trans han
  have ht : D * T j a < q / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hD).mp (hR j a hpair.1)
  have hp : 16 * (1 / 2 : ℝ) ^ n < q / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp (hk n hkn)
  have hsum : D * T j a + 16 * (1 / 2 : ℝ) ^ n < q := by
    exact (add_lt_add ht hp).trans_eq (add_halves q)
  have hnonneg : 0 ≤ D * T j a + 16 * (1 / 2 : ℝ) ^ n :=
    add_nonneg (mul_nonneg hD.le (hT j a)) (by positivity)
  calc
    _ ≤ A₀ * (D * T j a + 16 * (1 / 2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_right (hA e).2 hnonneg
    _ < A₀ * q := mul_lt_mul_of_pos_left hsum hA₀
    _ = ε := mul_div_cancel₀ ε hA₀.ne'

-- Keep the exact integration interval.  Only the real parameter in the
-- endpoint estimate is translated, from N to a + N.
private theorem translate_last_window
    (n N : ℕ) (a δ t D : ℝ) (ha : 3 ≤ a) (han : a ≤ (n : ℝ)) (hnN : n ≤ N)
    (hδ : 0 ≤ δ) (hpay : ((N : ℝ) + 2) ^ 4 * δ ≤ (1 / 2 : ℝ) ^ n)
    (ht : 0 ≤ t) (hD : 0 < D) :
    let L₀ := a + (N : ℝ)
    let η := D * t + 16 * (1 / 2 : ℝ) ^ n
    (∀ s : ℝ, s ≤ (N : ℝ) → s ≤ L₀) ∧
    (L₀ + 2) ^ 4 * δ ≤ η ∧
    D * t + ((N : ℝ) + 2) ^ 4 * δ ≤ η ∧ δ ≤ 1 := by
  intro L₀ η
  have ha₀ : 0 ≤ a := le_trans (by norm_num) ha
  have haN : a ≤ (N : ℝ) := han.trans (Nat.cast_le.mpr hnN)
  have hs (s : ℝ) (hsN : s ≤ (N : ℝ)) : s ≤ L₀ :=
    hsN.trans (le_add_of_nonneg_left ha₀)
  have hscale : L₀ + 2 ≤ 2 * ((N : ℝ) + 2) := by
    dsimp [L₀]
    linarith only [haN]
  have hfour : (L₀ + 2) ^ 4 ≤ 16 * ((N : ℝ) + 2) ^ 4 := by
    calc
      _ ≤ (2 * ((N : ℝ) + 2)) ^ 4 :=
        pow_le_pow_left₀ (by dsimp [L₀]; positivity) hscale 4
      _ = _ := by rw [mul_pow]; norm_num
  have hpaid : (L₀ + 2) ^ 4 * δ ≤ η := by
    calc
      _ ≤ 16 * ((N : ℝ) + 2) ^ 4 * δ := mul_le_mul_of_nonneg_right hfour hδ
      _ = 16 * (((N : ℝ) + 2) ^ 4 * δ) := mul_assoc _ _ _
      _ ≤ 16 * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpay (by norm_num)
      _ ≤ η := le_add_of_nonneg_left (mul_nonneg hD.le ht)
  have hunit : 1 ≤ ((N : ℝ) + 2) ^ 4 := by
    apply one_le_pow₀
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hδ₁ : δ ≤ 1 := by
    calc
      δ ≤ ((N : ℝ) + 2) ^ 4 * δ := le_mul_of_one_le_left hδ hunit
      _ ≤ (1 / 2 : ℝ) ^ n := hpay
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfactor : (1 / 2 : ℝ) ^ n ≤ 16 * (1 / 2 : ℝ) ^ n :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  exact ⟨hs, hpaid, add_le_add le_rfl (hpay.trans hfactor), hδ₁⟩

theorem the_same_sample_pays_every_real_projection_budget_on_both_ends :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S X value further D Ω →
        ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
          P.CutoffConditions → (∀ e, P.fixed e = 0) →
          ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
            (∀ e, 0 < ε e) → (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
            ∀ phase : ℝ,
            (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e))
              (Γ : Bool → ℝ),
              (∀ e : Bool,
                let k := ASDGeometry.endKnot (K := K) e
                let μ := endBaseVolume K ν e
                let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
                let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
                MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
                Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
                ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
                  ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
            ∀ (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
              (z : ℕ → ℕ → EquationSpace S)
              (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
              (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
              let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
              (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B Ω b
                (x j) (a j) (z j) (F j) (W j)) →
              (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
              let h := fun p : NativeP S => actualCompletedHeight disk p.val
              let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
                ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
              let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
              (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
              ∀ c₀ : Bool → ℝ,
              ∃ R₀ D₀ : ℝ, 3 ≤ R₀ ∧ 0 < D₀ ∧
                let η := fun (j n : ℕ) (a : ℝ) => D₀ * T j a + 16 * (1 / 2 : ℝ) ^ n
                let A := fun e => 3 + 4 * (2 * c₀ e) ^ 2
                let A₀ := 3 + 4 * (2 * c₀ false) ^ 2 + 4 * (2 * c₀ true) ^ 2
                let Emax := A₀ * (D₀ + 16)
                0 < Emax ∧
                (∀ (j n : ℕ) (a : ℝ), R₀ ≤ a → 0 ≤ η j n a ∧
                  ∀ e, A e * η j n a ≤ Emax) ∧
                (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, R₀ ≤ r ∧
                  ∀ (j n : ℕ) (a : ℝ), r ≤ a → a ≤ (n : ℝ) →
                    ∀ e, A e * η j n a < ε) ∧
                ∀ (j n N : ℕ) (a : ℝ), R₀ ≤ a → a ≤ (n : ℝ) → n ≤ N →
                  ∀ (f : ASDClosedGraph.TwoForm S.bundle) (δ : ℝ) (y : S.Configuration),
                  0 ≤ δ → ((N : ℝ) + 2) ^ 4 * δ ≤ (1 / 2 : ℝ) ^ n →
                  dist y (x j) ≤ δ → Integrable (d f) S.measure →
                  (∀ E : Set (NativeP S),
                    |(∫ p in E, d f p ∂S.measure) - (∫ p in E, d (H j) p ∂S.measure)| ≤ δ) →
                  let rows := fun e (s : ℝ) =>
                    ∫ y, d f (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => rows false s + rows true s
                  let L₀ := a + (N : ℝ)
                  (∀ t, 0 ≤ cost t) ∧
                  IntegrableOn cost (Ioc a (L₀ + 1)) ∧
                  (∀ s : ℝ, 3 ≤ s → (∫ t in Ioc s (s + 1), cost t) ≤ T j s + δ) ∧
                  (∀ s : ℝ, s ≤ (N : ℝ) → s ≤ L₀) ∧
                  (L₀ + 2) ^ 4 * δ ≤ η j n a ∧
                  (∫ t in Ioc a (L₀ + 1), (1 + t - a) ^ 3 * cost t) ≤ η j n a ∧
                  dist y (x j) ≤ 1 * δ ∧ δ ≤ 1 := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
    P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H path
    htrace hweak h d T htight c₀
  obtain ⟨R, D₀, hR, hD, hsample⟩ :=
    the_same_physical_approximation_has_the_whole_cubic_end_cost
      S hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
      P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H htrace hweak htight
  obtain ⟨r, _, hr⟩ := htight 1 zero_lt_one
  let R₀ := max R r
  have hR₀ : 3 ≤ R₀ := hR.trans (le_max_left _ _)
  have hT (j : ℕ) (s : ℝ) : 0 ≤ T j s :=
    integral_nonneg fun q =>
      div_nonneg (sq_nonneg ‖readOriginalFullCurvature S (H j) q‖) (by norm_num)
  have hunit (j : ℕ) (s : ℝ) (hs : R₀ ≤ s) : T j s ≤ 1 :=
    (hr j s ((le_max_right R r).trans hs)).le
  refine ⟨R₀, D₀, hR₀, hD, ?_⟩
  intro η A A₀ Emax
  obtain ⟨hA₀, hA⟩ := compare_both_ends c₀
  have hEmax : 0 < Emax :=
    mul_pos hA₀ (add_pos hD (by norm_num))
  refine ⟨hEmax, ?_, ?_, ?_⟩
  · intro j n s hs
    exact fixed_endpoint_bound D₀ (T j s) hD (hT j s) (hunit j s hs) n A A₀ hA
  · exact small_on_every_late_window T hT htight R₀ D₀ hD A A₀ hA₀ hA
  · intro j n N s hs hsn hnN f δ y hδ hpay hy hi hclose rows cost L₀
    obtain ⟨hnonneg, hband, hmoment⟩ := hsample j f δ hδ hi hclose
    have hsR : R ≤ s := (le_max_left R r).trans hs
    obtain ⟨hwindow, hcubic⟩ := hmoment s hsR N
    obtain ⟨hcover, hterminal, hbound, hδ₁⟩ :=
      translate_last_window n N s δ (T j s) D₀ (hR₀.trans hs) hsn hnN
        hδ hpay (hT j s) hD
    have hy₁ : dist y (x j) ≤ 1 * δ := by
      rw [one_mul]
      exact hy
    exact ⟨hnonneg, hwindow, hband, hcover, hterminal, hcubic.trans hbound, hy₁, hδ₁⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
        (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S X value further D Ω →
        ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
          P.CutoffConditions → (∀ e, P.fixed e = 0) →
          ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
            (∀ e, 0 < ε e) → (∀ e, 0 ≤ C e) → (∀ e, 0 ≤ M e) →
            ∀ phase : ℝ,
            (∀ (C₀ : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e))
              (Γ : Bool → ℝ),
              (∀ e : Bool,
                let k := ASDGeometry.endKnot (K := K) e
                let μ := endBaseVolume K ν e
                let β := fun y => formRows ν (C₀ e) y - formRows ν (S.boundary e) y
                let Q₀ := quadraticRows ν (C₀ e) (S.boundary e)
                MemLp β 2 μ ∧ MemLp Q₀ 2 μ ∧
                Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q₀ y) ∂μ) ∧
                ∃ A₀ : FlatConnection k, A₀.val = C₀ e) →
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
                  ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
            ∀ (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
              (z : ℕ → ℕ → EquationSpace S)
              (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
              (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
              let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
              (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B Ω b
                (x j) (a j) (z j) (F j) (W j)) →
              (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
              let h := fun p : NativeP S => actualCompletedHeight disk p.val
              let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
                ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
              let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
              (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
              ∀ c₀ : Bool → ℝ,
              ∃ R₀ D₀ : ℝ, 3 ≤ R₀ ∧ 0 < D₀ ∧
                let η := fun (j n : ℕ) (a : ℝ) => D₀ * T j a + 16 * (1 / 2 : ℝ) ^ n
                let A := fun e => 3 + 4 * (2 * c₀ e) ^ 2
                let A₀ := 3 + 4 * (2 * c₀ false) ^ 2 + 4 * (2 * c₀ true) ^ 2
                let Emax := A₀ * (D₀ + 16)
                0 < Emax ∧
                (∀ (j n : ℕ) (a : ℝ), R₀ ≤ a → 0 ≤ η j n a ∧
                  ∀ e, A e * η j n a ≤ Emax) ∧
                (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, R₀ ≤ r ∧
                  ∀ (j n : ℕ) (a : ℝ), r ≤ a → a ≤ (n : ℝ) →
                    ∀ e, A e * η j n a < ε) ∧
                ∀ (j n N : ℕ) (a : ℝ), R₀ ≤ a → a ≤ (n : ℝ) → n ≤ N →
                  ∀ (f : ASDClosedGraph.TwoForm S.bundle) (δ : ℝ) (y : S.Configuration),
                  0 ≤ δ → ((N : ℝ) + 2) ^ 4 * δ ≤ (1 / 2 : ℝ) ^ n →
                  dist y (x j) ≤ δ → Integrable (d f) S.measure →
                  (∀ E : Set (NativeP S),
                    |(∫ p in E, d f p ∂S.measure) - (∫ p in E, d (H j) p ∂S.measure)| ≤ δ) →
                  let rows := fun e (s : ℝ) =>
                    ∫ y, d f (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => rows false s + rows true s
                  let L₀ := a + (N : ℝ)
                  (∀ t, 0 ≤ cost t) ∧
                  IntegrableOn cost (Ioc a (L₀ + 1)) ∧
                  (∀ s : ℝ, 3 ≤ s → (∫ t in Ioc s (s + 1), cost t) ≤ T j s + δ) ∧
                  (∀ s : ℝ, s ≤ (N : ℝ) → s ≤ L₀) ∧
                  (L₀ + 2) ^ 4 * δ ≤ η j n a ∧
                  (∫ t in Ioc a (L₀ + 1), (1 + t - a) ^ 3 * cost t) ≤ η j n a ∧
                  dist y (x j) ≤ 1 * δ ∧ δ ≤ 1 := the_same_sample_pays_every_real_projection_budget_on_both_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSamplePaysEveryRealProjectionBudgetOnBothEnds
