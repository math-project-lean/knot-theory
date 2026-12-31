import KnotHolonomy.ProofExecution20261113.OriginalTheActualRepeatedEndSamplesPayOneCommonSeamBound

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
set_option maxHeartbeats 1100000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CovariantSobolev
open scoped Matrix Matrix.Norms.Elementwise
open OriginalTheActualRepeatedEndSamplesPayOneCommonSeamBound

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTailBudgetPaysOnEveryDiagonalOfTheChosenEnd

universe u

private theorem commonTailDiagonal
    (T : ℕ → ℝ → ℝ) (hpos : ∀ n t, 0 ≤ T n t)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < ε)
    (D A : ℝ) (u n : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hun : ∀ k, u k ≤ n k) :
    Tendsto (fun k => A * (D * T (n k) (u k) + 16 * (1 / 2 : ℝ) ^ (n k)))
      atTop (𝓝 0) := by
  have hreal : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  have hindex : Tendsto n atTop atTop := tendsto_atTop_mono hun hu
  have htail : Tendsto (fun k => T (n k) (u k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨R, _, hR⟩ := htight ε hε
    filter_upwards [hreal.eventually (eventually_ge_atTop R)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos _ _)]
    exact hR (n k) (u k) hk
  have hgeo : Tendsto (fun k => (1 / 2 : ℝ) ^ (n k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp hindex
  simpa only [mul_zero, add_zero] using
    ((htail.const_mul D).add (hgeo.const_mul 16)).const_mul A

theorem the_same_tail_budget_pays_on_every_diagonal_of_the_chosen_end :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    1 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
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
              ∀ N J : ℕ → ℕ, (∀ n, n ≤ N n) →
              (∀ n, ((N n : ℝ) + 2) ^ 4 * (1 / 2 : ℝ) ^ (J n) ≤ (1 / 2 : ℝ) ^ n) →
              ∀ (f : ℕ → ASDClosedGraph.TwoForm S.bundle) (α : ℕ → ActualCore S),
              (∀ n, ∃ A, sameNativeSmoothPrototype S (α n) A (f n)) →
              let y := fun n => actualCoreOf S (α n)
              let δ := fun n => (1 / 2 : ℝ) ^ (J n)
              (∀ n, dist (y n) (x n) ≤ δ n ∧ Integrable (d (f n)) S.measure ∧
                ∀ E : Set (NativeP S),
                  |(∫ p in E, d (f n) p ∂S.measure) -
                    (∫ p in E, d (H n) p ∂S.measure)| ≤ δ n) →
    let P₀ := NativeP S
    let Bundle₀ := S.bundle
    let J₁ := S.adjoint
    letI := J₁.fiberBundle
    letI := J₁.vectorBundle
    letI := J₁.smoothBundle
    let H₁ := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H₁) =>
      ASDDomains.PhysicalRealization Bundle₀ J₁ S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    ∀ (e : Bool) (Q : Type) (_q₀ : Q),
    let Y := EndBase K e
    ∀ θ : NativeP S → ℝ × Y,
    (∀ x, θ (c e x).val = endTimeProduct K e x) →
    0 ≤ c₀ e →
    ∀ A : ℕ → H₁, (∀ n, Phys (x n) (A n)) →
    ∀ b : ℕ → ℝ,
    (∀ n : ℕ, 3 ≤ n →
      (N n : ℝ) - 1 < b n ∧
      ∃ s : ℝ, (n : ℝ) ≤ s ∧ b n ∈ Ioc s (s + 1) ∧ s ≤ (N n : ℝ) ∧
      ∃ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S (α n)),
      ∃ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val ∧
      ∃ hb₁ : 1 < b n,
      let μ := endBaseVolume K ν e
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b n, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      let slice := fun e (s : ℝ) =>
        ∫ y, d (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
      let cost := fun s => slice false s + slice true s
      MemLp rows 2 μ ∧
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c₀ e) ^ 2 * (∫ t in Ioc s (s + 1), cost t)) →
    ∀ Good : H₁ → ℝ → ℝ → ℝ → (ℝ × Y → Q) → Prop,
     (letI : ∀ q : P₀, NormedAddCommGroup (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
      letI : ∀ q : P₀, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
      letI : ∀ q : P₀, NormedSpace ℝ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
      letI : ∀ q : P₀, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
      letI : ∀ q : P₀, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
        fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
      letI : ∀ q : P₀, CompleteSpace (Bundle₀.Fiber q) :=
        fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
      letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      ∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection Bundle₀) (F₀ : ASDClosedGraph.TwoForm Bundle₀),
      A.val.val = CobordismPerturbations.coreConnection S α →
      ASDClosedGraph.CurvatureRepresents Bundle₀ A.val.val F₀ →
      let d := fun q : P₀ => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
      Integrable d S.measure →
      let rows := fun e (s : ℝ) =>
        ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
      let cost := fun s => rows false s + rows true s
      let μ := endBaseVolume K ν e
      let U := α.val.val
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ (a b : ℝ) (ha : 2 < a) (hab : a < b),
      ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S α),
      ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val →
      let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      MemLp rows 2 μ →
      let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P₀) :=
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
          (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)
      ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor Bundle₀ 1),
        ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
      ∀ (y : S.Configuration),
        ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
      ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
      IntegrableOn cost (Ioc a (N + 1)) →
      (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
      let wt := fun t : ℝ => 1 + t - a
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
        ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
        (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
        ∃ v : ℝ × Y → Q, Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) →
    ∃ R : ℕ, ∃ err : ℕ × ℕ → ℝ, ∃ vrow : ℕ × ℕ → ℝ × Y → Q,
      (∀ u n : ℕ, R ≤ u → u ≤ n →
        (N n : ℝ) - 1 < b n ∧ Good (A n) (u : ℝ) (b n) (err (u, n)) (vrow (u, n))) ∧
      (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
        Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
      (∃ Emax : ℝ, 0 < Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
        0 ≤ err (u, n) ∧ err (u, n) ≤ Emax) := by
  intro K disk ν omega S
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
    P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H path
    htrace hweak h d T htight c₀ N J hnN hpay f α hprototype y δ hsample
    P₀ Bundle₀ J₁
  letI := J₁.fiberBundle
  letI := J₁.vectorBundle
  letI := J₁.smoothBundle
  intro H₁ Phys e Q q₀ Y θ hθ hc₀ A hPhys b₁ hcut
    Good hsupply
  have hν₀ : 0 < ν := lt_trans Nat.zero_lt_one hν
  obtain ⟨R₀, D₀, hR, _, hE, _, hcost⟩ :=
    the_actual_repeated_end_samples_pay_one_common_seam_bound
      S hν₀ hG hMeasured hNormal hFlat hFrames c hc X value further D Ω htable
      P V hcP hf γ ε C M L B b hε hC hM phase hLattice x a z F W H htrace hweak htight
      c₀ N J hnN hpay f y hsample
  let R := ⌈R₀⌉₊
  let η := fun (n : ℕ) (a : ℝ) => D₀ * T n a + 16 * (1 / 2 : ℝ) ^ n
  let coef := 3 + 4 * (2 * c₀ e) ^ 2
  let err := fun i : ℕ × ℕ => coef * η i.2 (i.1 : ℝ)
  have hleft (u : ℕ) (hu : R ≤ u) : R₀ ≤ (u : ℝ) :=
    (Nat.le_ceil R₀).trans (Nat.cast_le.mpr hu)
  have hT (j : ℕ) (t : ℝ) : 0 ≤ T j t := by
    apply integral_nonneg
    intro q
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have hdiag (u n : ℕ → ℕ) (hu : Tendsto u atTop atTop) (hun : ∀ k, u k ≤ n k) :
      Tendsto (fun k => err (u k, n k)) atTop (𝓝 0) :=
    commonTailDiagonal T hT htight D₀ coef u n hu hun
  have hbound : ∃ Emax : ℝ, 0 < Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
      0 ≤ err (u, n) ∧ err (u, n) ≤ Emax := by
    refine ⟨_, hE, ?_⟩
    intro u n hu hun
    obtain ⟨hη, hmax, _⟩ := hcost n u (hleft u hu) (Nat.cast_le.mpr hun)
    have hcpos : 0 ≤ coef := by unfold coef; positivity
    exact ⟨mul_nonneg hcpos hη, hmax e⟩
  letI : ∀ q : P₀, NormedAddCommGroup (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
  letI : ∀ q : P₀, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
  letI : ∀ q : P₀, NormedSpace ℝ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
  letI : ∀ q : P₀, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
  letI : ∀ q : P₀, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
  letI : ∀ q : P₀, CompleteSpace (Bundle₀.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
  letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
  let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P₀) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
      (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (T q)
  have hX (n : ℕ) : (fun q => (x n).val 0 q) =ᵐ[S.measure] Z (A n) := by
    have hp := hPhys n
    unfold Phys ASDDomains.PhysicalRealization at hp
    filter_upwards [hp] with q hq
    simpa only [Z, CFCMetricReadout.originalTensorReadout_full_value,
      CovariantWeakSobolev.weightedTensor, ASDDomains.zeroJet, one_mul, one_smul]
      using hq.symm
  have hY (n : ℕ) : (fun q => (y n).val 0 q) =ᵐ[S.measure] Z (α n).val.val := by
    filter_upwards [((α n).val.property.2 (0 : Fin (S.order - 1 + 1))).coeFn_toLp] with q hq
    refine hq.trans ?_
    change CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (α n).val.val 0 q =
        Z (α n).val.val q
    simp only [CovariantSobolev.weightedJet,
      CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self, one_mul]
    rfl
  have hex (i : ℕ × ℕ) : ∃ v : ℝ × Y → Q,
      R ≤ i.1 → i.1 ≤ i.2 →
      (N i.2 : ℝ) - 1 < b₁ i.2 ∧ Good (A i.2) (i.1 : ℝ) (b₁ i.2) (err i) v := by
    rcases i with ⟨u, n⟩
    by_cases hu : R ≤ u
    · by_cases hun : u ≤ n
      · have hra := hleft u hu
        have ha₃ := hR.trans hra
        have ha : 2 < (u : ℝ) := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) ha₃
        have hn : 3 ≤ n := le_trans (by exact_mod_cast ha₃ : 3 ≤ u) hun
        obtain ⟨hb, s, hns, hbs, hsN, R₁, A₀, g₀, hact, _, hrows, htr⟩ := hcut n hn
        have hus := (Nat.cast_le.mpr hun : (u : ℝ) ≤ n).trans hns
        have hab := hus.trans_lt hbs.1
        obtain ⟨hη, _, hpos, hint, _, hle, hfour, hthird, hdist, hδle⟩ :=
          hcost n u hra (Nat.cast_le.mpr hun)
        obtain ⟨A₁, hA, hF, _⟩ := hprototype n
        have hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (α n).val.val :=
          (α n).val.property.1
        have hδ : 0 ≤ δ n := by unfold δ; positivity
        obtain ⟨v, hv⟩ := hsupply (α n) A₁ (f n) hA hF (hsample n).2.1 hU
          u (b₁ n) ha hab R₁ A₀ g₀ hact hrows (x n) (A n) (hX n) (y n) (hY n)
          s ((u : ℝ) + (N n : ℝ)) (c₀ e) hus hbs (hle s hsN) hc₀ hint
          (Filter.Eventually.of_forall hpos) htr (η n u) (δ n) 1 hη hδ zero_le_one
          hfour hthird hdist hδle
        have hcoef : 2 + 4 * (2 * c₀ e) ^ 2 + (1 : ℝ) ^ 2 = coef := by
          unfold coef
          ring
        rw [hcoef] at hv
        exact ⟨v, fun _ _ => ⟨hb, hv⟩⟩
      · exact ⟨fun _ => q₀, fun _ h => (hun h).elim⟩
    · exact ⟨fun _ => q₀, fun h => (hu h).elim⟩
  exact ⟨R, err, fun i => Classical.choose (hex i),
    fun u n => Classical.choose_spec (hex (u, n)), hdiag, hbound⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    1 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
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
              ∀ N J : ℕ → ℕ, (∀ n, n ≤ N n) →
              (∀ n, ((N n : ℝ) + 2) ^ 4 * (1 / 2 : ℝ) ^ (J n) ≤ (1 / 2 : ℝ) ^ n) →
              ∀ (f : ℕ → ASDClosedGraph.TwoForm S.bundle) (α : ℕ → ActualCore S),
              (∀ n, ∃ A, sameNativeSmoothPrototype S (α n) A (f n)) →
              let y := fun n => actualCoreOf S (α n)
              let δ := fun n => (1 / 2 : ℝ) ^ (J n)
              (∀ n, dist (y n) (x n) ≤ δ n ∧ Integrable (d (f n)) S.measure ∧
                ∀ E : Set (NativeP S),
                  |(∫ p in E, d (f n) p ∂S.measure) -
                    (∫ p in E, d (H n) p ∂S.measure)| ≤ δ n) →
    let P₀ := NativeP S
    let Bundle₀ := S.bundle
    let J₁ := S.adjoint
    letI := J₁.fiberBundle
    letI := J₁.vectorBundle
    letI := J₁.smoothBundle
    let H₁ := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H₁) =>
      ASDDomains.PhysicalRealization Bundle₀ J₁ S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    ∀ (e : Bool) (Q : Type) (_q₀ : Q),
    let Y := EndBase K e
    ∀ θ : NativeP S → ℝ × Y,
    (∀ x, θ (c e x).val = endTimeProduct K e x) →
    0 ≤ c₀ e →
    ∀ A : ℕ → H₁, (∀ n, Phys (x n) (A n)) →
    ∀ b : ℕ → ℝ,
    (∀ n : ℕ, 3 ≤ n →
      (N n : ℝ) - 1 < b n ∧
      ∃ s : ℝ, (n : ℝ) ≤ s ∧ b n ∈ Ioc s (s + 1) ∧ s ≤ (N n : ℝ) ∧
      ∃ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S (α n)),
      ∃ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val ∧
      ∃ hb₁ : 1 < b n,
      let μ := endBaseVolume K ν e
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b n, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      let slice := fun e (s : ℝ) =>
        ∫ y, d (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
      let cost := fun s => slice false s + slice true s
      MemLp rows 2 μ ∧
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c₀ e) ^ 2 * (∫ t in Ioc s (s + 1), cost t)) →
    ∀ Good : H₁ → ℝ → ℝ → ℝ → (ℝ × Y → Q) → Prop,
     (letI : ∀ q : P₀, NormedAddCommGroup (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.normedFiber Bundle₀ q
      letI : ∀ q : P₀, InnerProductSpace ℂ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.hermitianFiber Bundle₀ q
      letI : ∀ q : P₀, NormedSpace ℝ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.realNormedFiber Bundle₀ q
      letI : ∀ q : P₀, IsScalarTower ℝ ℂ (Bundle₀.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.scalarTower Bundle₀ q
      letI : ∀ q : P₀, FiniteDimensional ℂ (Bundle₀.Fiber q) :=
        fun q => ASDAdjoint.fiberFiniteDimensional Bundle₀ q
      letI : ∀ q : P₀, CompleteSpace (Bundle₀.Fiber q) :=
        fun q => ASDAdjoint.fiberCompleteSpace Bundle₀ q
      letI : ∀ q : P₀, NormedAddCommGroup (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      letI : ∀ q : P₀, InnerProductSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      letI : ∀ q : P₀, NormedSpace ℝ (ASDAdjoint.Fiber Bundle₀ q) :=
        fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (Bundle₀.Fiber q)))
      ∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection Bundle₀) (F₀ : ASDClosedGraph.TwoForm Bundle₀),
      A.val.val = CobordismPerturbations.coreConnection S α →
      ASDClosedGraph.CurvatureRepresents Bundle₀ A.val.val F₀ →
      let d := fun q : P₀ => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
      Integrable d S.measure →
      let rows := fun e (s : ℝ) =>
        ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
      let cost := fun s => rows false s + rows true s
      let μ := endBaseVolume K ν e
      let U := α.val.val
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ (a b : ℝ) (ha : 2 < a) (hab : a < b),
      ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
        (CobordismPerturbations.coreConnection S α),
      ∀ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e)),
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ (S.boundary e) = A₀.val →
      let hb₁ : 1 < b := lt_trans (by norm_num : (1 : ℝ) < 2) (ha.trans hab)
      let rows := fun y : Y =>
        formRows ν (R₁.connection e ⟨b, zero_lt_one.trans hb₁⟩ hb₁) y - formRows ν A₀.val y
      MemLp rows 2 μ →
      let Z (T : ASDAdjoint.CovariantTensor Bundle₀ 1) (q : P₀) :=
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber Bundle₀)
          (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)
      ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor Bundle₀ 1),
        ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
      ∀ (y : S.Configuration),
        ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
      ∀ (s N c' : ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c' →
      IntegrableOn cost (Ioc a (N + 1)) →
      (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
      (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * c') ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
      let wt := fun t : ℝ => 1 + t - a
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
        ∀ (η₀ δ₀ K₀ : ℝ), 0 ≤ η₀ → 0 ≤ δ₀ → 0 ≤ K₀ →
        (N + 2) ^ 4 * δ₀ ≤ η₀ → m ≤ η₀ → dist y x ≤ K₀ * δ₀ → δ₀ ≤ 1 →
        ∃ v : ℝ × Y → Q, Good T a b ((2 + 4 * (2 * c') ^ 2 + K₀ ^ 2) * η₀) v) →
    ∃ R : ℕ, ∃ err : ℕ × ℕ → ℝ, ∃ vrow : ℕ × ℕ → ℝ × Y → Q,
      (∀ u n : ℕ, R ≤ u → u ≤ n →
        (N n : ℝ) - 1 < b n ∧ Good (A n) (u : ℝ) (b n) (err (u, n)) (vrow (u, n))) ∧
      (∀ u n : ℕ → ℕ, Tendsto u atTop atTop → (∀ k, u k ≤ n k) →
        Tendsto (fun k => err (u k, n k)) atTop (𝓝 0)) ∧
      (∃ Emax : ℝ, 0 < Emax ∧ ∀ u n : ℕ, R ≤ u → u ≤ n →
        0 ≤ err (u, n) ∧ err (u, n) ≤ Emax) := the_same_tail_budget_pays_on_every_diagonal_of_the_chosen_end.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTailBudgetPaysOnEveryDiagonalOfTheChosenEnd
