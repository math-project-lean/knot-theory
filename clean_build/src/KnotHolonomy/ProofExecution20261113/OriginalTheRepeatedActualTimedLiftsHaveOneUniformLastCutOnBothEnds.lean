import KnotHolonomy.ProofExecution20261113.OriginalTheSameTimedLiftHasSummableDiagonalApproximationErrors
import Mathlib.Data.Nat.Pairing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 680000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal NNReal
open KnotHolonomy.Dots.Interface KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (Gauge act)
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261113
open OriginalFullPerturbedBodyHasItsActualEnergyControl

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy
open OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits

attribute [local instance] LieRing.ofAssociativeRing
set_option linter.style.haveILetI false

open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open OriginalASDDataToCoulombQuotient
open OriginalEveryRegionReadsItsActualSignedChargeAndEnergy
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open scoped BigOperators Bundle InnerProductSpace
open OriginalOneDiagonalOfActualCoresHasUniformlySmallFullCurvatureTails
open OriginalOneWindowControlsBothEndsInTheActualReferenceOrbits

open OriginalOneChosenCoreHasUniformSummableWindowsAtBothEnds
open OriginalTheActualTimedLiftSuppliesUniformlyTightClassifiedGaugeRows

open OriginalTheSameTimedLiftHasSummableDiagonalApproximationErrors

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRepeatedActualTimedLiftsHaveOneUniformLastCutOnBothEnds

universe u

private theorem lastWindowBounds (r : ℝ) (hr : 2 ≤ r) (n N : ℕ)
    (hn : n + 1 ≤ N) (hN : ⌈r⌉₊ ≤ N) :
    let s := r + ((N - ⌈r⌉₊ : ℕ) : ℝ)
    (n : ℝ) ≤ s ∧ s ≤ (N : ℝ) ∧
      ∀ t ∈ Ioc s (s + 1), (N : ℝ) - 1 < t ∧ t ≤ (N : ℝ) + 1 := by
  intro s
  have hr₀ : 0 ≤ r := by linarith only [hr]
  have hs : s = r + ((N : ℝ) - (⌈r⌉₊ : ℝ)) := by
    exact congrArg (r + ·) (Nat.cast_sub hN)
  have hl : (N : ℝ) - 1 < s := by
    linarith only [hs, Nat.ceil_lt_add_one hr₀]
  have hu : s ≤ (N : ℝ) := by
    linarith only [hs, Nat.le_ceil r]
  have hn' : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
  refine ⟨by linarith only [hn', hl], hu, ?_⟩
  intro t ht
  exact ⟨hl.trans ht.1, ht.2.trans (add_le_add hu le_rfl)⟩

theorem the_repeated_actual_timed_lifts_have_one_uniform_last_cut_on_both_ends :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      B true = R →
      ActualFlatNormalConvention S → S.BoundaryIsFlat →
      OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B₁ : Bool → ℝ)
        (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
        (y₀ : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
        (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
        (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
        (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B₁ Ω b
          (y₀ j) (a j) (z j) (F j) (W j)) →
        (∀ j, sameNativeWeakCurvature S (y₀ j) (H j)) →
        let δ := fun j : ℕ => (1 / 2 : ℝ)^j
        let density := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
          ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
        let h := fun q : NativeP S => actualCompletedHeight d q.val
        let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, density (H j) q ∂S.measure
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
        smallSelection γ path ε C M L B₁ →
        (∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
           actualTimedLift S «Π₀» V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
           let β := fun e (q : ℝ × EndBase K e) =>
             if ht : 1 < q.1 then
               formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                 formRows ν (B e).val q.2
             else 0
           let density := fun e (q : ℝ × EndBase K e) =>
             ‖readOriginalFullCurvature S (F j n) (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
           let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
               let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
               let μ := endBaseVolume K ν e;
               ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                     (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                     MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                     MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                     (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                       (2 * C e)^2 * ‖U‖^2 ∧
                     (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                       (fun A₁ =>
                       ∃ g : Gauge unknotRepresentative,
                         act g (B false).val = A₁.val)
                       (fun A₁ =>
                       ∃ (J : FlatConnection K)
                         (g : Gauge K),
                         (J = B true ∨ J = F₀) ∧
                           act g J.val = A₁.val) e A₀)
           let Good := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
               let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
               let μ := endBaseVolume K ν e;
               ∃ (G : Lp Triples 2 μ),
                 sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                 (∀ᵐ y₀ ∂μ,
                   let q := (c e (endTimeCylinder K e (t,y₀))).val;
                   ‖readOriginalFullCurvature S
                     (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                       (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                   ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                     ‖U y₀‖^2 + ‖T‖^2) ∧
                 MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                 (‖U‖ < ε e → Classified e t ht U);
           (∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
             ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
               ∃ U, Good e t ht U) ∧
           (∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
             let D := fun e (s : ℝ) =>
               ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
             ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
               ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                 ∫ s in Ioc r (r+1), D false s + D true s) ∧
           let D := fun e (s : ℝ) =>
             ∫ y₀, density e (s,y₀) + ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
           let cost := fun e (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
             ‖U‖^2 + (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e);
           (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
             IntegrableOn (D e) (Ioi 1) volume ∧
             Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
           Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) ∧
           ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
             ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t,
               ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                 (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                   cost e t (U e) ≤ (∫ s in Ioc r (r+1), D false s + D true s) ∧
                   cost e t (U e) < η) ∧
                 cost false t (U false) + cost true t (U true) < η) →
        (∀ e, S.boundary e = (B e).val) →
        ∃ r : ℝ, 2 ≤ r ∧
          ∀ N J : ℕ → ℕ, (∀ n, n + 1 ≤ N n) →
          (∀ n, ⌈r⌉₊ ≤ N n) →
          (∀ n, (Nat.unpair (J n)).1 = n) →
          ∃ k : ℕ → ℕ,
            let α := fun n => a n (k n)
            let f := fun n => F n (k n)
            (∀ n, ∃ A, sameNativeSmoothPrototype S (α n) A (f n)) ∧
            (∀ n, dist (actualCoreOf S (α n)) (y₀ n) ≤ δ (J n) ∧
              Integrable (density (f n)) S.measure ∧
              ∀ D : Set P,
                |(∫ q in D, density (f n) q ∂S.measure) -
                  (∫ q in D, density (H n) q ∂S.measure)| ≤ δ (J n)) ∧
            ∃ b' : ℕ → ℝ, ∀ n : ℕ,
              (N n : ℝ) - 1 < b' n ∧ b' n ≤ (N n : ℝ) + 1 ∧
              ∃ s : ℝ, (n : ℝ) ≤ s ∧ b' n ∈ Ioc s (s + 1) ∧ s ≤ (N n : ℝ) ∧
              ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (α n)),
                ∀ e : Bool,
                ∃ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
                  (g₀ : Gauge (ASDGeometry.endKnot (K := K) e)),
                  act g₀ (S.boundary e) = A₀.val ∧
                  ∃ hb₁ : 1 < b' n,
                  let μ := endBaseVolume K ν e
                  let rows := fun y : EndBase K e =>
                    formRows ν (R₁.connection e ⟨b' n, zero_lt_one.trans hb₁⟩ hb₁) y -
                      formRows ν A₀.val y
                  let slice := fun e (s : ℝ) =>
                    ∫ y, density (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => slice false s + slice true s
                  MemLp rows 2 μ ∧
                  (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * C e) ^ 2 * (∫ t in Ioc s (s + 1), cost t) := by
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro c hc B hB hNormal hFlat hFrames «Π₀» V path γ ε C M L B₁ Ω b
    y₀ a z F W H htrace hH δ density h T ht hsmall htimed hboundary
  -- Each row of the original family appears at all paired repetition indices.
  let proj := fun j : ℕ => (Nat.unpair j).1
  have repeatedTail :
      ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T (proj j) t < η := by
    intro η hη
    obtain ⟨R', hR', htail⟩ := ht η hη
    exact ⟨R', hR', fun j t => htail (proj j) t⟩
  obtain ⟨k₀, _raw, hresult⟩ :=
    sameTimedLiftHasSummableDiagonalApproximationErrors
      m hm x hx ν ell hν hell R F₀ hR hF S hG c hc B hB hNormal hFlat hFrames
      «Π₀» V path γ ε C M L B₁ Ω b
      (fun j => y₀ (proj j)) (fun j => a (proj j)) (fun j => z (proj j))
      (fun j => F (proj j)) (fun j => W (proj j)) (fun j => H (proj j))
      (fun j => htrace (proj j)) (fun j => hH (proj j))
      repeatedTail hsmall (fun j => htimed (proj j))
  have hmain := hresult.1
  have hrows := hmain.2.2.2.2.2.1
  have samples (j : ℕ) :
      let α := a (proj j) (k₀ j)
      let f := F (proj j) (k₀ j)
      (∃ A, sameNativeSmoothPrototype S α A f) ∧
      dist (actualCoreOf S α) (y₀ (proj j)) ≤ δ j ∧
      Integrable (density f) S.measure ∧
      ∀ D : Set P,
        |(∫ q in D, density f q ∂S.measure) -
          (∫ q in D, density (H (proj j)) q ∂S.measure)| ≤ δ j := by
    obtain ⟨_, ha, _, _, _, _, hi, hd, _, _, hD⟩ := hrows j
    exact ⟨ha, hd.le, hi, fun D => (hD D).le⟩
  obtain ⟨E₀, hE₀, hthreshold⟩ := hmain.2.2.2.2.2.2.2.2
  obtain ⟨_η, _, _, _, r, hr, _Q, _, R₁, t, ht₁, _U, A₀, g, _a', hall, _⟩ :=
    hthreshold (E₀ / 2) (half_pos hE₀) (half_lt_self hE₀)
  -- Retain the restriction before quantifying over the end, so both sides use it.
  have cuts (j i : ℕ) :
      let s := r + (i : ℝ)
      t j i ∈ Ioc s (s + 1) ∧
      ∃ R₂ : EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S (a (proj j) (k₀ j))),
        ∀ e : Bool,
        ∃ (A : FlatConnection (ASDGeometry.endKnot (K := K) e))
          (g₀ : Gauge (ASDGeometry.endKnot (K := K) e)),
          act g₀ (S.boundary e) = A.val ∧
          ∃ hb : 1 < t j i,
          let μ := endBaseVolume K ν e
          let rows := fun y : EndBase K e =>
            formRows ν (R₂.connection e ⟨t j i, zero_lt_one.trans hb⟩ hb) y - formRows ν A.val y
          let f := F (proj j) (k₀ j)
          let slice := fun e (s : ℝ) =>
            ∫ y, density f (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
          let cost := fun s => slice false s + slice true s
          MemLp rows 2 μ ∧
          (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * C e) ^ 2 * (∫ z in Ioc s (s + 1), cost z) := by
    have hwindow := (hall j).2.1 i
    refine ⟨hwindow.1, R₁ j, ?_⟩
    intro e
    have hu := (hwindow.2.1 e).2.2.2.1
    have hg := hwindow.2.2.1 e
    have hcost := hg.2.1
    refine ⟨A₀ j i e, g j i e, ?_, ht₁ j i, hcost.1, ?_⟩
    · rw [hboundary e]
      exact hg.1
    · exact hcost.2.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg (2 * C e)))
  refine ⟨r, hr, ?_⟩
  intro N J hN hlarge hJ
  have hproj (n : ℕ) : proj (J n) = n := hJ n
  let k := fun n => k₀ (J n)
  refine ⟨k, ?_⟩
  intro α f
  have chosen (n : ℕ) :
      (∃ A, sameNativeSmoothPrototype S (α n) A (f n)) ∧
      dist (actualCoreOf S (α n)) (y₀ n) ≤ δ (J n) ∧
      Integrable (density (f n)) S.measure ∧
      ∀ D : Set P,
        |(∫ q in D, density (f n) q ∂S.measure) -
          (∫ q in D, density (H n) q ∂S.measure)| ≤ δ (J n) := by
    have hs := samples (J n)
    rw [hproj n] at hs
    exact hs
  let i := fun n => N n - ⌈r⌉₊
  refine ⟨fun n => (chosen n).1, fun n => (chosen n).2, fun n => t (J n) (i n), ?_⟩
  intro n
  have hc₁ := cuts (J n) (i n)
  rw [hproj n] at hc₁
  have hs := lastWindowBounds r hr n (N n) (hN n) (hlarge n)
  have hb := hs.2.2 _ hc₁.1
  exact ⟨hb.1, hb.2, r + (i n : ℝ), hs.1, hc₁.1, hs.2.1, hc₁.2⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      B true = R →
      ActualFlatNormalConvention S → S.BoundaryIsFlat →
      OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
      ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B₁ : Bool → ℝ)
        (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
        (y₀ : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
        (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
        (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
        (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B₁ Ω b
          (y₀ j) (a j) (z j) (F j) (W j)) →
        (∀ j, sameNativeWeakCurvature S (y₀ j) (H j)) →
        let δ := fun j : ℕ => (1 / 2 : ℝ)^j
        let density := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
          ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
        let h := fun q : NativeP S => actualCompletedHeight d q.val
        let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, density (H j) q ∂S.measure
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
        smallSelection γ path ε C M L B₁ →
        (∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
           actualTimedLift S «Π₀» V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
           let β := fun e (q : ℝ × EndBase K e) =>
             if ht : 1 < q.1 then
               formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                 formRows ν (B e).val q.2
             else 0
           let density := fun e (q : ℝ × EndBase K e) =>
             ‖readOriginalFullCurvature S (F j n) (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
           let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
               let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
               let μ := endBaseVolume K ν e;
               ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                     (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                     MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                     MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                     (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                       (2 * C e)^2 * ‖U‖^2 ∧
                     (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                       (fun A₁ =>
                       ∃ g : Gauge unknotRepresentative,
                         act g (B false).val = A₁.val)
                       (fun A₁ =>
                       ∃ (J : FlatConnection K)
                         (g : Gauge K),
                         (J = B true ∨ J = F₀) ∧
                           act g J.val = A₁.val) e A₀)
           let Good := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
               let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht;
               let μ := endBaseVolume K ν e;
               ∃ (G : Lp Triples 2 μ),
                 sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                 (∀ᵐ y₀ ∂μ,
                   let q := (c e (endTimeCylinder K e (t,y₀))).val;
                   ‖readOriginalFullCurvature S
                     (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                       (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                   ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                     ‖U y₀‖^2 + ‖T‖^2) ∧
                 MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                 (‖U‖ < ε e → Classified e t ht U);
           (∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
             ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
               ∃ U, Good e t ht U) ∧
           (∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
             let D := fun e (s : ℝ) =>
               ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
             ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
               ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                 ∫ s in Ioc r (r+1), D false s + D true s) ∧
           let D := fun e (s : ℝ) =>
             ∫ y₀, density e (s,y₀) + ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
           let cost := fun e (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
             ‖U‖^2 + (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e);
           (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
             IntegrableOn (D e) (Ioi 1) volume ∧
             Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
           Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) ∧
           ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
             ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t,
               ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                 (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                   cost e t (U e) ≤ (∫ s in Ioc r (r+1), D false s + D true s) ∧
                   cost e t (U e) < η) ∧
                 cost false t (U false) + cost true t (U true) < η) →
        (∀ e, S.boundary e = (B e).val) →
        ∃ r : ℝ, 2 ≤ r ∧
          ∀ N J : ℕ → ℕ, (∀ n, n + 1 ≤ N n) →
          (∀ n, ⌈r⌉₊ ≤ N n) →
          (∀ n, (Nat.unpair (J n)).1 = n) →
          ∃ k : ℕ → ℕ,
            let α := fun n => a n (k n)
            let f := fun n => F n (k n)
            (∀ n, ∃ A, sameNativeSmoothPrototype S (α n) A (f n)) ∧
            (∀ n, dist (actualCoreOf S (α n)) (y₀ n) ≤ δ (J n) ∧
              Integrable (density (f n)) S.measure ∧
              ∀ D : Set P,
                |(∫ q in D, density (f n) q ∂S.measure) -
                  (∫ q in D, density (H n) q ∂S.measure)| ≤ δ (J n)) ∧
            ∃ b' : ℕ → ℝ, ∀ n : ℕ,
              (N n : ℝ) - 1 < b' n ∧ b' n ≤ (N n : ℝ) + 1 ∧
              ∃ s : ℝ, (n : ℝ) ≤ s ∧ b' n ∈ Ioc s (s + 1) ∧ s ≤ (N n : ℝ) ∧
              ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (α n)),
                ∀ e : Bool,
                ∃ (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e))
                  (g₀ : Gauge (ASDGeometry.endKnot (K := K) e)),
                  act g₀ (S.boundary e) = A₀.val ∧
                  ∃ hb₁ : 1 < b' n,
                  let μ := endBaseVolume K ν e
                  let rows := fun y : EndBase K e =>
                    formRows ν (R₁.connection e ⟨b' n, zero_lt_one.trans hb₁⟩ hb₁) y -
                      formRows ν A₀.val y
                  let slice := fun e (s : ℝ) =>
                    ∫ y, density (f n) (c e (endTimeCylinder K e (s,y))).val ∂endBaseVolume K ν e
                  let cost := fun s => slice false s + slice true s
                  MemLp rows 2 μ ∧
                  (∫ y, ‖rows y‖ ^ 2 ∂μ) ≤ (2 * C e) ^ 2 * (∫ t in Ioc s (s + 1), cost t) := the_repeated_actual_timed_lifts_have_one_uniform_last_cut_on_both_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheRepeatedActualTimedLiftsHaveOneUniformLastCutOnBothEnds
