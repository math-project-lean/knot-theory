import KnotHolonomy.ProofExecution20261113.OriginalTheActualDiagonalSampleChoosesEveryCommonFarGaugeWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheClassifiedFarWindowsHaveSummableActualGaugeCosts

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

open OriginalTheActualDiagonalSampleChoosesEveryCommonFarGaugeWindow
open OriginalTheClassifiedFarWindowsHaveSummableActualGaugeCosts

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChosenCoreHasUniformSummableWindowsAtBothEnds

universe u

/-- Choose the physical height before either a row or a sequence of starts.
The majorant includes one, so a vanishing gauge constant is harmless. -/
private theorem common_heights (r : ℝ) (C : Bool → ℝ) (L : ℕ → ℝ → ℝ)
    (small : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ j t, R ≤ t → L j t < δ) :
    ∃ Q : ℝ → ℝ, (∀ ξ, 0 < ξ → r ≤ Q ξ) ∧
      ∀ ξ, 0 < ξ → ∀ j t, Q ξ ≤ t → ∀ e : Bool,
        2 * L j t < ξ ∧ (2 * C e)^2 * (2 * L j t) < ξ := by
  classical
  let D := max 1 (max ((2 * C false)^2) ((2 * C true)^2))
  have hD : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have bound (e : Bool) : (2 * C e)^2 ≤ D := by
    cases e
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have cutoff (ξ : ℝ) : ∃ R : ℝ, r ≤ R ∧
      (0 < ξ → ∀ j t, R ≤ t → ∀ e : Bool,
        2 * L j t < ξ ∧ (2 * C e)^2 * (2 * L j t) < ξ) := by
    by_cases hξ : 0 < ξ
    · have hd : 0 < ξ / D := div_pos hξ hDpos
      obtain ⟨A, ha⟩ := small ((ξ / D) / 2) (half_pos hd)
      refine ⟨max r A, le_max_left _ _, ?_⟩
      intro _ j t ht e
      have h := ha j t ((le_max_right _ _).trans ht)
      have hlt : 2 * L j t < ξ / D := by linarith only [h]
      have heq : D * (ξ / D) = ξ := mul_div_cancel₀ _ hDpos.ne'
      constructor
      · exact hlt.trans_le (by
          calc
            ξ / D = 1 * (ξ / D) := (one_mul _).symm
            _ ≤ D * (ξ / D) := mul_le_mul_of_nonneg_right hD hd.le
            _ = ξ := heq)
      · by_cases hp : 0 < (2 * C e)^2
        · calc
            _ < (2 * C e)^2 * (ξ / D) := mul_lt_mul_of_pos_left hlt hp
            _ ≤ D * (ξ / D) := mul_le_mul_of_nonneg_right (bound e) hd.le
            _ = ξ := heq
        · rw [le_antisymm (not_lt.mp hp) (sq_nonneg _), zero_mul]
          exact hξ
    · exact ⟨r, le_rfl, fun h => (hξ h).elim⟩
  choose Q hQ using cutoff
  exact ⟨Q, fun ξ _ => (hQ ξ).1, fun ξ => (hQ ξ).2⟩

/-- A single strictly increasing core choice works at every energy scale.
The restriction is fixed before the starts, and the height function Q
controls all suffixes of the very same two sequences of representatives. -/
theorem one_chosen_core_has_uniform_summable_windows_at_both_ends :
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
        ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
        let density := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
          ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
        let h := fun q : NativeP S => actualCompletedHeight d q.val
        let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, density (H j) q ∂S.measure
        Tendsto δ atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
        (∀ e, 0 ≤ C e) → (∀ e, 0 < ε e) →
        let Restriction := fun j n =>
          EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n))
        ∀ (Z : ∀ j n, Restriction j n → Prop)
          (Good : ∀ j n, Restriction j n → ∀ e : Bool, ∀ t : ℝ, 1 < t →
            Lp Triples 2 (endBaseVolume K ν e) → Prop),
        (∀ j n, ∃ R₁ : Restriction j n,
          Z j n R₁ ∧
          let ρ := fun e (q : ℝ × EndBase K e) =>
            density (F j n) (c e (endTimeCylinder K e q)).val
          let β := fun e (q : ℝ × EndBase K e) =>
            if ht : 1 < q.1 then
              formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                formRows ν (B e).val q.2
            else 0
          let μ := patchedConeMeasure K (ν : ℝ)
          let rows := fun e (t : ℝ) (ht : 1 < t)
              (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
            fun y => formRows ν (R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
              formRows ν A₀.val y
          let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
            ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
              MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
              MemLp (fun y => formRows ν A₀.val y - formRows ν (B e).val y) 2
                (endBaseVolume K ν e) ∧
              (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2 ∧
              (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                (fun A₁ => ∃ g : Gauge unknotRepresentative, act g (B false).val = A₁.val)
                (fun A₁ => ∃ (J : FlatConnection K) (g : Gauge K),
                  (J = B true ∨ J = F₀) ∧ act g J.val = A₁.val) e A₀)
          let G := Good j n R₁
          (∀ e t ht U, G e t ht U → ‖U‖ < ε e → Classified e t ht U) ∧
          (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
            let Dw := fun e (z : ℝ) =>
              ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
            ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, G e t ht U ∧
              ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
                ∫ z in Ioc s (s+1), Dw false z + Dw true z) ∧
          (∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ s ≥ r₀,
            ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
              MemLp (rows true t ht R) 2 μ ∧
              ‖U‖^2 + (∫ y, ‖β true (t,y)‖^2 ∂μ) < δ)) →
        ∃ (k : ℕ → ℕ) (raw : S.Configuration → PhysicalBodyRead S),
          let sample := fun j => actualCoreOf S (a j (k j))
          let f := fun j => F j (k j)
          let err := fun j => ∫ q, |density (f j) q - density (H j) q| ∂S.measure
          StrictMono k ∧ Continuous raw ∧
          (∀ y U, sameNativeWeakCurvature S y U →
            (fun q => raw y q) =ᵐ[S.measure] readOriginalFullCurvature S U) ∧
          (∀ P : ℕ → ℕ → Prop, (∀ j n, P j n) → ∀ j, P j (k j)) ∧
          (∀ P : ℕ → ℕ → Prop, (∀ᶠ j in atTop, ∀ n ≥ j, P j n) →
            ∀ᶠ j in atTop, P j (k j)) ∧
          (∀ j,
            fullCoreRows S «Π₀» V path γ ε C M L B₁ Ω b
              (a j (k j)) (z j (k j)) (f j) (W j (k j)) ∧
            (∃ A : ASDConfiguration.SmoothSU2Connection S.bundle,
              sameNativeSmoothPrototype S (a j (k j)) A (f j)) ∧
            sameNativeWeakCurvature S (sample j) (f j) ∧
            ((fun q => raw (sample j) q) =ᵐ[S.measure] readOriginalFullCurvature S (f j)) ∧
            ((fun q => raw (y₀ j) q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            Integrable (density (H j)) S.measure ∧ Integrable (density (f j)) S.measure ∧
            dist (sample j) (y₀ j) < δ j ∧ dist (raw (sample j)) (raw (y₀ j)) < δ j ∧
            err j < δ j ∧
            ∀ D : Set (NativeP S),
              |(∫ q in D, density (f j) q ∂S.measure) -
                (∫ q in D, density (H j) q ∂S.measure)| < δ j) ∧
          (
            Tendsto (fun j => dist (sample j) (y₀ j)) atTop (𝓝 0) ∧
            Tendsto (fun j => dist (raw (sample j)) (raw (y₀ j))) atTop (𝓝 0) ∧
            Tendsto err atTop (𝓝 0) ∧
            ∀ D : ℕ → Set (NativeP S),
              Tendsto (fun j => |(∫ q in D j, density (f j) q ∂S.measure) -
                (∫ q in D j, density (H j) q ∂S.measure)|) atTop (𝓝 0)) ∧
          (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
            (∫ q in {q | t ≤ h q}, density (f j) q ∂S.measure) < η ∧
            ∀ D : Set (NativeP S), D ⊆ {q | t ≤ h q} →
              (∫⁻ q in D, (ENNReal.ofReal ‖readOriginalFullCurvature S (f j) q‖)^2
                ∂S.measure) < ENNReal.ofReal η) ∧
          ∃ E₀ : ℝ, 0 < E₀ ∧
          ∀ E : ℝ, 0 < E → E < E₀ →
          ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
          ∃ r : ℝ, 2 ≤ r ∧
          ∃ Q : ℝ → ℝ, (∀ ξ, 0 < ξ → r ≤ Q ξ) ∧
          ∀ j, ∃ R₁ : Restriction j (k j), Z j (k j) R₁ ∧
          let f₀ := density (f j)
          let L₀ := ∫ q in {q : P | r ≤ h q}, f₀ q ∂S.measure
          let ρ := fun e (x : ℝ × EndBase K e) => f₀ (c e (endTimeCylinder K e x)).val
          let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
          let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
          let μ := patchedConeMeasure K (ν : ℝ)
          let rows := fun e (t : ℝ) (ht : 1 < t)
              (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
            fun y => formRows ν (R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
              formRows ν A₀.val y
          let Cost := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e))
              (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
            MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
            (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2
          let Label := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
              (A₀ J : FlatConnection K) (g : Gauge K) =>
            Cost true t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
          let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
            ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
              MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
              MemLp (fun y => formRows ν A₀.val y - formRows ν (B e).val y) 2
                (endBaseVolume K ν e) ∧
              (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2 ∧
              (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                (fun A₁ => ∃ g : Gauge unknotRepresentative, act g (B false).val = A₁.val)
                (fun A₁ => ∃ (J : FlatConnection K) (g : Gauge K),
                  (J = B true ∨ J = F₀) ∧ act g J.val = A₁.val) e A₀)
          let G := Good j (k j) R₁
          ∀ s : ℕ → ℝ, r ≤ s 0 → (∀ i, s i + 1 ≤ s (i+1)) →
          ∃ (t : ℕ → ℝ) (ht : ∀ i, 1 < t i)
            (U : ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
            (A₀ : ℕ → ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
            (g : ℕ → ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
            (a' : ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
            (∀ i, t i ∈ Ioc (s i) (s i+1) ∧
              (∀ e, G e (t i) (ht i) (U i e) ∧ ‖U i e‖ < ε e ∧
                Classified e (t i) (ht i) (U i e) ∧
                ‖U i e‖^2 ≤ cost (s i) ∧ ‖U i e‖^2 ≤ η) ∧
              (∀ e, act (g i e) (B e).val = (A₀ i e).val ∧
                Cost e (t i) (ht i) (U i e) (A₀ i e) ∧
                MemLp (fun y => formRows ν (A₀ i e).val y - formRows ν (B e).val y) 2
                  (endBaseVolume K ν e) ∧
                (∀ᵐ y ∂endBaseVolume K ν e, a' i e y = rows e (t i) (ht i) (A₀ i e) y) ∧
                ‖a' i e‖^2 = (∫ y, ‖rows e (t i) (ht i) (A₀ i e) y‖^2 ∂endBaseVolume K ν e) ∧
                ‖a' i e‖ ≤ 2 * C e * ‖U i e‖ ∧
                ‖a' i e‖^2 ≤ (2 * C e)^2 * ‖U i e‖^2) ∧
              (∃ J, Label (t i) (ht i) (U i true) (A₀ i true) J (g i true) ∧ J = R ∧
                act (g i true) R.val = (A₀ i true).val) ∧
              ‖a' i true‖ ≤ Real.sqrt E) ∧
            ∀ e : Bool,
              Summable (fun i => ‖U i e‖^2) ∧
              (∑' i, ‖U i e‖^2) ≤ 2 * L₀ ∧
              Summable (fun i => ‖a' i e‖^2) ∧
              (∑' i, ‖a' i e‖^2) ≤ (2 * C e)^2 * (2 * L₀) ∧
              ∀ n : ℕ,
                let Lₙ := ∫ q in {q : P | s n ≤ actualCompletedHeight d q.val}, f₀ q ∂S.measure
                Summable (fun i => ‖U (n+i) e‖^2) ∧
                (∑' i, ‖U (n+i) e‖^2) ≤ 2 * Lₙ ∧
                Summable (fun i => ‖a' (n+i) e‖^2) ∧
                (∑' i, ‖a' (n+i) e‖^2) ≤ (2 * C e)^2 * (2 * Lₙ) ∧
                ∀ ξ : ℝ, 0 < ξ → Q ξ ≤ s n →
                  (∑' i, ‖U (n+i) e‖^2) < ξ ∧
                  (∑' i, ‖a' (n+i) e‖^2) < ξ := by
  classical
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro c hc B hB hNormal hFlat hFrames «Π₀» V path γ ε C M L B₁ Ω b
    y₀ a z F W H htrace hH δ hδ density h T htδ ht hC hε
    Restriction Z Good hinputs
  obtain ⟨k, raw, hk, hraw, hread, hkeep, hevent, hrows, hlim, htight, _⟩ :=
    the_actual_diagonal_sample_chooses_every_common_far_gauge_window
      m hm x hx ν ell hν hell R F₀ hR hF S hG c hc B hB hNormal hFlat hFrames
      «Π₀» V path γ ε C M L B₁ Ω b y₀ a z F W H htrace hH δ hδ htδ ht hC hε
      Z Good hinputs
  obtain ⟨E₀, hE₀, common⟩ :=
    the_classified_far_windows_have_summable_actual_gauge_costs
      m hm x hx ν ell hν hell R F₀ hR hF S hG c hc
  refine ⟨k, raw, hk, hraw, hread, hkeep, hevent, hrows, hlim, htight, E₀, hE₀, ?_⟩
  intro E hE hlt
  obtain ⟨η, hη, hηE, hbudget, ζ, hζ, readWindow⟩ := common E hE hlt C hC ε hε
  obtain ⟨r, hr, hsmall⟩ := htight ζ hζ
  let mass := fun (j : ℕ) (t : ℝ) =>
    ∫ q in {q : P | t ≤ h q}, density (F j (k j)) q ∂S.measure
  have hmass (δ₀ : ℝ) (hd : 0 < δ₀) :
      ∃ A : ℝ, ∀ j t, A ≤ t → mass j t < δ₀ := by
    obtain ⟨A, _, hA⟩ := htight δ₀ hd
    exact ⟨A, fun j t ht => (hA j t ht).1⟩
  obtain ⟨Q, hQ, hcut⟩ := common_heights r C mass hmass
  refine ⟨η, hη, hηE, hbudget, r, hr, Q, hQ, ?_⟩
  intro j
  obtain ⟨R₁, hZ, hclass, hselect, hlate⟩ := hinputs j (k j)
  obtain ⟨_, ⟨A, hproto⟩, _, _, _, _, hi, _⟩ := hrows j
  have htail := (hsmall j r le_rfl).1
  obtain ⟨_, _, _, compare⟩ :=
    readWindow (a j (k j)) A (F j (k j)) hproto R₁ r hr hi htail
  obtain ⟨_, windows⟩ := compare B hB (Good j (k j) R₁) hclass hselect hlate
  refine ⟨R₁, hZ, ?_⟩
  intro f₀ L₀ ρ D cost μ rows Cost Label Classified G s hs hstep
  obtain ⟨t, ht₁, U, A₀, g, a', hdata, hseries⟩ := windows s hs hstep
  refine ⟨t, ht₁, U, A₀, g, a', hdata, ?_⟩
  intro e
  obtain ⟨hu, hbu, ha, hba, suffix⟩ := hseries e
  refine ⟨hu, hbu, ha, hba, ?_⟩
  intro n Lₙ
  obtain ⟨huₙ, hbuₙ, haₙ, hbaₙ⟩ := suffix n
  refine ⟨huₙ, hbuₙ, haₙ, hbaₙ, ?_⟩
  intro ξ hξ hn
  obtain ⟨hU, ha'⟩ := hcut ξ hξ j (s n) hn e
  exact ⟨hbuₙ.trans_lt hU, hbaₙ.trans_lt ha'⟩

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
        ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
        let density := fun (U : ASDClosedGraph.TwoForm S.bundle) q =>
          ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
        let h := fun q : NativeP S => actualCompletedHeight d q.val
        let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, density (H j) q ∂S.measure
        Tendsto δ atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) →
        (∀ e, 0 ≤ C e) → (∀ e, 0 < ε e) →
        let Restriction := fun j n =>
          EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n))
        ∀ (Z : ∀ j n, Restriction j n → Prop)
          (Good : ∀ j n, Restriction j n → ∀ e : Bool, ∀ t : ℝ, 1 < t →
            Lp Triples 2 (endBaseVolume K ν e) → Prop),
        (∀ j n, ∃ R₁ : Restriction j n,
          Z j n R₁ ∧
          let ρ := fun e (q : ℝ × EndBase K e) =>
            density (F j n) (c e (endTimeCylinder K e q)).val
          let β := fun e (q : ℝ × EndBase K e) =>
            if ht : 1 < q.1 then
              formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                formRows ν (B e).val q.2
            else 0
          let μ := patchedConeMeasure K (ν : ℝ)
          let rows := fun e (t : ℝ) (ht : 1 < t)
              (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
            fun y => formRows ν (R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
              formRows ν A₀.val y
          let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
            ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
              MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
              MemLp (fun y => formRows ν A₀.val y - formRows ν (B e).val y) 2
                (endBaseVolume K ν e) ∧
              (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2 ∧
              (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                (fun A₁ => ∃ g : Gauge unknotRepresentative, act g (B false).val = A₁.val)
                (fun A₁ => ∃ (J : FlatConnection K) (g : Gauge K),
                  (J = B true ∨ J = F₀) ∧ act g J.val = A₁.val) e A₀)
          let G := Good j n R₁
          (∀ e t ht U, G e t ht U → ‖U‖ < ε e → Classified e t ht U) ∧
          (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
            let Dw := fun e (z : ℝ) =>
              ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
            ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, G e t ht U ∧
              ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
                ∫ z in Ioc s (s+1), Dw false z + Dw true z) ∧
          (∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ s ≥ r₀,
            ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
              MemLp (rows true t ht R) 2 μ ∧
              ‖U‖^2 + (∫ y, ‖β true (t,y)‖^2 ∂μ) < δ)) →
        ∃ (k : ℕ → ℕ) (raw : S.Configuration → PhysicalBodyRead S),
          let sample := fun j => actualCoreOf S (a j (k j))
          let f := fun j => F j (k j)
          let err := fun j => ∫ q, |density (f j) q - density (H j) q| ∂S.measure
          StrictMono k ∧ Continuous raw ∧
          (∀ y U, sameNativeWeakCurvature S y U →
            (fun q => raw y q) =ᵐ[S.measure] readOriginalFullCurvature S U) ∧
          (∀ P : ℕ → ℕ → Prop, (∀ j n, P j n) → ∀ j, P j (k j)) ∧
          (∀ P : ℕ → ℕ → Prop, (∀ᶠ j in atTop, ∀ n ≥ j, P j n) →
            ∀ᶠ j in atTop, P j (k j)) ∧
          (∀ j,
            fullCoreRows S «Π₀» V path γ ε C M L B₁ Ω b
              (a j (k j)) (z j (k j)) (f j) (W j (k j)) ∧
            (∃ A : ASDConfiguration.SmoothSU2Connection S.bundle,
              sameNativeSmoothPrototype S (a j (k j)) A (f j)) ∧
            sameNativeWeakCurvature S (sample j) (f j) ∧
            ((fun q => raw (sample j) q) =ᵐ[S.measure] readOriginalFullCurvature S (f j)) ∧
            ((fun q => raw (y₀ j) q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            Integrable (density (H j)) S.measure ∧ Integrable (density (f j)) S.measure ∧
            dist (sample j) (y₀ j) < δ j ∧ dist (raw (sample j)) (raw (y₀ j)) < δ j ∧
            err j < δ j ∧
            ∀ D : Set (NativeP S),
              |(∫ q in D, density (f j) q ∂S.measure) -
                (∫ q in D, density (H j) q ∂S.measure)| < δ j) ∧
          (
            Tendsto (fun j => dist (sample j) (y₀ j)) atTop (𝓝 0) ∧
            Tendsto (fun j => dist (raw (sample j)) (raw (y₀ j))) atTop (𝓝 0) ∧
            Tendsto err atTop (𝓝 0) ∧
            ∀ D : ℕ → Set (NativeP S),
              Tendsto (fun j => |(∫ q in D j, density (f j) q ∂S.measure) -
                (∫ q in D j, density (H j) q ∂S.measure)|) atTop (𝓝 0)) ∧
          (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
            (∫ q in {q | t ≤ h q}, density (f j) q ∂S.measure) < η ∧
            ∀ D : Set (NativeP S), D ⊆ {q | t ≤ h q} →
              (∫⁻ q in D, (ENNReal.ofReal ‖readOriginalFullCurvature S (f j) q‖)^2
                ∂S.measure) < ENNReal.ofReal η) ∧
          ∃ E₀ : ℝ, 0 < E₀ ∧
          ∀ E : ℝ, 0 < E → E < E₀ →
          ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
          ∃ r : ℝ, 2 ≤ r ∧
          ∃ Q : ℝ → ℝ, (∀ ξ, 0 < ξ → r ≤ Q ξ) ∧
          ∀ j, ∃ R₁ : Restriction j (k j), Z j (k j) R₁ ∧
          let f₀ := density (f j)
          let L₀ := ∫ q in {q : P | r ≤ h q}, f₀ q ∂S.measure
          let ρ := fun e (x : ℝ × EndBase K e) => f₀ (c e (endTimeCylinder K e x)).val
          let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
          let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
          let μ := patchedConeMeasure K (ν : ℝ)
          let rows := fun e (t : ℝ) (ht : 1 < t)
              (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
            fun y => formRows ν (R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
              formRows ν A₀.val y
          let Cost := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e))
              (A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e)) =>
            MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
            (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2
          let Label := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
              (A₀ J : FlatConnection K) (g : Gauge K) =>
            Cost true t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
          let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
            ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
              MemLp (rows e t ht A₀) 2 (endBaseVolume K ν e) ∧
              MemLp (fun y => formRows ν A₀.val y - formRows ν (B e).val y) 2
                (endBaseVolume K ν e) ∧
              (∫ y, ‖rows e t ht A₀ y‖^2 ∂endBaseVolume K ν e) ≤ (2 * C e)^2 * ‖U‖^2 ∧
              (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                (fun A₁ => ∃ g : Gauge unknotRepresentative, act g (B false).val = A₁.val)
                (fun A₁ => ∃ (J : FlatConnection K) (g : Gauge K),
                  (J = B true ∨ J = F₀) ∧ act g J.val = A₁.val) e A₀)
          let G := Good j (k j) R₁
          ∀ s : ℕ → ℝ, r ≤ s 0 → (∀ i, s i + 1 ≤ s (i+1)) →
          ∃ (t : ℕ → ℝ) (ht : ∀ i, 1 < t i)
            (U : ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
            (A₀ : ℕ → ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
            (g : ℕ → ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
            (a' : ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
            (∀ i, t i ∈ Ioc (s i) (s i+1) ∧
              (∀ e, G e (t i) (ht i) (U i e) ∧ ‖U i e‖ < ε e ∧
                Classified e (t i) (ht i) (U i e) ∧
                ‖U i e‖^2 ≤ cost (s i) ∧ ‖U i e‖^2 ≤ η) ∧
              (∀ e, act (g i e) (B e).val = (A₀ i e).val ∧
                Cost e (t i) (ht i) (U i e) (A₀ i e) ∧
                MemLp (fun y => formRows ν (A₀ i e).val y - formRows ν (B e).val y) 2
                  (endBaseVolume K ν e) ∧
                (∀ᵐ y ∂endBaseVolume K ν e, a' i e y = rows e (t i) (ht i) (A₀ i e) y) ∧
                ‖a' i e‖^2 = (∫ y, ‖rows e (t i) (ht i) (A₀ i e) y‖^2 ∂endBaseVolume K ν e) ∧
                ‖a' i e‖ ≤ 2 * C e * ‖U i e‖ ∧
                ‖a' i e‖^2 ≤ (2 * C e)^2 * ‖U i e‖^2) ∧
              (∃ J, Label (t i) (ht i) (U i true) (A₀ i true) J (g i true) ∧ J = R ∧
                act (g i true) R.val = (A₀ i true).val) ∧
              ‖a' i true‖ ≤ Real.sqrt E) ∧
            ∀ e : Bool,
              Summable (fun i => ‖U i e‖^2) ∧
              (∑' i, ‖U i e‖^2) ≤ 2 * L₀ ∧
              Summable (fun i => ‖a' i e‖^2) ∧
              (∑' i, ‖a' i e‖^2) ≤ (2 * C e)^2 * (2 * L₀) ∧
              ∀ n : ℕ,
                let Lₙ := ∫ q in {q : P | s n ≤ actualCompletedHeight d q.val}, f₀ q ∂S.measure
                Summable (fun i => ‖U (n+i) e‖^2) ∧
                (∑' i, ‖U (n+i) e‖^2) ≤ 2 * Lₙ ∧
                Summable (fun i => ‖a' (n+i) e‖^2) ∧
                (∑' i, ‖a' (n+i) e‖^2) ≤ (2 * C e)^2 * (2 * Lₙ) ∧
                ∀ ξ : ℝ, 0 < ξ → Q ξ ≤ s n →
                  (∑' i, ‖U (n+i) e‖^2) < ξ ∧
                  (∑' i, ‖a' (n+i) e‖^2) < ξ := one_chosen_core_has_uniform_summable_windows_at_both_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneChosenCoreHasUniformSummableWindowsAtBothEnds
