import KnotHolonomy.ProofExecution20261113.OriginalOneChosenCoreHasUniformSummableWindowsAtBothEnds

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLateUnitSlabHasUniformlyTightActualGaugeRows

universe u

private theorem first_square (u : ℕ → ℝ) (hu : 0 ≤ u 0)
    (hs : Summable (fun i => u i ^ 2)) {ξ : ℝ} (hξ : 0 < ξ)
    (ht : (∑' i, u i ^ 2) < ξ ^ 2) : u 0 < ξ := by
  have hsum := hs.sum_le_tsum ({0} : Finset ℕ) (fun i _ => sq_nonneg (u i))
  have hle : u 0 ^ 2 ≤ (∑' i, u i ^ 2) := by
    simpa only [Finset.sum_singleton] using hsum
  exact (sq_lt_sq₀ hu hξ.le).mp (hle.trans_lt ht)

/-- Choose all actual data on the unit slabs once. Both the square tails
and their initial norms become small uniformly in the row and the end. -/
theorem every_late_unit_slab_has_uniformly_tight_actual_gauge_rows :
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
          let s := fun i : ℕ => r + (i : ℝ)
          ∃ (R₁ : ∀ j, Restriction j (k j))
            (t : ℕ → ℕ → ℝ) (ht : ∀ j i, 1 < t j i)
            (U : ℕ → ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
            (A₀ : ℕ → ℕ → ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
            (g : ℕ → ℕ → ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
            (a' : ℕ → ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
            (∀ j, Z j (k j) (R₁ j) ∧
              let R₁ := R₁ j
              let t := t j
              let ht := ht j
              let U := U j
              let A₀ := A₀ j
              let g := g j
              let a' := a' j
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
                    (∑' i, ‖a' (n+i) e‖^2) < ξ) ∧
            ∀ ξ : ℝ, 0 < ξ → ∃ n : ℕ, ∀ j m : ℕ, n ≤ m → ∀ e : Bool,
              (∑' i, ‖U j (m+i) e‖^2) < ξ ∧
              (∑' i, ‖a' j (m+i) e‖^2) < ξ ∧
              ‖U j m e‖ < ξ ∧ ‖a' j m e‖ < ξ := by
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
  obtain ⟨k, raw, hk, hraw, hread, hkeep, hevent, hrows, hlim, htight, E₀, hE₀, common⟩ :=
    one_chosen_core_has_uniform_summable_windows_at_both_ends
      m hm x hx ν ell hν hell R F₀ hR hF S hG c hc B hB hNormal hFlat hFrames
      «Π₀» V path γ ε C M L B₁ Ω b y₀ a z F W H htrace hH δ hδ htδ ht hC hε
      Z Good hinputs
  refine ⟨k, raw, hk, hraw, hread, hkeep, hevent, hrows, hlim, htight, E₀, hE₀, ?_⟩
  intro E hE hlt
  obtain ⟨η, hη, hηE, hbudget, r, hr, Q, hQ, hwin⟩ := common E hE hlt
  refine ⟨η, hη, hηE, hbudget, r, hr, Q, hQ, ?_⟩
  intro s
  have hs : r ≤ s 0 := by simp [s]
  have hstep (i : ℕ) : s i + 1 ≤ s (i+1) := by
    simp [s, Nat.cast_add, add_assoc]
  choose R₁ hR₁ using hwin
  choose t ht₁ U A₀ g a' hdata using fun j => (hR₁ j).2 s hs hstep
  refine ⟨R₁, t, ht₁, U, A₀, g, a', fun j => ⟨(hR₁ j).1, hdata j⟩, ?_⟩
  intro ξ hξ
  let δ₀ := min ξ (ξ ^ 2)
  have hd : 0 < δ₀ := lt_min hξ (pow_pos hξ 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (Q δ₀ - r)
  refine ⟨n, ?_⟩
  intro j l hl e
  have habove : Q δ₀ ≤ s l := by
    have hcast : (n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    change Q δ₀ ≤ r + (l : ℝ)
    linarith only [hn, hcast]
  obtain ⟨_, _, _, _, suffix⟩ := (hdata j).2 e
  obtain ⟨hu, _, ha, _, small⟩ := suffix l
  obtain ⟨htu, hta⟩ := small δ₀ hd habove
  have h₁ : δ₀ ≤ ξ := min_le_left _ _
  have h₂ : δ₀ ≤ ξ ^ 2 := min_le_right _ _
  refine ⟨htu.trans_le h₁, hta.trans_le h₁, ?_, ?_⟩
  · exact first_square (fun i => ‖U j (l+i) e‖) (norm_nonneg _) hu hξ (htu.trans_le h₂)
  · exact first_square (fun i => ‖a' j (l+i) e‖) (norm_nonneg _) ha hξ (hta.trans_le h₂)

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
          let s := fun i : ℕ => r + (i : ℝ)
          ∃ (R₁ : ∀ j, Restriction j (k j))
            (t : ℕ → ℕ → ℝ) (ht : ∀ j i, 1 < t j i)
            (U : ℕ → ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
            (A₀ : ℕ → ℕ → ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
            (g : ℕ → ℕ → ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
            (a' : ℕ → ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
            (∀ j, Z j (k j) (R₁ j) ∧
              let R₁ := R₁ j
              let t := t j
              let ht := ht j
              let U := U j
              let A₀ := A₀ j
              let g := g j
              let a' := a' j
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
                    (∑' i, ‖a' (n+i) e‖^2) < ξ) ∧
            ∀ ξ : ℝ, 0 < ξ → ∃ n : ℕ, ∀ j m : ℕ, n ≤ m → ∀ e : Bool,
              (∑' i, ‖U j (m+i) e‖^2) < ξ ∧
              (∑' i, ‖a' j (m+i) e‖^2) < ξ ∧
              ‖U j m e‖ < ξ ∧ ‖a' j m e‖ < ξ := every_late_unit_slab_has_uniformly_tight_actual_gauge_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLateUnitSlabHasUniformlyTightActualGaugeRows
