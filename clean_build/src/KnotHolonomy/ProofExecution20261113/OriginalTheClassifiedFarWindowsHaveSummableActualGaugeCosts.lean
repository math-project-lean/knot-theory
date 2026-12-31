import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoEndedEnergyBoundsEverySumOfSeparatedBands
import KnotHolonomy.ProofExecution20261113.OriginalOneWindowControlsBothEndsInTheActualReferenceOrbits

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
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy
open OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits

attribute [local instance] LieRing.ofAssociativeRing
set_option linter.style.haveILetI false

open OriginalSmallHeightTailsFixAllOutgoingClassificationsAtOnce

open OriginalTheActualTwoEndedEnergyBoundsEverySumOfSeparatedBands
open OriginalOneWindowControlsBothEndsInTheActualReferenceOrbits

namespace KnotHolonomy.ProofExecution20261113.OriginalTheClassifiedFarWindowsHaveSummableActualGaugeCosts

universe u

/-- Both comparisons take place on the same finite subset. In particular
a zero gauge constant forces a zero error, with no division by C. -/
private theorem compare_finite_squares
    {u a v : ℕ → ℝ} {C L : ℝ}
    (hu : ∀ i, u i ^ 2 ≤ v i)
    (ha : ∀ i, a i ^ 2 ≤ (2 * C)^2 * u i ^ 2)
    (hv : ∀ F : Finset ℕ, ∑ i ∈ F, v i ≤ 2 * L)
    (F : Finset ℕ) :
    (∑ i ∈ F, u i ^ 2) ≤ 2 * L ∧
      (∑ i ∈ F, a i ^ 2) ≤ (2 * C)^2 * (2 * L) := by
  have hU : (∑ i ∈ F, u i ^ 2) ≤ 2 * L :=
    (Finset.sum_le_sum (fun i _ => hu i)).trans (hv F)
  refine ⟨hU, ?_⟩
  calc
    _ ≤ ∑ i ∈ F, (2 * C)^2 * u i ^ 2 :=
      Finset.sum_le_sum fun i _ => ha i
    _ = (2 * C)^2 * ∑ i ∈ F, u i ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (sq_nonneg _)

/-- Applied once to the whole sequence and once to each shifted
sequence. The bound L is the physical integral at the respective cut. -/
private theorem compare_square_series
    {u a v : ℕ → ℝ} {C L : ℝ}
    (hu : ∀ i, u i ^ 2 ≤ v i)
    (ha : ∀ i, a i ^ 2 ≤ (2 * C)^2 * u i ^ 2)
    (hv : ∀ F : Finset ℕ, ∑ i ∈ F, v i ≤ 2 * L) :
    Summable (fun i => u i ^ 2) ∧
    (∑' i, u i ^ 2) ≤ 2 * L ∧
    Summable (fun i => a i ^ 2) ∧
    (∑' i, a i ^ 2) ≤ (2 * C)^2 * (2 * L) := by
  have bound := compare_finite_squares hu ha hv
  have hu₀ : 0 ≤ (fun i => u i ^ 2) := fun _ => sq_nonneg _
  have ha₀ : 0 ≤ (fun i => a i ^ 2) := fun _ => sq_nonneg _
  have huF := fun F => (bound F).1
  have haF := fun F => (bound F).2
  exact ⟨summable_of_sum_le hu₀ huF, Real.tsum_le_of_sum_le hu₀ huF,
    summable_of_sum_le ha₀ haF, Real.tsum_le_of_sum_le ha₀ haF⟩

/-- Gauge rows and good curvature slices on all separated windows have
square summable norms, controlled at every cut by the actual height tail. -/
theorem the_classified_far_windows_have_summable_actual_gauge_costs :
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
      ∃ E₀ : ℝ, 0 < E₀ ∧
      ∀ E : ℝ, 0 < E → E < E₀ →
      ∀ C : Bool → ℝ, (∀ e, 0 ≤ C e) →
      ∀ ε : Bool → ℝ, (∀ e, 0 < ε e) →
      ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
      ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      ∀ r : ℝ, 2 ≤ r →
      let f := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
      Integrable f S.measure →
      let H := {q : P | r ≤ actualCompletedHeight d q.val}
      let L := ∫ q in H, f q ∂S.measure
      L < ζ →
      let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
        {x | r ≤ x.2.val}
      let ρ := fun e (x : ℝ × EndBase K e) => f (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
      let energy := ∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure
      energy ≤ ENNReal.ofReal η ∧ energy ≤ ENNReal.ofReal E ∧
      (∀ s ≥ r, 0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < η) ∧
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        B true = R →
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
      ∀ Good : ∀ e : Bool, ∀ t : ℝ, 1 < t → Lp Triples 2 (endBaseVolume K ν e) → Prop,
      (∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U) →
      (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
        let Dw := fun e (z : ℝ) =>
          ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
        ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
          ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
            ∫ z in Ioc s (s+1), Dw false z + Dw true z) →
      (∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ s ≥ r₀,
        ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
          MemLp (rows true t ht R) 2 μ ∧
          ‖U‖^2 + (∫ y, ‖β true (t,y)‖^2 ∂μ) < δ) →
      (∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Label t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost true t ht U A₀) ∧
      ∀ s : ℕ → ℝ, r ≤ s 0 → (∀ i, s i + 1 ≤ s (i+1)) →
      ∃ (t : ℕ → ℝ) (ht : ∀ i, 1 < t i)
        (U : ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
        (A₀ : ℕ → ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g : ℕ → ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
        (a' : ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
        (∀ i, t i ∈ Ioc (s i) (s i+1) ∧
          (∀ e, Good e (t i) (ht i) (U i e) ∧ ‖U i e‖ < ε e ∧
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
          (∑' i, ‖U i e‖^2) ≤ 2 * L ∧
          Summable (fun i => ‖a' i e‖^2) ∧
          (∑' i, ‖a' i e‖^2) ≤ (2 * C e)^2 * (2 * L) ∧
          ∀ n : ℕ,
            let Lₙ := ∫ q in {q : P | s n ≤ actualCompletedHeight d q.val}, f q ∂S.measure
            Summable (fun i => ‖U (n+i) e‖^2) ∧
            (∑' i, ‖U (n+i) e‖^2) ≤ 2 * Lₙ ∧
            Summable (fun i => ‖a' (n+i) e‖^2) ∧
            (∑' i, ‖a' (n+i) e‖^2) ≤ (2 * C e)^2 * (2 * Lₙ) := by
  classical
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  refine fun c hc => ?_
  obtain ⟨E₀, hE₀, windows⟩ :=
    one_window_controls_both_ends_in_the_actual_reference_orbits
      m hm x hx ν ell hν hell R F₀ hR hF S hG c hc
  refine ⟨E₀, hE₀, ?_⟩
  intro E hE hlt C hC ε hε
  obtain ⟨η, hη, hηE, hbudget, ζ, hζ, hread⟩ :=
    windows E hE hlt C hC ε hε
  refine ⟨η, hη, hηE, hbudget, ζ, hζ, ?_⟩
  intro a A F hProto R₁ r hr f hf H L hL T ρ D cost energy
  obtain ⟨htail, htailE, hbands, classify⟩ := hread a A F hProto R₁ r hr hf hL
  refine ⟨htail, htailE, hbands, ?_⟩
  intro B hB β μ rows Cost Label Classified Good hclass select late
  obtain ⟨identify, single⟩ := classify B hB Good hclass select late
  refine ⟨identify, ?_⟩
  intro s hs hstep
  have mono : Monotone s := monotone_nat_of_le_succ fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (hstep i)
  have above (i : ℕ) : r ≤ s i := hs.trans (mono (Nat.zero_le i))
  -- Select all data for a single window before making the countable
  -- choice. The two ends therefore see exactly the same physical time.
  have per_window (i : ℕ) :
      ∃ (t : ℝ) (ht : 1 < t)
        (U : ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
        (A₀ : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g : ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
        (a' : ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
        t ∈ Ioc (s i) (s i+1) ∧
        (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
          ‖U e‖^2 ≤ cost (s i) ∧ ‖U e‖^2 ≤ η) ∧
        (∀ e, act (g e) (B e).val = (A₀ e).val ∧ Cost e t ht (U e) (A₀ e) ∧
          MemLp (fun y => formRows ν (A₀ e).val y - formRows ν (B e).val y) 2
            (endBaseVolume K ν e) ∧
          (∀ᵐ y ∂endBaseVolume K ν e, a' e y = rows e t ht (A₀ e) y) ∧
          ‖a' e‖^2 = (∫ y, ‖rows e t ht (A₀ e) y‖^2 ∂endBaseVolume K ν e) ∧
          ‖a' e‖ ≤ 2 * C e * ‖U e‖ ∧
          ‖a' e‖^2 ≤ (2 * C e)^2 * ‖U e‖^2) ∧
        (∃ J, Label t ht (U true) (A₀ true) J (g true) ∧ J = R ∧
          act (g true) R.val = (A₀ true).val) ∧
        ‖a' true‖ ≤ Real.sqrt E := by
    obtain ⟨t, hmem, ht, U, hU, A₀, g, a', hpair, hlabel, hout⟩ :=
      single (s i) (above i)
    refine ⟨t, ht, U, A₀, g, a', hmem, hU, ?_, hlabel, hout⟩
    intro e
    obtain ⟨hact, hcost, hdiff, hae, heq, hnorm⟩ := hpair e
    exact ⟨hact, hcost, hdiff, hae, heq, hnorm, heq.le.trans hcost.2⟩
  choose t ht U A₀ g a' hdata using per_window
  refine ⟨t, ht, U, A₀, g, a', hdata, ?_⟩
  have hf₀ : ∀ q, 0 ≤ f q := by
    intro q
    exact div_nonneg (sq_nonneg _) (by norm_num)
  obtain ⟨_, _, htransport⟩ :=
    the_actual_two_ended_energy_bounds_every_sum_of_separated_bands S c hc
  obtain ⟨_, separated⟩ := htransport f hf₀ hf r hr
  obtain ⟨hfinite, _, _, suffix⟩ := separated s hs hstep
  intro e
  have hu (i : ℕ) : ‖U i e‖^2 ≤ cost (s i) :=
    ((hdata i).2.1 e).2.2.2.1
  have ha (i : ℕ) : ‖a' i e‖^2 ≤ (2 * C e)^2 * ‖U i e‖^2 :=
    ((hdata i).2.2.1 e).2.2.2.2.2.2
  obtain ⟨hsU, hbU, hsa, hba⟩ :=
    compare_square_series (u := fun i => ‖U i e‖) (a := fun i => ‖a' i e‖)
      (v := fun i => cost (s i)) (C := C e) (L := L) hu ha hfinite
  refine ⟨hsU, hbU, hsa, hba, ?_⟩
  intro n Lₙ
  -- Restrict both already selected sequences. In particular the labels,
  -- gauges and representatives are independent of this new cut.
  exact compare_square_series
    (u := fun i => ‖U (n+i) e‖) (a := fun i => ‖a' (n+i) e‖)
    (v := fun i => cost (s (n+i))) (C := C e) (L := Lₙ)
    (fun i => hu (n+i)) (fun i => ha (n+i)) (suffix n).1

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
      ∃ E₀ : ℝ, 0 < E₀ ∧
      ∀ E : ℝ, 0 < E → E < E₀ →
      ∀ C : Bool → ℝ, (∀ e, 0 ≤ C e) →
      ∀ ε : Bool → ℝ, (∀ e, 0 < ε e) →
      ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
      ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      ∀ r : ℝ, 2 ≤ r →
      let f := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
      Integrable f S.measure →
      let H := {q : P | r ≤ actualCompletedHeight d q.val}
      let L := ∫ q in H, f q ∂S.measure
      L < ζ →
      let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
        {x | r ≤ x.2.val}
      let ρ := fun e (x : ℝ × EndBase K e) => f (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
      let energy := ∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure
      energy ≤ ENNReal.ofReal η ∧ energy ≤ ENNReal.ofReal E ∧
      (∀ s ≥ r, 0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < η) ∧
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        B true = R →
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
      ∀ Good : ∀ e : Bool, ∀ t : ℝ, 1 < t → Lp Triples 2 (endBaseVolume K ν e) → Prop,
      (∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U) →
      (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
        let Dw := fun e (z : ℝ) =>
          ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
        ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
          ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
            ∫ z in Ioc s (s+1), Dw false z + Dw true z) →
      (∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ s ≥ r₀,
        ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
          MemLp (rows true t ht R) 2 μ ∧
          ‖U‖^2 + (∫ y, ‖β true (t,y)‖^2 ∂μ) < δ) →
      (∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Label t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost true t ht U A₀) ∧
      ∀ s : ℕ → ℝ, r ≤ s 0 → (∀ i, s i + 1 ≤ s (i+1)) →
      ∃ (t : ℕ → ℝ) (ht : ∀ i, 1 < t i)
        (U : ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e))
        (A₀ : ℕ → ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e))
        (g : ℕ → ∀ e : Bool, Gauge (ASDGeometry.endKnot (K := K) e))
        (a' : ℕ → ∀ e : Bool, Lp Triples 2 (endBaseVolume K ν e)),
        (∀ i, t i ∈ Ioc (s i) (s i+1) ∧
          (∀ e, Good e (t i) (ht i) (U i e) ∧ ‖U i e‖ < ε e ∧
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
          (∑' i, ‖U i e‖^2) ≤ 2 * L ∧
          Summable (fun i => ‖a' i e‖^2) ∧
          (∑' i, ‖a' i e‖^2) ≤ (2 * C e)^2 * (2 * L) ∧
          ∀ n : ℕ,
            let Lₙ := ∫ q in {q : P | s n ≤ actualCompletedHeight d q.val}, f q ∂S.measure
            Summable (fun i => ‖U (n+i) e‖^2) ∧
            (∑' i, ‖U (n+i) e‖^2) ≤ 2 * Lₙ ∧
            Summable (fun i => ‖a' (n+i) e‖^2) ∧
            (∑' i, ‖a' (n+i) e‖^2) ≤ (2 * C e)^2 * (2 * Lₙ) := the_classified_far_windows_have_summable_actual_gauge_costs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheClassifiedFarWindowsHaveSummableActualGaugeCosts
