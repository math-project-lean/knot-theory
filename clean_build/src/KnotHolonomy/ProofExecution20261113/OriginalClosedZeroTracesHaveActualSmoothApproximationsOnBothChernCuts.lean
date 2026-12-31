import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreUsesItsLiteralOneFormInTheTwoSignedCuts
import KnotHolonomy.ProofExecution20261113.OriginalBothUncutSpatialSlicesHaveTheirActualFlatRelativeEstimate
import KnotHolonomy.ProofExecution20261113.OriginalActualNativeReadoutsHaveOneStrongPairOfCutsAndTails

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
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
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreUsesItsLiteralOneFormInTheTwoSignedCuts
open KnotHolonomy.ProofExecution20261113.OriginalBothUncutSpatialSlicesHaveTheirActualFlatRelativeEstimate
open KnotHolonomy.ProofExecution20261113.OriginalActualNativeReadoutsHaveOneStrongPairOfCutsAndTails

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTracesHaveActualSmoothApproximationsOnBothChernCuts

universe u

theorem the_original_closed_trace_has_arbitrarily_late_smooth_approximations_at_the_same_two_end_cuts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
        (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
        (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        smallSelection γ path ε C M L B →
        ∀ (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
          ∀ H : ASDClosedGraph.TwoForm S.bundle, sameNativeWeakCurvature S x H →
          let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
          let κ := fun U => ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric U
          let Q := fun U (t : ℝ) => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ U q ∂S.measure)
          ∀ᵐ t : ℝ, 2 < t → ∀ ht : 1 < t,
            ∀ (ρ : ℝ), 0 < ρ → ∀ N : ℕ,
              ∃ (n : ℕ) (Aₙ : ASDConfiguration.SmoothSU2Connection S.bundle)
                (R : EndRestrictionOutput S (coreConnection S (a n))),
              N ≤ n ∧ sameNativeSmoothPrototype S (a n) Aₙ (F n) ∧
              sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B (a n) R (F n) (W n) ∧
              let u := (a n).val.val
              let J := fun q : NativeP S => metricOrientationSign S.completion q * ∑ i : Fin 4,
                ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
                  (CovariantSobolev.metricFrame S.metricData.metric q i)) *
                    originalWeakNativeMetricTripleRead S u 0 (F n) 0 (i.succAbove 0)
                      (i.succAbove 1) (i.succAbove 2) q
              let Φ := fun t => -(4 * Real.pi^2) * (slice J false t + slice J true t)
              Q (F n) t = Φ t ∧ |Q H t - Φ t| < ρ ∧
              let E := slice (d (F n))
              ∀ e : Bool, 0 ≤ E e t ∧ E e t < slice (d H) e t + ρ ∧
                Integrable (fun y => d (F n) (pt e t y)) (endBaseVolume Knot ν e) ∧
                let A := R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
                let K := ASDGeometry.endKnot (K := Knot) e
                let μ := endBaseVolume Knot ν e
                MemLp (spatialRows ν A) 2 μ ∧
                (∫ y, ‖spatialRows ν A y‖^2 ∂μ) ≤ E e t ∧
                (E e t < (ε e)^2 →
                  ∃ A₀ : SmoothConnection K,
                  let δ := fun y => formRows ν A y - formRows ν A₀ y
                  let q := quadraticRows ν A A₀
                  let J := fun y => inner ℝ (δ y) (spatialRows ν A y - (1/3 : ℝ) • q y)
                  (∀ y, spatialRows ν A₀ y = 0) ∧
                  (∀ y, formRows ν ((V e).gradient (path e t) A₀) y = 0) ∧
                  MemLp δ 2 μ ∧ MemLp q 2 μ ∧
                  (∫ y, ‖δ y‖^2 ∂μ) ≤ (2 * C e)^2 * E e t ∧
                  (∫ y, ‖q y‖^2 ∂μ) ≤ E e t ∧
                  Integrable J μ ∧ |∫ y, J y ∂μ| ≤ (8/3 : ℝ) * C e * E e t) := by
  classical
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hM hN hFlat hFrames h c hc pt slice «Π₀» V path γ ε C M L B Ω hsel
    b x a y F W htrace H hH d κ Q
  obtain ⟨⟨z,_,hlim⟩,hStage⟩ := htrace
  have hrows (n : ℕ) :
      ∃ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (R : EndRestrictionOutput S (coreConnection S (a n))),
        sameNativeSmoothPrototype S (a n) A (F n) ∧
        sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B (a n) R (F n) (W n) := by
    obtain ⟨A,R,_,_,hA,_,hR,_⟩ := hStage n
    exact ⟨A,R,hA,hR⟩
  choose A R hrows' using hrows
  have hx : Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hlim
  have hF (n : ℕ) : sameNativeWeakCurvature S (actualCoreOf S (a n)) (F n) :=
    (hrows' n).1.2.2
  obtain ⟨k,hk,hQ,hcuts⟩ :=
    one_subsequence_reads_both_actual_end_energies_and_preserves_every_signed_tail
      S hν hG hN hFlat hFrames c hc x (fun n => actualCoreOf S (a n)) H F hx hH hF
  have hcharge := ae_all_iff.mpr (fun n =>
    (every_actual_core_reads_its_own_literal_one_form_in_the_two_signed_end_cuts
      S hν hG hM hN hFlat hFrames c hc (a n) (F n) (hF n)).2.2)
  have hflat := ae_all_iff.mpr (fun n =>
    the_actual_smooth_restrictions_on_both_sides_have_the_flat_relative_estimate_at_small_cuts
      S c hc «Π₀» V path γ ε C M L B hsel (a n) (R n) (F n) (W n) (hrows' n).2)
  filter_upwards [hcuts,hcharge,hflat] with t htCut htCharge htFlat
  intro ht₂ ht ρ hρ N
  have hclose : ∀ᶠ j in atTop, |Q H t - Q (F (k j)) t| < ρ := by
    filter_upwards [Metric.tendsto_nhds.mp (hQ t) ρ hρ] with j hj
    rw [← Real.dist_eq, dist_comm]
    exact hj
  have henergy : ∀ᶠ j in atTop, ∀ e : Bool,
      slice (d (F (k j))) e t < slice (d H) e t + ρ := by
    apply Filter.eventually_all.mpr
    intro e
    have he : Tendsto (fun j => slice (d (F (k j))) e t) atTop (𝓝 (slice (d H) e t)) :=
      (htCut ht e).2.2.2
    exact he.eventually (gt_mem_nhds (lt_add_of_pos_right _ hρ))
  obtain ⟨j,hj,hq,he⟩ :=
    ((hk.tendsto_atTop.eventually (eventually_ge_atTop N)).and (hclose.and henergy)).exists
  refine ⟨k j,A (k j),R (k j),hj,(hrows' (k j)).1,(hrows' (k j)).2,?_⟩
  intro u J Φ
  have hφ : Q (F (k j)) t = Φ t := htCharge (k j) ht₂
  refine ⟨hφ,by rw [← hφ]; exact hq,?_⟩
  intro E e
  have hi := (htCut ht e).2.1 (k j)
  refine ⟨?_,he e,hi,htFlat (k j) ht e hi⟩
  have hnonneg (q : NativeP S) : 0 ≤ d (F (k j)) q :=
    div_nonneg (sq_nonneg _) (by norm_num)
  exact integral_nonneg fun w => hnonneg (pt e t w)

end KnotHolonomy.ProofExecution20261113.OriginalClosedZeroTracesHaveActualSmoothApproximationsOnBothChernCuts
