import KnotHolonomy.ProofExecution20261113.OriginalNativeConvergencePreservesPhysicalEnergyAndAllSignedCuts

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
open OriginalNativeConvergencePreservesPhysicalEnergyAndAllSignedCuts

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualCoreSubsequencePreservesEveryMovingEnergyWindow

universe u

/-- A single row may have three unrelated rates.  Keep the thresholds
inside that row until after taking the intersection of the three tails. -/
private theorem three_row_errors {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (raw : X → Y) (hraw : Continuous raw)
    {x : X} {a : ℕ → X} {e : ℕ → ℝ} {δ : ℝ}
    (hx : Tendsto a atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0))
    (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      dist (a n) x < δ ∧ dist (raw (a n)) (raw x) < δ ∧ e n < δ := by
  have hr : Tendsto (fun n => raw (a n)) atTop (𝓝 (raw x)) :=
    (hraw.tendsto x).comp hx
  have hconn : ∀ᶠ n in atTop, dist (a n) x < δ :=
    Metric.tendsto_nhds.mp hx δ hδ
  have hread : ∀ᶠ n in atTop, dist (raw (a n)) (raw x) < δ :=
    Metric.tendsto_nhds.mp hr δ hδ
  have henergy : ∀ᶠ n in atTop, e n < δ :=
    he.eventually (gt_mem_nhds hδ)
  exact hconn.and (hread.and henergy)

/-- The extra index growth means a property valid uniformly past a fixed
column survives on the diagonal, even if finitely many columns fail. -/
private theorem choose_above_each_row (P : ℕ → ℕ → Prop)
    (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, P j (k j) := by
  choose m hm using fun j => eventually_atTop.1 (h j)
  let k : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (m 0) (fun j prev => max (prev + 1) (m (j + 1)))
  have hstep (j : ℕ) : k j < k (j+1) := by
    change k j < max (k j + 1) (m (j+1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  refine ⟨k, strictMono_nat_of_lt_succ hstep, fun j => hm j (k j) ?_⟩
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_right (k j + 1) (m (j+1))

/-- No measurability requirement is placed on the window. Both operations
use the same restricted measure, dominated by the original measure. -/
private theorem energy_on_an_arbitrary_window {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {f g : P → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (D : Set P) :
    |(∫ q in D, f q ∂μ) - (∫ q in D, g q ∂μ)| ≤ ∫ q, |f q - g q| ∂μ := by
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral (hf.sub hg).abs (Eventually.of_forall fun _ => abs_nonneg _))

/-- The window can be chosen after inspecting the selected row, so it
can depend on the entire diagonal as well as the current sample. -/
private theorem all_moving_errors_vanish {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {f g : ℕ → P → ℝ} {u v δ : ℕ → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hb : ∀ j, u j < δ j ∧ v j < δ j ∧
      (∫ q, |f j q - g j q| ∂μ) < δ j ∧
      ∀ D : Set P, |(∫ q in D, f j q ∂μ) - (∫ q in D, g j q ∂μ)| < δ j)
    (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ q, |f j q - g j q| ∂μ) atTop (𝓝 0) ∧
    ∀ D : ℕ → Set P, Tendsto (fun j =>
      |(∫ q in D j, f j q ∂μ) - (∫ q in D j, g j q ∂μ)|) atTop (𝓝 0) := by
  have squeeze_zero (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (h : ∀ j, w j < δ j) :
      Tendsto w atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hw
      (fun j => (h j).le)
  refine ⟨squeeze_zero u hu (fun j => (hb j).1),
    squeeze_zero v hv (fun j => (hb j).2.1), ?_, ?_⟩
  · exact squeeze_zero _ (fun j => integral_nonneg fun q => abs_nonneg _)
      (fun j => (hb j).2.2.1)
  · intro D
    exact squeeze_zero _ (fun j => abs_nonneg _) (fun j => (hb j).2.2.2 (D j))

theorem the_same_actual_rows_approximate_every_moving_energy_window :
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
        (Tendsto δ atTop (𝓝 0) →
          Tendsto (fun j => dist (c j) (x j)) atTop (𝓝 0) ∧
          Tendsto (fun j => dist (raw (c j)) (raw (x j))) atTop (𝓝 0) ∧
          Tendsto E atTop (𝓝 0) ∧
          ∀ D : ℕ → Set (NativeP S),
            Tendsto (fun j => |(∫ q in D j, d (f j) q ∂S.measure) -
              (∫ q in D j, d (H j) q ∂S.measure)|) atTop (𝓝 0)) := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hNormal hFlat hFrames «Π₀» V path γ ε C M L B Ω b x a z F W H htrace hH δ hδ d
  obtain ⟨raw, _, hraw, _, _, hread⟩ :=
    actual_continuous_reads S hν hG hNormal hFlat hFrames
  let X := fun (j n : ℕ) => actualCoreOf S (a j n)
  have hX (j : ℕ) : Tendsto (X j) atTop (𝓝 (x j)) := by
    obtain ⟨_, _, ht⟩ := (htrace j).1
    exact (continuous_fst.tendsto _).comp ht
  have hsmooth (j n : ℕ) :
      ∃ A : ASDConfiguration.SmoothSU2Connection S.bundle,
        sameNativeSmoothPrototype S (a j n) A (F j n) := by
    obtain ⟨A, _, _, _, hA, _⟩ := (htrace j).2 n
    exact ⟨A,hA⟩
  have hweak (j n : ℕ) : sameNativeWeakCurvature S (X j n) (F j n) := by
    obtain ⟨_, hA⟩ := hsmooth j n
    exact hA.2.2
  let error := fun j n => ∫ q, |d (F j n) q - d (H j) q| ∂S.measure
  -- The convergence result is applied to the supplied forms themselves.
  -- In particular no representative from the existential branch of
  -- actual_continuous_reads is substituted for H or F.
  have henergy (j : ℕ) :
      Integrable (d (H j)) S.measure ∧
      (∀ n, Integrable (d (F j n)) S.measure) ∧
      Tendsto (error j) atTop (𝓝 0) := by
    obtain ⟨hlim, hseq, ht, _⟩ :=
      the_actual_continuous_reads_converge_in_energy_and_on_every_fixed_signed_cut
        S hν hG hNormal hFlat hFrames (x j) (X j) (H j) (F j) (hX j) (hH j) (hweak j)
    exact ⟨hlim, hseq, ht⟩
  let good := fun j n =>
    dist (X j n) (x j) < δ j ∧
    dist (raw (X j n)) (raw (x j)) < δ j ∧ error j n < δ j
  have hgood (j : ℕ) : ∀ᶠ n in atTop, good j n := by
    exact three_row_errors raw hraw (hX j) (henergy j).2.2 (hδ j)
  obtain ⟨k, hk, hsel⟩ := choose_above_each_row good hgood
  let c := fun j => X j (k j)
  let f := fun j => F j (k j)
  -- The bound is established for all D only after fixing k.
  have bounds (j : ℕ) :
      dist (c j) (x j) < δ j ∧
      dist (raw (c j)) (raw (x j)) < δ j ∧
      error j (k j) < δ j ∧
      ∀ D : Set (NativeP S),
        |(∫ q in D, d (f j) q ∂S.measure) -
          (∫ q in D, d (H j) q ∂S.measure)| < δ j := by
    obtain ⟨hu, hv, he⟩ := hsel j
    obtain ⟨hlim, hseq, _⟩ := henergy j
    refine ⟨hu, hv, he, fun D => ?_⟩
    exact lt_of_le_of_lt (energy_on_an_arbitrary_window (hseq (k j)) hlim D) he
  refine ⟨k, raw, hk, hraw, fun y U hU => (hread y U hU).1,
    fun _ hP j => hP j (k j), ?_, ?_, ?_⟩
  · intro P hP
    filter_upwards [hP] with j hj
    exact hj (k j) (hk.id_le j)
  · intro j
    have hFj : sameNativeWeakCurvature S (c j) (f j) := hweak j (k j)
    have hFread : (fun q => raw (c j) q) =ᵐ[S.measure]
        readOriginalFullCurvature S (f j) :=
      (hread (c j) (f j) hFj).1
    have hHread : (fun q => raw (x j) q) =ᵐ[S.measure]
        readOriginalFullCurvature S (H j) :=
      (hread (x j) (H j) (hH j)).1
    exact ⟨(htrace j).2 (k j), hsmooth j (k j), hFj,
      hFread, hHread, (henergy j).1, (henergy j).2.1 (k j), bounds j⟩
  · intro ht
    exact all_moving_errors_vanish (μ := S.measure)
      (f := fun j => d (f j)) (g := fun j => d (H j))
      (u := fun j => dist (c j) (x j))
      (v := fun j => dist (raw (c j)) (raw (x j)))
      (fun _ => dist_nonneg) (fun _ => dist_nonneg) bounds ht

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
        (Tendsto δ atTop (𝓝 0) →
          Tendsto (fun j => dist (c j) (x j)) atTop (𝓝 0) ∧
          Tendsto (fun j => dist (raw (c j)) (raw (x j))) atTop (𝓝 0) ∧
          Tendsto E atTop (𝓝 0) ∧
          ∀ D : ℕ → Set (NativeP S),
            Tendsto (fun j => |(∫ q in D j, d (f j) q ∂S.measure) -
              (∫ q in D j, d (H j) q ∂S.measure)|) atTop (𝓝 0)) := the_same_actual_rows_approximate_every_moving_energy_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualCoreSubsequencePreservesEveryMovingEnergyWindow
