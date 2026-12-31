import KnotHolonomy.ProofExecution20261113.OriginalTheActualZeroTraceControlsAllFarSignedTails

noncomputable section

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
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000
set_option linter.style.haveILetI false

set_option maxHeartbeats 5200000

open OriginalTheActualZeroTraceControlsAllFarSignedTails

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFarBandHasItsTwoActualLimitsAndOneError

universe u

/-- Both endpoints refer to the same band of the same sequence. The
eventual index also controls every later cutoff by the same slot error. -/
theorem the_same_far_band_has_its_two_actual_limits_and_one_error :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          ∀ H, sameNativeWeakCurvature S x H →
            let h := fun q : NativeP S => actualCompletedHeight disk q.val
            let A := fun G q => ‖readOriginalFullCurvature S G q‖^2 / (2 : ℝ)
            let T := fun G (t : ℝ) => ∫ q in {q | t ≤ h q}, A G q ∂S.measure
            let Q := fun G (t : ℝ) => 4 * Real.pi^2 *
              (∫ q in {q | t ≤ h q},
                ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric G q ∂S.measure)
            let P₀ := fun n => ‖(y n).val.ofLp 0‖^2
            ∀ r : ℝ, 3 ≤ r → ∀ θ : ℝ, 0 < θ → T H r < θ →
              Tendsto P₀ atTop (𝓝 0) ∧
              Tendsto (fun n => T (F n) r) atTop (𝓝 (T H r)) ∧
              Tendsto (fun n => T (F n) (r + 1)) atTop (𝓝 (T H (r + 1))) ∧
              ∀ᶠ n in atTop, AntitoneOn (T (F n)) (Ici r) ∧
                (∀ s ≥ r, 0 ≤ T (F n) s ∧ Q (F n) s ≤ T (F n) s ∧
                  T (F n) s ≤ Q (F n) s + P₀ n) ∧
                0 ≤ P₀ n ∧ P₀ n < θ ∧ T (F n) r < θ := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hNormal hFlat hFrames X value further D Ω htable
    P V hc hf γ ε C M L B b x a y F W path htrace H hH h A T Q P₀ r hr θ hθ hsmall
  obtain ⟨hP, hT, hrows⟩ :=
    the_actual_zero_trace_controls_all_far_signed_tails
      S hν hG hNormal hFlat hFrames X value further D Ω htable
      P V hc hf γ ε C M L B b x a y F W htrace H hH
  refine ⟨hP, hT r, hT (r + 1), ?_⟩
  have herror : ∀ᶠ n in atTop, P₀ n < θ := hP.eventually (gt_mem_nhds hθ)
  have hleft : ∀ᶠ n in atTop, T (F n) r < θ :=
    (hT r).eventually (gt_mem_nhds hsmall)
  filter_upwards [herror, hleft] with n hn hnr
  obtain ⟨hanti, hnonneg, hcharge⟩ := hrows n
  exact ⟨hanti.antitoneOn (Ici r), fun s hs => hcharge s (hr.trans hs), hnonneg, hn, hnr⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          ∀ H, sameNativeWeakCurvature S x H →
            let h := fun q : NativeP S => actualCompletedHeight disk q.val
            let A := fun G q => ‖readOriginalFullCurvature S G q‖^2 / (2 : ℝ)
            let T := fun G (t : ℝ) => ∫ q in {q | t ≤ h q}, A G q ∂S.measure
            let Q := fun G (t : ℝ) => 4 * Real.pi^2 *
              (∫ q in {q | t ≤ h q},
                ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric G q ∂S.measure)
            let P₀ := fun n => ‖(y n).val.ofLp 0‖^2
            ∀ r : ℝ, 3 ≤ r → ∀ θ : ℝ, 0 < θ → T H r < θ →
              Tendsto P₀ atTop (𝓝 0) ∧
              Tendsto (fun n => T (F n) r) atTop (𝓝 (T H r)) ∧
              Tendsto (fun n => T (F n) (r + 1)) atTop (𝓝 (T H (r + 1))) ∧
              ∀ᶠ n in atTop, AntitoneOn (T (F n)) (Ici r) ∧
                (∀ s ≥ r, 0 ≤ T (F n) s ∧ Q (F n) s ≤ T (F n) s ∧
                  T (F n) s ≤ Q (F n) s + P₀ n) ∧
                0 ≤ P₀ n ∧ P₀ n < θ ∧ T (F n) r < θ := the_same_far_band_has_its_two_actual_limits_and_one_error.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFarBandHasItsTwoActualLimitsAndOneError
