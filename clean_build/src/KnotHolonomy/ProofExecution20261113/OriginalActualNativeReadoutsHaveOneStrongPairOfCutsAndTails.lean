import KnotHolonomy.ProofExecution20261113.OriginalNativeConvergencePreservesPhysicalEnergyAndAllSignedCuts
import KnotHolonomy.ProofExecution20261113.OriginalBothUncutEndsReadOneCommonStrongSliceSubsequence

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
open KnotHolonomy.ProofExecution20261113.OriginalNativeConvergencePreservesPhysicalEnergyAndAllSignedCuts
open KnotHolonomy.ProofExecution20261113.OriginalBothUncutEndsReadOneCommonStrongSliceSubsequence

namespace KnotHolonomy.ProofExecution20261113.OriginalActualNativeReadoutsHaveOneStrongPairOfCutsAndTails

universe u

theorem one_subsequence_reads_both_actual_end_energies_and_preserves_every_signed_tail :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      ∀ (x : S.Configuration) (xj : ℕ → S.Configuration) (H : ASDClosedGraph.TwoForm S.bundle)
      (F : ℕ → ASDClosedGraph.TwoForm S.bundle),
      Tendsto xj atTop (𝓝 x) → sameNativeWeakCurvature S x H →
      (∀ n, sameNativeWeakCurvature S (xj n) (F n)) →
    let A := fun (F : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
    let κ := fun F => ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F
    let h := fun q : NativeP S => actualCompletedHeight disk q.val
    let Q := fun U (t : ℝ) => 4 * Real.pi^2 * (∫ q in {q | t ≤ h q}, κ U q ∂S.measure)
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ t : ℝ, Tendsto (fun n => Q (F (k n)) t) atTop (𝓝 (Q H t))) ∧
      ∀ᵐ t : ℝ, 1 < t → ∀ e : Bool,
        Integrable (fun y => A H (pt e t y)) (endBaseVolume Knot ν e) ∧
        (∀ n, Integrable (fun y => A (F n) (pt e t y)) (endBaseVolume Knot ν e)) ∧
        Tendsto (fun n => slice (fun q => |A (F (k n)) q - A H q|) e t) atTop (𝓝 0) ∧
        Tendsto (fun n => slice (A (F (k n))) e t) atTop (𝓝 (slice (A H) e t)) := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames c hc pt slice x xj H F hx hH hF A κ h Q
  obtain ⟨hA, hAj, hL, hcuts⟩ :=
    the_actual_continuous_reads_converge_in_energy_and_on_every_fixed_signed_cut
      S hν hG hN hFlat hFrames x xj H F hx hH hF
  obtain ⟨k, hk, hslices⟩ :=
    one_subsequence_reads_both_actual_uncut_ends_strongly_on_almost_every_height
      S c hc (fun n => A (F n)) (A H) hAj hA hL
  refine ⟨k, hk, ?_, hslices⟩
  intro t
  exact (hcuts {q | t ≤ h q}).comp hk.tendsto_atTop

end KnotHolonomy.ProofExecution20261113.OriginalActualNativeReadoutsHaveOneStrongPairOfCutsAndTails
