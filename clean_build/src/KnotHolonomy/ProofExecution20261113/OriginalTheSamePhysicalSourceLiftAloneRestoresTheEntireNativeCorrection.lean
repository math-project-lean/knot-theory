import KnotHolonomy.ProofExecution20261113.OriginalTheChosenTwoPhysicalRowsGiveEveryRequiredSmoothAxisGerm
import KnotHolonomy.ProofExecution20261113.OriginalOneChosenCorrectionNeedsOnlyItsSquareIntegrableAxisGerms

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

local notation "V" => Model 4

open ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalTheChosenTwoPhysicalRowsGiveEveryRequiredSmoothAxisGerm
open OriginalOneChosenCorrectionNeedsOnlyItsSquareIntegrableAxisGerms

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSourceLiftAloneRestoresTheEntireNativeCorrection

universe u

theorem the_same_physical_source_lift_alone_restores_the_entire_native_correction :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel _
      let E := S.bundle
      let J := S.adjoint
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      let μ := S.measure
      let g := S.metricData.metric
      S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let e := fun q : P => CovariantSobolev.metricFrame g q
        ∀ (j : ASDAdjoint.CovariantTensor E 0)
          (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (d : ℝ),
          (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
          (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = y q i • j q 0) →
          ∀ _q₀ : P,
          ∀ γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
            (∀ q : P,
              let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q;
              -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
                CovariantSobolev.metricFrame g q i]) = 0) →
            (∀ q : P,
              let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q
              ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
                a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
                ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
          (∀ s : Completion.Surface disk,
            let C := S.atlas.charts s
            let U := ASDGeometry.uniformizingSource G ν C.chart
            ∃ Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel,
              ContDiffOn ℝ ∞ Z U ∧
              ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
                let q := ASDAdjoint.coverPoint ν C.chart z
                let d := ASDAdjoint.coverTangent ν C.chart z
                ∀ v w : V, Z z.val ![v,w] =
                  -((γ q + ASDGeometry.hodgeAt S.completion g q (γ q)) ![d v,d w]) •
                    C.fiberIsometry z (j q 0)) →
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g hG hFrame hν T hT e j y d hnorm hTrow q₀ γ hdiag hcurl hsource
  refine one_chosen_correction_needs_only_its_square_integrable_axis_germs
    S hG hFrame hν T hT j y d hnorm hTrow q₀ ?_
  intro s
  obtain ⟨Z, hZ, hdata⟩ := hsource s
  exact the_chosen_two_physical_rows_give_every_required_smooth_axis_germ
    S hG s ⟨q₀⟩ hν T hT (fun q => j q 0) γ hdiag hcurl Z hZ hdata

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel _
      let E := S.bundle
      let J := S.adjoint
      letI := J.fiberBundle
      letI := J.vectorBundle
      letI := J.smoothBundle
      let μ := S.measure
      let g := S.metricData.metric
      S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let e := fun q : P => CovariantSobolev.metricFrame g q
        ∀ (j : ASDAdjoint.CovariantTensor E 0)
          (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (d : ℝ),
          (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
          (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = y q i • j q 0) →
          ∀ _q₀ : P,
          ∀ γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
            (∀ q : P,
              let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q;
              -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
                CovariantSobolev.metricFrame g q i]) = 0) →
            (∀ q : P,
              let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q
              ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
                a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
                ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
          (∀ s : Completion.Surface disk,
            let C := S.atlas.charts s
            let U := ASDGeometry.uniformizingSource G ν C.chart
            ∃ Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel,
              ContDiffOn ℝ ∞ Z U ∧
              ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
                let q := ASDAdjoint.coverPoint ν C.chart z
                let d := ASDAdjoint.coverTangent ν C.chart z
                ∀ v w : V, Z z.val ![v,w] =
                  -((γ q + ASDGeometry.hodgeAt S.completion g q (γ q)) ![d v,d w]) •
                    C.fiberIsometry z (j q 0)) →
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T := the_same_physical_source_lift_alone_restores_the_entire_native_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSourceLiftAloneRestoresTheEntireNativeCorrection
