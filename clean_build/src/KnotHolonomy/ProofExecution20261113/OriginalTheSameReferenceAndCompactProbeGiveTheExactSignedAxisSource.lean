import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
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
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameReferenceAndCompactProbeGiveTheExactSignedAxisSource

universe u

open private actualHodgeAt_smulRight
  from KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing

/-- The factor of two cancels the normalization of the self-dual projection. -/
private theorem signedProjectionAt
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G)
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : W ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (x : W) :
    letI := G.ambientCharts
    ∀ (c : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (v : Fin 2 → TangentSpace (𝓡 4) q),
      (-2 : ℝ) • f (((1 / 2 : ℝ) •
        (c.smulRight x + ASDGeometry.hodgeAt G g q (c.smulRight x))) v) =
      -((c + ASDGeometry.hodgeAt G g q c) v) • f x := by
  let _ := G.ambientCharts
  intro c v
  rw [actualHodgeAt_smulRight G g q c x]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smulRight_apply, ← add_smul, map_smul]
  rw [smul_smul, show (-2 : ℝ) * (1 / 2) = -1 by norm_num, neg_one_smul, neg_smul]

/-- Both tangent slots use the differential of the same cover. -/
private theorem signedChartLift :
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
      let g := S.metricData.metric
      ∀ (j : ASDAdjoint.CovariantTensor E 0)
        (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
        let B := ASDClosedGraph.selfDualPart S.bundle g F
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
          (fun q => (B q).toContinuousMultilinearMap) →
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
                    C.fiberIsometry z (j q 0)) := by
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
  intro g j γ F B hB s C U
  obtain ⟨θ, hθ, hread, _⟩ := hB s
  refine ⟨fun z => (-2 : ℝ) • θ z, hθ.const_smul (-2 : ℝ), ?_⟩
  intro z q d v w
  have hpair : (fun i : Fin 2 => d (![v,w] i)) = ![d v,d w] := by
    funext i
    fin_cases i <;> rfl
  have hval : θ z.val ![v,w] =
      C.fiberIsometry z (B q (fun i => d (![v,w] i))) :=
    hread z ![v,w]
  change (-2 : ℝ) • θ z.val ![v,w] = _
  rw [hval, hpair]
  exact signedProjectionAt G g q (C.fiberIsometry z) (j q 0) (γ q) ![d v,d w]

theorem the_same_reference_and_compact_probe_give_the_exact_signed_axis_source :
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
      let g := S.metricData.metric
      0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S →
      ∀ (j : ASDAdjoint.CovariantTensor E 0)
        (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
        let H := fun q => (F q).toContinuousMultilinearMap
        (ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∨
          (CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
            ∃ L : Set P, IsCompact L ∧ ∀ q ∉ L, H q = 0)) →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 H ∧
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
                    C.fiberIsometry z (j q 0)) := by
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
  intro g hν hG hNormal hFlat hFrame j γ F H hsource
  have both : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 H := by
    rcases hsource with hcurv | ⟨hs, L, hL, hzero⟩
    · obtain ⟨Fref, _, unique, hs, ho, _⟩ :=
        OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
          S hν hG hNormal hFlat hFrame
      have heq : F = Fref := unique F hcurv
      rw [← heq] at hs ho
      exact ⟨hs, ho⟩
    · exact ⟨hs,
        OriginalASDMeasuredPRO002CompactSmoothNativeReturn.same_compact_smooth_native_tensor_is_smooth_in_the_original_orbifold_atlas
          S hν.ne' 2 H hs L hL hzero⟩
  have hprojected : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
      (fun q => (ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap) :=
    (OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hν hG F).2.2 both.2
  exact ⟨both.1, both.2, signedChartLift S j γ hprojected⟩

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
      let g := S.metricData.metric
      0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S →
      ∀ (j : ASDAdjoint.CovariantTensor E 0)
        (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
        let H := fun q => (F q).toContinuousMultilinearMap
        (ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∨
          (CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
            ∃ L : Set P, IsCompact L ∧ ∀ q ∉ L, H q = 0)) →
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 H ∧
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
                    C.fiberIsometry z (j q 0)) := the_same_reference_and_compact_probe_give_the_exact_signed_axis_source.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameReferenceAndCompactProbeGiveTheExactSignedAxisSource
