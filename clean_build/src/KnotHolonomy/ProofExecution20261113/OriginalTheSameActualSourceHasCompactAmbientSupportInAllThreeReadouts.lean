import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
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

open ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSourceHasCompactAmbientSupportInAllThreeReadouts

universe u

open private boundedBody boundedBody_isCompact point_outside_boundedBody_on_long_end
  from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

/-- On the complement of the bounded body the given curvature itself vanishes.
The identification with the reference form precedes any tensor conversion. -/
private theorem referenceSupport :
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
      0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S →
      ∀ F : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F →
        let H := fun q => (F q).toContinuousMultilinearMap
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 H ∧
        ∃ K : Set (Completion.Ambient disk), IsCompact K ∧
          ∀ q : P, q.val ∉ K → F q = 0 := by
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
  intro hν hG hNormal hFlat hFrame F hcurv H
  obtain ⟨Fref, _, unique, hs, ho, hend, _⟩ :=
    OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hG hNormal hFlat hFrame
  have heq : F = Fref := unique F hcurv
  rw [← heq] at hs ho hend
  refine ⟨hs, ho, boundedBody disk, boundedBody_isCompact disk, ?_⟩
  intro q hq
  obtain ⟨side, p, ht, hEq⟩ := point_outside_boundedBody_on_long_end disk q.val hq
  have hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk) := by
    rw [hEq]
    exact q.property
  have hqp : ASDGeometry.endPoint G side p hp = q := Subtype.ext hEq
  have hzero := hend side p ht hp
  rw [hqp] at hzero
  exact hzero

/-- A compact probe lives in the open complement. Its image already supplies
the required compact set in the ambient manifold. -/
private theorem probeSupport :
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
      0 < ν →
      ∀ F : ASDClosedGraph.TwoForm E,
        let H := fun q => (F q).toContinuousMultilinearMap
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H →
        ∀ L : Set P, IsCompact L → (∀ q ∉ L, H q = 0) →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 H ∧
        ∃ K : Set (Completion.Ambient disk), IsCompact K ∧
          ∀ q : P, q.val ∉ K → F q = 0 := by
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
  intro hν F H hs L hL hz
  have ho :=
    OriginalASDMeasuredPRO002CompactSmoothNativeReturn.same_compact_smooth_native_tensor_is_smooth_in_the_original_orbifold_atlas
      S hν.ne' 2 H hs L hL hz
  refine ⟨ho, Subtype.val '' L, hL.image continuous_subtype_val, ?_⟩
  intro q hq
  have hOut : q ∉ L := fun h => hq ⟨q, h, rfl⟩
  have hzero := hz q hOut
  apply ContinuousAlternatingMap.ext
  intro v
  change H q v = 0
  rw [hzero, zero_apply]

/-- The projection is local in the two-form value. The metric and orientation
are unchanged, even when the vanishing occurs only at a single point. -/
private theorem projectionZeroAt
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G)
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    letI := G.ambientCharts
    ∀ B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W, B = 0 →
      ((1 / 2 : ℝ) • (B + ASDGeometry.hodgeAt G g q B)).toContinuousMultilinearMap = 0 := by
  let _ := G.ambientCharts
  intro B hB
  have hh : ASDGeometry.hodgeAt G g q B = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, hB,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply]
  rw [hh, hB, add_zero, smul_zero, ContinuousAlternatingMap.toContinuousMultilinearMap_zero]

/-- The axis can be cancelled precisely on the full-measure set where its
length is positive. No representative of the scalar form is replaced. -/
private theorem cancelAxisAt
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (q : ASDGeometry.Complement G)
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    letI := G.ambientCharts
    ∀ (B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (x : W) (d : ℝ),
      0 < d → ‖x‖ = d → B.smulRight x = 0 → B = 0 := by
  let _ := G.ambientCharts
  intro B x d hd hx hz
  have hne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hd : 0 < ‖x‖)
  apply ContinuousAlternatingMap.ext
  intro v
  have h : (B.smulRight x) v = 0 := by
    exact congrArg (fun A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W => A v) hz
  rw [ContinuousAlternatingMap.smulRight_apply] at h
  exact (smul_eq_zero.mp h).resolve_right hne

theorem the_same_actual_source_has_compact_ambient_support_in_all_three_readouts :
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
        let ad := ASDAdjoint.AdjointModel
        let μ := S.measure
        let V₂ := EuclideanSpace ℝ (Fin 6)
        let H₂ := Lp V₂ 2 μ
        let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
        let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
        let readZero := fun (β : Forms) (q : P) =>
          (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
            e q (ASDGeometry.pairSecond i)]) : V₂)
        ∀ (d : ℝ) (f : H₂), 0 < d →
        (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
        (⇑f =ᵐ[μ] readZero γ) →
        let SD := fun q => (ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
        CovariantSobolev.SmoothTensor ad H ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 H ∧
        CovariantSobolev.SmoothTensor ad SD ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 SD ∧
        ∃ K : Set (Completion.Ambient disk), IsCompact K ∧
          (∀ q : P, q.val ∉ K → F q = 0 ∧ H q = 0 ∧ SD q = 0) ∧
          (∀ᵐ q ∂μ, q.val ∉ K → γ q = 0 ∧ f q = 0) := by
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
  intro g hν hG hNormal hFlat hFrame j γ F H hsource ad μ V₂ H₂ Forms e readZero d f hd hj hf SD
  have hdata : CovariantSobolev.SmoothTensor ad H ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 H ∧
      ∃ K : Set (Completion.Ambient disk), IsCompact K ∧
        ∀ q : P, q.val ∉ K → F q = 0 := by
    rcases hsource with hcurv | ⟨hs, L, hL, hz⟩
    · exact referenceSupport S hν hG hNormal hFlat hFrame F hcurv
    · exact ⟨hs, probeSupport S hν F hs L hL hz⟩
  obtain ⟨hs, ho, K, hK, hz⟩ := hdata
  obtain ⟨_, hSmooth, hOrb⟩ :=
    OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hν hG F
  refine ⟨hs, ho, hSmooth hs, hOrb ho, K, hK, ?_, ?_⟩
  · intro q hq
    have hF := hz q hq
    refine ⟨hF, ?_, projectionZeroAt G g q (F q) hF⟩
    change (F q).toContinuousMultilinearMap = 0
    rw [hF, ContinuousAlternatingMap.toContinuousMultilinearMap_zero]
  · filter_upwards [hj, hf] with q hjq hfq
    intro hq
    have hγ : γ q = 0 := cancelAxisAt G q (γ q) (j q 0) d hd hjq (hz q hq)
    refine ⟨hγ, hfq.trans ?_⟩
    change (WithLp.toLp 2 (fun i : Fin 6 => γ q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂) = 0
    exact congrArg (fun B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ =>
      (WithLp.toLp 2 (fun i : Fin 6 => B ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)) hγ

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
        let ad := ASDAdjoint.AdjointModel
        let μ := S.measure
        let V₂ := EuclideanSpace ℝ (Fin 6)
        let H₂ := Lp V₂ 2 μ
        let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
        let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
        let readZero := fun (β : Forms) (q : P) =>
          (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
            e q (ASDGeometry.pairSecond i)]) : V₂)
        ∀ (d : ℝ) (f : H₂), 0 < d →
        (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
        (⇑f =ᵐ[μ] readZero γ) →
        let SD := fun q => (ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
        CovariantSobolev.SmoothTensor ad H ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 H ∧
        CovariantSobolev.SmoothTensor ad SD ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 SD ∧
        ∃ K : Set (Completion.Ambient disk), IsCompact K ∧
          (∀ q : P, q.val ∉ K → F q = 0 ∧ H q = 0 ∧ SD q = 0) ∧
          (∀ᵐ q ∂μ, q.val ∉ K → γ q = 0 ∧ f q = 0) := the_same_actual_source_has_compact_ambient_support_in_all_three_readouts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSourceHasCompactAmbientSupportInAllThreeReadouts
