import KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace

universe u

/-- Restrict the ambient scalar to the complement before evaluating the
tensor on local vector fields. -/
private theorem smooth_body_product
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (χ : Completion.Ambient d → ℝ) (T : ASDAdjoint.CovariantTensor E 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q : ASDGeometry.Complement G => χ q.val • T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hχ hT
  have hRestrict : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : ASDGeometry.Complement G => χ q.val) :=
    hχ.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro U hU Y hY q hq
  have hLocal :=
    ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mp hT)
      U hU Y hY q hq
  exact ((hRestrict q).smul_section
    (hLocal.contMDiffAt (hU.mem_nhds hq))).contMDiffWithinAt

/-- At every order the ambient body cut has an actual source vector. Its
chosen smooth representative agrees pointwise on the full inner plateau. -/
theorem every_body_cut_uses_the_same_smooth_lift_in_every_closed_source_space :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
  ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    (∀ s : Completion.Surface d,
      let C := S.atlas.charts s
      ∃ f : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → Model 4),
          f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    let κ := fun (n : ℕ) (q : P) =>
      1 - Real.smoothTransition (actualCompletedHeight d q.val - ((n : ℝ) + 2))
    let V := fun (n : ℕ) (q : P) => κ n q • T q
    let row := fun (U : ASDAdjoint.CovariantTensor E 1) (j : ℕ) =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) U j
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T ∧
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
      ∀ n : ℕ, ∃ x : SX,
        (∀ i : Fin (k + 1), ⇑(x.val i) =ᵐ[μ] row (V n) i.val) ∧
        ∀ (i : Fin (k + 1)) (q : P), actualCompletedHeight d q.val < (n : ℝ) + 2 →
          row (V n) i.val q = row T i.val q := by
  intro K d ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hν hGeom hBorel T hT hLift
  have hOrb := (one_compact_lift_with_every_finite_actual_jet_enters_the_original_core
    S hν hGeom hBorel 1 T hT hLift).1
  refine ⟨hOrb, ?_⟩
  intro k SX hSX n
  obtain ⟨hCuts, hUniform⟩ :=
    OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets.the_same_original_real_body_cutoffs_preserve_the_same_rank_one_jets
      S hGeom
  obtain ⟨hCompact, hSmooth, hSupport, hCover⟩ := hCuts n
  let χ : Completion.Ambient d → ℝ := fun x =>
    1 - Real.smoothTransition (actualCompletedHeight d x - ((n : ℝ) + 2))
  let band : Set (Completion.Ambient d) :=
    {x | actualCompletedHeight d x ≤ (n : ℝ) + 3}
  let V : ASDAdjoint.CovariantTensor E 1 := fun q => χ q.val • T q
  have hV : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V :=
    smooth_body_product E J χ T hSmooth hT
  have hVZero : ∀ q : P, q.val ∉ band → V q = 0 := by
    intro q hq
    have hz : χ q.val = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx => hq (hSupport hx))
    change χ q.val • T q = 0
    exact (congrArg (fun c : ℝ => c • T q) hz).trans (zero_smul ℝ (T q))
  have hVLift : ∀ s : Completion.Surface d,
      let C := S.atlas.charts s
      ∃ f : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → Model 4),
          f z.val v = C.fiberIsometry z (V (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨f, hf, hRead⟩ := hLift s
    let a := χ ∘ ASDGeometry.uniformizingMap G ν C.chart
    have ha : ContDiffOn ℝ ∞ a (ASDGeometry.uniformizingSource G ν C.chart) :=
      (hCover s).1
    refine ⟨fun y => a y • f y, ha.smul hf, ?_⟩
    intro z v
    change a z.val • f z.val v = C.fiberIsometry z
      (a z.val • T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
    rw [hRead z v, map_smul]
  obtain ⟨b, _, hMem, hRows⟩ :=
    (one_compact_lift_with_every_finite_actual_jet_enters_the_original_core
      S hν hGeom hBorel 1 V hV hVLift).2 band hCompact hVZero k
  let x := ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k b
  have hx : x ∈ (SX : Set _) := by
    rw [hSX]
    exact hMem
  refine ⟨⟨x, hx⟩, hRows, ?_⟩
  obtain ⟨_, _, hJet⟩ := hUniform k
  intro i q hq
  exact (hJet n T hT hOrb i q).2.2 hq

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
  ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    (∀ s : Completion.Surface d,
      let C := S.atlas.charts s
      ∃ f : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → Model 4),
          f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    let κ := fun (n : ℕ) (q : P) =>
      1 - Real.smoothTransition (actualCompletedHeight d q.val - ((n : ℝ) + 2))
    let V := fun (n : ℕ) (q : P) => κ n q • T q
    let row := fun (U : ASDAdjoint.CovariantTensor E 1) (j : ℕ) =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) U j
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T ∧
    ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
      ∀ n : ℕ, ∃ x : SX,
        (∀ i : Fin (k + 1), ⇑(x.val i) =ᵐ[μ] row (V n) i.val) ∧
        ∀ (i : Fin (k + 1)) (q : P), actualCompletedHeight d q.val < (n : ℝ) + 2 →
          row (V n) i.val q = row T i.val q := every_body_cut_uses_the_same_smooth_lift_in_every_closed_source_space.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace
