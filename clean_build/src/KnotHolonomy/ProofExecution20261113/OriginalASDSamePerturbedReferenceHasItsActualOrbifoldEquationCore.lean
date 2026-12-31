import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceLiftIsSmoothOnItsActualComplement
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCriticalStageHasItsCancelledReferenceTail
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualFiniteEquationCore

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePerturbedReferenceHasItsActualOrbifoldEquationCore

universe u

open private actual_off_axis_source_dense_in_uniformizing_source
  smooth_native_cover_read_is_actual_deck_equivariant
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem glue_open_multilinear_reads
    {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ Z]
    (U D : Set Z) (read : D → (Fin 2 → Z) → F) (hDense : U ⊆ closure D)
    (hLocal : ∀ z ∈ U, ∃ (O : Set Z)
        (f : Z → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Z) F),
      IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ ContDiffOn ℝ ∞ f O ∧
      ∀ (y : D), y.val ∈ O → ∀ v, f y.val v = read y v) :
    ∃ f : Z → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Z) F,
      ContDiffOn ℝ ∞ f U ∧ ∀ (y : D), y.val ∈ U → ∀ v, f y.val v = read y v := by
  classical
  choose O localRead hOpen hCenter hSubset hSmooth hRead using hLocal
  have hAgree (x : Z) (hx : x ∈ U) (y : Z) (hy : y ∈ U) :
      EqOn (localRead x hx) (localRead y hy) (O x hx ∩ O y hy) := by
    let overlap := O x hx ∩ O y hy
    have hOpenOverlap : IsOpen overlap := (hOpen x hx).inter (hOpen y hy)
    have hDenseOverlap : overlap ⊆ closure (D ∩ overlap) := by
      intro z hz
      exact hOpenOverlap.closure_inter ⟨hDense (hSubset x hx hz.1), hz⟩
    have hReadOverlap : EqOn (localRead x hx) (localRead y hy) (D ∩ overlap) := by
      intro z hz
      apply ContinuousMultilinearMap.ext
      intro v
      exact (hRead x hx ⟨z, hz.1⟩ hz.2.1 v).trans
        (hRead y hy ⟨z, hz.1⟩ hz.2.2 v).symm
    exact hReadOverlap.of_subset_closure
      ((hSmooth x hx).continuousOn.mono inter_subset_left)
      ((hSmooth y hy).continuousOn.mono inter_subset_right)
      inter_subset_right hDenseOverlap
  let f (x : Z) := if hx : x ∈ U then localRead x hx x else 0
  have hPatch (x : Z) (hx : x ∈ U) : EqOn f (localRead x hx) (O x hx) := by
    intro y hy
    have hyU := hSubset x hx hy
    change (if h : y ∈ U then localRead y h y else 0) = _
    rw [dite_eq_left hyU]
    exact hAgree y hyU x hx ⟨hCenter y hyU, hy⟩
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    have hNear := (hOpen x hx).mem_nhds (hCenter x hx)
    have hAt := (hSmooth x hx x (hCenter x hx)).contDiffAt hNear
    exact (hAt.congr_of_eventuallyEq
      (Filter.mem_of_superset hNear (hPatch x hx))).contDiffWithinAt
  · intro y hy v
    change (if h : y.val ∈ U then localRead y.val h y.val else 0) v = _
    rw [dite_eq_left hy]
    exact hRead y.val hy y (hCenter y.val hy) v

theorem the_same_original_perturbed_reference_has_its_actual_orbifold_equation_core :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side)),
    S.GeometryConditions → P.CutoffConditions →
    (∀ side : Bool,
      let Kb := ASDGeometry.endKnot (K := K) side
      ∃ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0)
        (A : FloerPerturbations.SmoothConnection Kb)
        (B : FloerGeometricContracts.BoundaryRealizationData Kb ν ell hn A k)
        (Gd : FloerCriticalContracts.BoundaryGradientOutput Kb ν ell hn A k B)
        (T : FloerCriticalContracts.TotalGradientOutput Kb ν ell hn A k B)
        (N : FloerCriticalContracts.NativePerturbationRealizationOutput Kb ν ell hn A k B Gd)
        (_normalization : FloerCriticalContracts.NativeFlowNormalizationOutput Kb ν ell hn A k B Gd T)
        (hFamily : B.family = P.family side)
        (c : FloerGeometricContracts.Core Kb ν ell hn A k),
        FloerGeometricContracts.coreConnection A c.val = S.boundary side ∧
        CobordismPerturbations.SmoothGradientBoundaryAgreement Kb ν ell hn A k B Gd N
          (hFamily.symm ▸ V side) ∧
        HasFDerivAt (𝕜 := ℝ)
          (FloerCriticalContracts.imoriFunctional Kb ν ell hn A k B (P.fixed side))
          0 (FloerGeometricContracts.coreToBanach Kb ν ell hn A k c)) →
    let G := S.completion
    let M := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let Aref := S.reference
    let g := S.metricData.metric
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let F := ASDAdjoint.AdjointModel
    let W := ASDAdjoint.Fiber E
    let Z := Model 4
    let Tan := TangentSpace (𝓡 4) (M := M)
    (∀ a : M,
      @Measurable M (F →L[ℝ] F) (borel M) (borel (F →L[ℝ] F))
        (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F W a).symmL ℝ q)) ∧
      @Measurable M (Z →L[ℝ] Z) (borel M) (borel (Z →L[ℝ] Z))
        (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z Tan q).symmL ℝ q))) →
    ∀ (R0 : CobordismPerturbations.EndRestrictionOutput S S.reference.val.val)
      (W0 : ASDClosedGraph.TwoForm E),
      (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R0.connection side r hr = S.boundary side) →
      CobordismPerturbations.LiftRepresents S P V S.reference.val.val R0 W0 →
      (∀ s : Completion.Surface d,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        ∀ z ∈ U, ∃ (O : Set (Model 4))
          (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) F),
          IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ ContDiffOn ℝ ∞ f O ∧
          ∀ (y : ASDAdjoint.OffAxisSource ν C.chart), y.val ∈ O →
            ∀ v : Fin 2 → Model 4,
              f y.val v = C.fiberIsometry y
                (W0 (ASDAdjoint.coverPoint ν C.chart y)
                  (fun i => ASDAdjoint.coverTangent ν C.chart y (v i)))) →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2
        (fun q => (W0 q).toContinuousMultilinearMap) ∧
      ∃ (F0 : ASDClosedGraph.TwoForm E) (b0 : CobordismPerturbations.EquationCore S),
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F0 ∧
        (∀ U : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val U → U = F0) ∧
        (∀ q : M, b0.val.val q =
          (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap) ∧
        ∀ b : CobordismPerturbations.EquationCore S,
          (∀ q : M, b.val.val q =
            (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap) → b = b0 := by
  intro K d ν omega S P V hGeometry hCutoff hCritical G M E J Aref g
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro F W Z Tan hBorel R0 W0 hRef hLift hLocal
  let T : ASDAdjoint.CovariantTensor E 2 := fun q => (W0 q).toContinuousMultilinearMap
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 T := by
    intro s
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let read (y : O) (v : Fin 2 → Model 4) :=
      C.fiberIsometry y (T (ASDAdjoint.coverPoint ν C.chart y)
        (fun i => ASDAdjoint.coverTangent ν C.chart y (v i)))
    obtain ⟨f, hSmooth, hRead⟩ := glue_open_multilinear_reads U O read
      (actual_off_axis_source_dense_in_uniformizing_source C.chart) (hLocal s)
    exact smooth_native_cover_read_is_actual_deck_equivariant E C 2 T f hSmooth
      (fun y v => hRead y y.property.1 v)
  have hOrdinary := OriginalASDPerturbedReferenceLiftIsSmoothOnItsActualComplement.the_original_perturbed_reference_lift_is_smooth_on_its_actual_complement
      S P V hGeometry hCutoff R0 W0 hRef hLift
  obtain ⟨F0, hF0, hUnique, hTail⟩ :=
    OriginalASDSameCriticalStageHasItsCancelledReferenceTail.the_same_original_critical_stage_has_its_cancelled_reference_tail
        S P V hGeometry hCutoff hCritical R0 W0 hRef hLift
  have hCancel (side : Bool) (p : UnitS3 × Completion.PositiveTime) (hTime : 3 ≤ p.2.val)
      (hOff : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
      ASDClosedGraph.selfDualPart E g (F0 + W0) (ASDGeometry.endPoint G side p hOff) = 0 :=
    hTail _ ⟨side, p, hTime, hOff, rfl⟩
  obtain ⟨b0, hb0, hbUnique⟩ :=
    OriginalASDPerturbedReferenceHasItsActualFiniteEquationCore.the_original_perturbed_reference_has_its_actual_finite_equation_core
        S hGeometry hBorel F0 W0 hF0 hOrdinary hOrb hCancel
  exact ⟨hOrb, F0, b0, hF0, hUnique, hb0, hbUnique⟩

#print axioms the_same_original_perturbed_reference_has_its_actual_orbifold_equation_core

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePerturbedReferenceHasItsActualOrbifoldEquationCore
