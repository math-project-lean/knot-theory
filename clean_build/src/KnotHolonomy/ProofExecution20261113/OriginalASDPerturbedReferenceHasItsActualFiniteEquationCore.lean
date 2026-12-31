import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Bundle Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option linter.style.haveILetI false

set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualFiniteEquationCore
universe u

open private original_curvature_has_smooth_cover_lift actual_reference_curvature_is_smooth
  ambient_compact_smooth_lift_has_all_actual_finite_jets smoothJetTensor_eq_zero_on_open
  from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private smooth_native_cover_read_is_actual_deck_equivariant
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

theorem the_original_perturbed_reference_has_its_actual_finite_equation_core :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions →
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
    ∀ (F0 W0 : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E Aref.val.val F0 →
      CovariantSobolev.SmoothTensor F (fun q => (W0 q).toContinuousMultilinearMap) →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 (fun q => (W0 q).toContinuousMultilinearMap) →
      (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 3 ≤ p.2.val →
        ∀ (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
          ASDClosedGraph.selfDualPart E g (F0 + W0) (ASDGeometry.endPoint G side p hp) = 0) →
      ∃ b0 : CobordismPerturbations.EquationCore S,
        (∀ q : M, b0.val.val q =
          (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap) ∧
        ∀ b : CobordismPerturbations.EquationCore S,
          (∀ q : M, b.val.val q =
            (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap) → b = b0 := by
  intro K d ν omega S hGeom
  let G := S.completion
  let M := ASDGeometry.Complement G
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
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hBorel F0 W0 hF0 hW0 hWOrb hCancel
  have hν : 0 < ν := hGeom.metric.1
  have hFSmooth := actual_reference_curvature_is_smooth E J A F0 hF0
  have hFOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2
      (fun q => (F0 q).toContinuousMultilinearMap) := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨B, gc, hB, hMetric, _⟩ :=
      OriginalASDDataToCoulombQuotient.same_original_raw_supplies_all_native_cover_tensor_jet_families
        S hGeom s
    obtain ⟨θ, hθ, _, hRead⟩ :=
      original_curvature_has_smooth_cover_lift E J g gc A D F0 hF0 C B hB hMetric
    exact smooth_native_cover_read_is_actual_deck_equivariant E C 2
      (fun q => (F0 q).toContinuousMultilinearMap) θ hθ hRead
  have hSumSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => ((F0 + W0) q).toContinuousMultilinearMap) := by
    intro q index
    apply ((hFSmooth q index).add (hW0 q index)).congr
    intro z hz
    exact ((trivializationAt ASDAdjoint.AdjointModel
      (ASDAdjoint.Fiber E) q).linear ℝ hz.2).1 _ _
  have hSumOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2
      (fun q => ((F0 + W0) q).toContinuousMultilinearMap) := by
    intro s
    obtain ⟨f, hf, hfp, hfe⟩ := hFOrb s
    obtain ⟨w, hw, hwp, hwe⟩ := hWOrb s
    refine ⟨f + w, hf.add hw, ?_, ?_⟩
    · intro z v
      simp only [Pi.add_apply, ContinuousAlternatingMap.toContinuousMultilinearMap_add,
        add_apply, hfp, hwp, map_add]
      rfl
    · intro k z hz v
      simp only [Pi.add_apply, add_apply, map_add,
        hfe k z hz v, hwe k z hz v]
  obtain ⟨_, hNativeHodge, hOrbifoldHodge⟩ :=
    OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hν hGeom (F0 + W0)
  let T : ASDAdjoint.CovariantTensor E 2 :=
    fun q => (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap
  have hT := hNativeHodge hSumSmooth
  have hOrb := hOrbifoldHodge hSumOrb
  let C₀ : Set (Completion.Ambient d) := {q | actualCompletedHeight d q ≤ 3}
  have hC₀ : IsCompact C₀ := actualCompletedHeight_sublevel_isCompact d 3 (by norm_num)
  let O : Set M := (Subtype.val : M → Completion.Ambient d) ⁻¹' C₀ᶜ
  have hO : IsOpen O := hC₀.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hZero : ∀ q ∈ O, T q = 0 := by
    intro q hq
    have hHeight : 3 < actualCompletedHeight d q.val := lt_of_not_ge hq
    obtain ⟨side, p, ht, hEq⟩ :=
      actual_completed_height_above_core_is_on_an_original_end d 3 (by norm_num) q.val hHeight
    have hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
      rw [hEq]
      exact q.property
    have hqp : ASDGeometry.endPoint G side p hp = q := Subtype.ext hEq
    have hqZero := hCancel side p ht.le hp
    rw [hqp] at hqZero
    change (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap = 0
    rw [hqZero]
    rfl
  have hL2 (j : Fin (S.order - 2 + 1)) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val) 2 μ := by
    have hMeas :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S (fun a => (hBorel a).1) (fun a => (hBorel a).2) 2 T hT
        (fun _ => 1) measurable_const j.val
    let Y := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 j.val
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    apply ambient_compact_smooth_lift_has_all_actual_finite_jets S hν hGeom 2 j.val T C₀ hC₀
      hT hOrb hMeas.aestronglyMeasurable
    intro q hq
    let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val D T hT j.val
    have hZ := smoothJetTensor_eq_zero_on_open E J g A.val.val D T hT hO hZero j.val q hq
    have hR := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T j.val q (Tj q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A.val.val D T hT j.val q).symm
    rw [hR, one_smul, show Tj q = 0 from hZ]
    exact map_zero _
  let b₀ : CobordismPerturbations.EquationCore S := ⟨⟨T, hT, hL2⟩, hOrb⟩
  refine ⟨b₀, fun _ => rfl, ?_⟩
  intro b hb
  apply Subtype.ext
  apply Subtype.ext
  funext q
  exact hb q

#print axioms the_original_perturbed_reference_has_its_actual_finite_equation_core

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualFiniteEquationCore
