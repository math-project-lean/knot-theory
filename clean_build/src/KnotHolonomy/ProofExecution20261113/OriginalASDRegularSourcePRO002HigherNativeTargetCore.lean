import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

/- Exact smooth/orbifold target-core geometry for the original native
rank-two projector. Source-only until independently checked. -/
open private tracePart antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private nativeHodgeLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectedCoreGeometry

open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationSmoothDifferential
open OriginalASDRegularSourcePRO002HigherNativeOrientation

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- Permuting the same original covariant slots preserves the very same
orbifold lift and deck witnesses, with their arguments permuted literally. -/
theorem same_original_orbifold_tensor_has_its_permuted_slots
    (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T) (σ : Equiv.Perm (Fin p)) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p
      (fun q => (T q).domDomCongr σ) := by
  intro s
  let f := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T (hT s)
  let L := ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Model 4) ASDAdjoint.AdjointModel σ
  have hf := original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T (hT s)
  refine ⟨fun z => (f z).domDomCongr σ,
    L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hf, ?_, ?_⟩
  · intro z v
    simpa only [ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def] using
      original_orbifold_tensor_lift_value S.bundle (S.atlas.charts s) p T (hT s) z
        (fun i => v (σ i))
  · intro j z hz v
    simpa only [ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def] using
      original_orbifold_tensor_lift_deck S.bundle (S.atlas.charts s) p T (hT s) j z hz
        (fun i => v (σ i))

theorem same_original_orbifold_tensor_has_its_negative
    (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p (fun q => -T q) := by
  intro s
  let f := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T (hT s)
  have hf := original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T (hT s)
  refine ⟨fun z => -f z, hf.neg, ?_, ?_⟩
  · intro z v
    simpa only [ContinuousMultilinearMap.neg_apply, map_neg] using
      congrArg Neg.neg (original_orbifold_tensor_lift_value
        S.bundle (S.atlas.charts s) p T (hT s) z v)
  · intro j z hz v
    simpa only [ContinuousMultilinearMap.neg_apply, map_neg] using
      congrArg Neg.neg (original_orbifold_tensor_lift_deck
        S.bundle (S.atlas.charts s) p T (hT s) j z hz v)

/-- The physical trace and projected exterior retain the original smooth and
orbifold witnesses; the same Hodge operator fixes the resulting two-form. -/
theorem same_original_projected_rank_two_core_has_actual_target_geometry
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 T →
      let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
        tracePart (CovariantSobolev.tangentFrame q)
          (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q);
      let F : ASDClosedGraph.TwoForm S.bundle := fun q => antisymmetricPart (T q);
      let sd : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap;
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel tr ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 tr ∧
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel sd ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 sd ∧
      ∀ q : ASDGeometry.Complement S.completion,
        ASDGeometry.hodgeAt S.completion S.metricData.metric q
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q) =
          ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hTs hTo tr F sd
  obtain ⟨hTrSmooth,hSdSmooth⟩ := same_smooth_tensor_has_smooth_trace_and_selfdual_exterior
    S hGeom T hTs
  have hMetricTrace :=
    OriginalASDActualMetricTraceCommutesWithHigherCovariantJets.the_same_original_metric_trace_of_a_native_two_tensor_commutes_with_every_covariant_jet
      S hGeom T hTs
  have hTrOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 tr := by
    rw [show tr = -originalScalarMetricTrace S.bundle S.metricData.metric T from
      same_physical_trace_is_negative_original_scalar_trace S T]
    exact same_original_orbifold_tensor_has_its_negative S 0 _ (hMetricTrace.2.1 hTo)
  have hAltOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
      (fun q => (F q).toContinuousMultilinearMap) := by
    have hPerm := same_original_orbifold_tensor_has_its_permuted_slots S 2 T hTo (Equiv.swap 0 1)
    intro s
    exact actual_original_orbifold_tensor_sub S s 2 T
      (fun q => (T q).domDomCongr (Equiv.swap 0 1)) (hTo s) (hPerm s)
  have hHodge :=
    OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hGeom.metric.1 hGeom F
  refine ⟨hTrSmooth,hTrOrb,hSdSmooth,hHodge.2.2 hAltOrb,?_⟩
  intro q
  let H := nativeHodgeLinear S.completion S.metricData.metric q (ASDAdjoint.Fiber S.bundle q)
  have hH : H (H (F q)) = F q :=
    original_native_hodge_twice S q (ASDAdjoint.Fiber S.bundle q) (F q)
  change H ((1 / 2 : ℝ) • (F q + H (F q))) = (1 / 2 : ℝ) • (F q + H (F q))
  rw [map_smul,map_add,hH,add_comm]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectedCoreGeometry

/- Same original target carrier for the actual native rank-two projector.
Source-only until the exact body passes the original verification gates. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTargetProjection

open OriginalASDRegularSourcePRO002HigherNativeProjectedCoreGeometry

universe u

open private tracePart antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

/-- A completed tuple with the literal jets of the same physical trace and
self-dual exterior has the original target-core witnesses at that order. -/
theorem same_actual_projected_tensor_jets_enter_the_original_target_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (m : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle 2),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 T →
      let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
        tracePart (CovariantSobolev.tangentFrame q)
          (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q);
      let F : ASDClosedGraph.TwoForm S.bundle := fun q => antisymmetricPart (T q);
      let sd : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap;
      ∀ y : ASDLinearization.TargetSpace S.measure m,
        (∀ j : Fin ((m-1)+1), (fun q => (WithLp.ofLp y).1 j q) =ᵐ[S.measure]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) tr j) →
        (∀ j : Fin ((m-1)+1), (fun q => (WithLp.ofLp y).2 j q) =ᵐ[S.measure]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) sd j) →
        y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint m := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro m T hTs hTo tr F sd y hRead0 hRead2
  obtain ⟨hTrSmooth,hTrOrb,hSdSmooth,hSdOrb,hFixed⟩ :=
    same_original_projected_rank_two_core_has_actual_target_geometry S hGeom T hTs hTo
  have hTrLp (j : Fin ((m-1)+1)) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) tr j) 2 S.measure :=
    (memLp_congr_ae (hRead0 j)).mp (Lp.memLp ((WithLp.ofLp y).1 j))
  have hSdLp (j : Fin ((m-1)+1)) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) sd j) 2 S.measure :=
    (memLp_congr_ae (hRead2 j)).mp (Lp.memLp ((WithLp.ofLp y).2 j))
  let c0 : ASDLinearization.ScalarCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m := ⟨⟨tr,hTrSmooth,hTrLp⟩,hTrOrb⟩
  let c2 : ASDLinearization.TwoFormCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m := ⟨⟨sd,hSdSmooth,hSdLp⟩,hSdOrb⟩
  refine ⟨c0,c2,ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F,?_,?_⟩
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · apply PiLp.ext
      intro j
      apply Lp.ext
      filter_upwards [hRead0 j,(c0.val.property.2 j).coeFn_toLp] with q hq hcq
      exact hq.trans hcq.symm
    · apply PiLp.ext
      intro j
      apply Lp.ext
      filter_upwards [hRead2 j,(c2.val.property.2 j).coeFn_toLp] with q hq hcq
      exact hq.trans hcq.symm
  · intro q
    exact ⟨rfl,hFixed q⟩

/-- The same continuous native projector returns the original completed
rank-two Sobolev carrier to the same target carrier once its actual core rows
have been identified. The original closures, norms and inclusions are retained. -/
theorem same_actual_native_core_projector_returns_to_the_original_completed_target
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (m : ℕ) (Z : Submodule ℝ (ASDDomains.JetSpace S.measure 2 (m-1))),
      (Z : Set (ASDDomains.JetSpace S.measure 2 (m-1))) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (m-1) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure m)),
      (TY : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    ∀ (L : ASDDomains.JetSpace S.measure 2 (m-1) →L[ℝ]
        ASDLinearization.TargetSpace S.measure m),
      (∀ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 2 (m-1),
        L (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (m-1) b) ∈
          ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint m) →
      ∃ R : Z →L[ℝ] TY, ∀ x : Z,
        (R x : ASDLinearization.TargetSpace S.measure m) = L x ∧
          ‖R x‖ ≤ ‖L‖ * ‖x‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro m Z hZ TY hTY L hCore
  let up := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 (m-1)
  have hCoreMap : Set.range up ⊆ L ⁻¹' closure
      (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m) := by
    rintro _ ⟨b,rfl⟩
    exact subset_closure (hCore b)
  have hReturn (x : Z) : L x ∈ TY := by
    change L x ∈ (TY : Set (ASDLinearization.TargetSpace S.measure m))
    rw [hTY]
    have hx : (x : ASDDomains.JetSpace S.measure 2 (m-1)) ∈ closure (Set.range up) := by
      change (x : ASDDomains.JetSpace S.measure 2 (m-1)) ∈
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (m-1)
      rw [←hZ]
      exact x.property
    exact closure_minimal hCoreMap (isClosed_closure.preimage L.continuous) hx
  let R : Z →L[ℝ] TY := (L.comp Z.subtypeL).codRestrict TY hReturn
  refine ⟨R,?_⟩
  intro x
  exact ⟨rfl,L.le_opNorm x⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTargetProjection
