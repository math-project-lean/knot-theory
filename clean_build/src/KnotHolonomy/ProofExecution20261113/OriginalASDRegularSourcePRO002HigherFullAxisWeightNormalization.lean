import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeightNormalization
universe u

/-- V003 supplies its own positive full-axis lift of the same original
weight. The reciprocal and every first logarithmic coefficient are smooth
through the axis, and the actual weighted covariant-plus-bracket row
normalizes to the same original unweighted tensor plus its literal scalar
first-jet symbol. The reference B and actual chart fiber are unchanged. -/
theorem same_regular_weight_normalizes_its_actual_full_axis_covariant_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (isR : Bool → Prop)
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel
      ∃ f : Model 4 → ℝ,
        ContDiffOn ℝ ∞ f U ∧
        (∀ z ∈ U, 0 < f z) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
          f z.val = S.weight (ASDAdjoint.coverPoint nu C.chart z)) ∧
        (∀ (j : ℤ) (z : Model 4), z ∈ U → f (ASDAdjoint.deckCoordinates nu j z) = f z) ∧
        ContDiffOn ℝ ∞ (fun z => (f z)⁻¹) U ∧
        (∀ i : Fin 4,
          ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (EuclideanSpace.single i 1) / f z) U) ∧
        ∀ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
          (T : ASDAdjoint.CovariantTensor S.bundle 1)
          (hT : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T)
          (eta : Model 4 → Fc),
          ContDiffOn ℝ ∞ eta U →
          (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
            eta z.val = actualOriginalNativeTensorRawCoverRead S.bundle C 1
              (fun q => S.weight q • T q) z.val) →
          let theta := originalOrbifoldTensorLift S.bundle C 1 T (hT s)
          ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart)
            (a : ASDAdjoint.AdjointModel) (v : Fin 2 → Model 4) (w : Fin 1 → Model 4),
            (f z.val)⁻¹ •
              (actualOriginalCoverFirstJetTensor S hGeom s 1 B eta z.val v +
                originalModelCommutatorBilinear a (eta z.val w)) =
              actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
                originalModelCommutatorBilinear a (theta z.val w) +
                (f z.val)⁻¹ •
                  actualCoverFirstJetScalarSymbol 1 (fderiv ℝ f z.val) (theta z.val) v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s C U Fc
  letI : NormedAddCommGroup Fc := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ Fc := ContinuousMultilinearMap.normedSpace
  obtain ⟨f,hf,hValue,hDeck,hPos⟩ := hRegular.2 s
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart
  have hInv : ContDiffOn ℝ ∞ (fun z => (f z)⁻¹) U :=
    hf.inv (fun z hz => (hPos z hz).ne')
  have hLog (i : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (EuclideanSpace.single i 1) / f z) U :=
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const).div hf
      (fun z hz => (hPos z hz).ne')
  refine ⟨f,hf,hPos,hValue,hDeck,hInv,hLog,?_⟩
  intro B T hT eta hEta hEtaRead theta z a v w
  have hEq : Set.EqOn eta (fun y => f y • theta y) U := by
    apply actual_orbifold_tensor_lift_unique S.bundle C 1 (fun q => S.weight q • T q)
    · exact hEta.continuousOn
    · exact (hf.smul (original_orbifold_tensor_lift_smooth S.bundle C 1 T (hT s))).continuousOn
    · intro y vv
      have h := congrArg (fun R : Fc => R vv) (hEtaRead y)
      rw [actual_original_native_tensor_raw_cover_read_apply] at h
      exact h
    · intro y vv
      simp only [theta,_root_.smul_apply,original_orbifold_tensor_lift_value,hValue,map_smul]
      rfl
  have hd : fderiv ℝ eta z.val = fderiv ℝ (fun y => f y • theta y) z.val := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds z.property.1] with y hy
    exact hEq hy
  have hfD : DifferentiableAt ℝ f z.val :=
    (hf.differentiableOn (by simp) z.val z.property.1).differentiableAt (hU.mem_nhds z.property.1)
  have htD : DifferentiableAt ℝ theta z.val :=
    ((original_orbifold_tensor_lift_smooth S.bundle C 1 T (hT s)).differentiableOn
      (by simp) z.val z.property.1).differentiableAt (hU.mem_nhds z.property.1)
  have hJet : actualOriginalCoverFirstJetTensor S hGeom s 1 B eta z.val =
      f z.val • actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val +
        actualCoverFirstJetScalarSymbol 1 (fderiv ℝ f z.val) (theta z.val) := by
    have hSame : actualOriginalCoverFirstJetTensor S hGeom s 1 B eta z.val =
        actualOriginalCoverFirstJetTensor S hGeom s 1 B (fun y => f y • theta y) z.val := by
      unfold actualOriginalCoverFirstJetTensor
      rw [hd,hEq z.property.1]
    exact hSame.trans (actual_original_full_cover_first_jet_scalar_leibniz
      S hGeom s 1 B f theta z.val hfD htD)
  have hJetV := congrArg (fun R => R v) hJet
  change actualOriginalCoverFirstJetTensor S hGeom s 1 B eta z.val v =
    f z.val • actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
      actualCoverFirstJetScalarSymbol 1 (fderiv ℝ f z.val) (theta z.val) v at hJetV
  have hEtaW : eta z.val w = f z.val • theta z.val w := by
    exact congrArg (fun R : Fc => R w) (hEq z.property.1)
  rw [hJetV,hEtaW,map_smul]
  have hCollect :
      (f z.val • actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
          actualCoverFirstJetScalarSymbol 1 (fderiv ℝ f z.val) (theta z.val) v) +
        f z.val • originalModelCommutatorBilinear a (theta z.val w) =
      f z.val • (actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
        originalModelCommutatorBilinear a (theta z.val w)) +
          actualCoverFirstJetScalarSymbol 1 (fderiv ℝ f z.val) (theta z.val) v := by
    rw [smul_add]
    exact add_right_comm _ _ _
  rw [hCollect,smul_add,smul_smul,inv_mul_cancel₀ (hPos z.val z.property.1).ne',one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeightNormalization
