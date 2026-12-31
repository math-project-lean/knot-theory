import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisBracket

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisBracket
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCovariantRow
universe u

/-- Addition of original tensors has its literal additive actual raw cover
read, in every tensor rank and at every off-axis cover point. -/
theorem same_actual_raw_full_cover_tensor_read_adds
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) {nu : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E nu omega) (p : ℕ)
    (T W : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart) :
    actualOriginalNativeTensorRawCoverRead E C p (fun q => T q + W q) z.val =
      actualOriginalNativeTensorRawCoverRead E C p T z.val +
        actualOriginalNativeTensorRawCoverRead E C p W z.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [actual_original_native_tensor_raw_cover_read_apply,add_apply,map_add]

/-- The actual original rank-one covariant differential plus its original
rough connection bracket has the literal same full-cover row. The reference
coefficient is the B supplied by the original native first-jet theorem; the
perturbation is read in the actual chart fiber, without any preferred-frame
regularity premise. Trace/selfdual projection and completed-graph extension
are separate subsequent obligations. -/
theorem same_original_rank_one_covariant_row_has_its_actual_full_cover_formula
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ (T a : ASDAdjoint.CovariantTensor S.bundle 1)
        (hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1 T)
        (block : ASDAdjoint.CovariantTensor S.bundle 2),
        (∀ (q : ASDGeometry.Complement S.completion)
            (v w : Fin 1 → TangentSpace (𝓡 4) q),
          block q (Fin.append v w) =
            originalAdjointCommutator (S.bundle.Fiber q) (a q v) (T q w)) →
        let W : ASDAdjoint.CovariantTensor S.bundle 2 :=
          AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
          S.metricData.metric S.reference.val.val S.nativeAdjoint T hTs 1
        let theta := originalOrbifoldTensorLift S.bundle C 1 T hT
        ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart)
          (v w : Fin 1 → Model 4),
          actualOriginalNativeTensorRawCoverRead S.bundle C 2
            (fun q => W q + block q) z.val (Fin.append v w) =
              actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val (Fin.append v w) +
                originalModelCommutatorBilinear
                  (actualOriginalNativeTensorRawCoverRead S.bundle C 1 a z.val v)
                  (theta z.val w) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro C
  obtain ⟨B,hB,hFirst⟩ := actual_original_native_first_jet_full_raw_cover_identity S hGeom s hP
  refine ⟨B,hB,?_⟩
  intro T a hTs hT block hBlock W theta z v w
  rw [same_actual_raw_full_cover_tensor_read_adds,add_apply]
  rw [hFirst 1 T hTs hT z]
  rw [same_actual_full_cover_rank_one_bracket_has_its_literal_model_read
    S.bundle C a T block hBlock z v w]
  rw [actual_original_native_tensor_raw_cover_read_eq_selected_lift S.bundle C 1 T hT z]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCovariantRow
