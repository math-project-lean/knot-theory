import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedSupportDescent
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherClosedSupportDescent
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherSupportGeometry
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalASDRegularSourcePRO002HigherCompletedBodyAdmission
open scoped Topology ContDiff Manifold
open private actual_all_axis_charts_extend_tensor originalAxisTensorLift from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTensorDescent
universe u

/-- Smooth deck-equivariant full-cover tensors with closed ambient image
support descend to the same actual native smooth and all-atlas orbifold
smooth tensor at every rank, retaining every literal cover read. The
ambient support may meet the surface axis. -/
theorem same_actual_full_axis_tensor_descent_is_natively_and_orbifold_smooth
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (hν : 0 < ν) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ)
      (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel), ContDiff ℝ ∞ theta →
      (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
        theta (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
            (S.atlas.charts s).isotropy j (theta z v)) →
      tsupport theta ⊆
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      let Kf := ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart ''
        tsupport theta
      IsClosed Kf →
      let T := actualOriginalCoverTensorDescend S hGeom s p theta
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T ∧
        (∀ q : ASDGeometry.Complement S.completion, q.val ∉ Kf → T q = 0) ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4),
          (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun j => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v j))) =
                theta z.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p theta hTheta hDeck hSupport Kf hClosed T
  let L : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' Kf
  have hRange : L ⊆ Set.range
      (ASDAdjoint.coverPoint (G := S.completion) ν (S.atlas.charts s).chart) := by
    intro q hq
    rcases hq with ⟨z,hz,hzq⟩
    have hzZ : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart := by
      refine ⟨hSupport hz,?_⟩
      rw [hzq]
      exact q.property
    exact ⟨⟨z,hzZ⟩,Subtype.ext hzq⟩
  have hZero : ∀ q : ASDGeometry.Complement S.completion, q.val ∉ Kf → T q = 0 := by
    intro q hq
    by_cases hImage : ∃ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z = q
    · obtain ⟨z,rfl⟩ := hImage
      have hz : z.val ∉ tsupport theta := fun h => hq ⟨z.val,h,rfl⟩
      change actualOriginalCoverTensorDescend S hGeom s p theta
        (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) = 0
      rw [actual_original_cover_tensor_descend_at_cover S hGeom s p theta hDeck z,
        image_eq_zero_of_notMem_tsupport hz]
      apply ContinuousMultilinearMap.ext
      intro v
      change ((S.atlas.charts s).fiberIsometry z).symm 0 = 0
      exact map_zero _
    · exact actual_original_cover_tensor_descend_zero_off_image S hGeom s p theta q hImage
  have hNative : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    same_closed_cover_supported_descended_tensor_is_originally_smooth
      S hGeom s p theta hTheta.contDiffOn hDeck L
      (hClosed.preimage continuous_subtype_val) hRange hZero
  have hRead : ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
      (v : Fin p → Model 4),
      (S.atlas.charts s).fiberIsometry z
        (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
          (fun j => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v j))) =
            theta z.val v :=
    actual_original_descended_tensor_cover_read S hGeom s p theta hDeck
  have hImageSupport : Kf ⊆
      ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart ''
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart :=
    Set.image_mono hSupport
  have hLift : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
      originalAxisTensorLift S.bundle (S.atlas.charts s) T z = theta z.val := by
    intro z
    apply ContinuousMultilinearMap.ext
    intro v
    exact hRead z v
  have hOrb := actual_all_axis_charts_extend_tensor S hν hGeom s theta hTheta
    Kf hClosed hImageSupport T hZero hLift
  exact ⟨hNative,hOrb,hZero,hRead⟩

/-- Under the same full actual source-support consequence of a genuine low
right parametrix, an actual full-axis smooth deck descent supported in the
original completed body enters every original native core with the same
physical tensor and all order restrictions. This does not assert high-jet
convergence of an arbitrary weak solution. -/
theorem same_full_actual_source_support_admits_actual_full_axis_descents_at_all_orders
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (hν : 0 < ν) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m : ℕ), S.measure (actualSourceCoreCommonZeroSet S m) = 0 →
      ∀ (s : Completion.Surface disk) (p : ℕ)
        (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
          ASDAdjoint.AdjointModel), ContDiff ℝ ∞ theta →
        (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
          theta (ASDAdjoint.deckCoordinates ν j z)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
              (S.atlas.charts s).isotropy j (theta z v)) →
        tsupport theta ⊆
          ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        let Kf := ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart ''
          tsupport theta
        IsClosed Kf →
        ∀ τ : ℝ, (∀ q : ASDGeometry.Complement S.completion,
          q.val ∈ Kf → q.val ∈ originalCompletionCompactBody disk τ) →
        let T := actualOriginalCoverTensorDescend S hGeom s p theta
        ∃ (cores : ∀ k : ℕ, ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k),
          (∀ k, (cores k).val.val = T) ∧
          ∀ (j k : ℕ) (hjk : j ≤ k),
            actualOriginalCoreRestriction S p j k hjk (cores k) = cores j ∧
            actualOriginalJetRestriction S p j k hjk
              (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p k (cores k)) =
              ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p j (cores j) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY IY targetFrame hRead m hNull s p theta hTheta hDeck hSupport Kf hClosed τ hBody T
  have hData := same_actual_full_axis_tensor_descent_is_natively_and_orbifold_smooth
    S hGeom hν s p theta hTheta hDeck hSupport hClosed
  apply same_full_actual_source_support_admits_consistent_completed_body_native_cores
    S hGeom TY hTY IY targetFrame hRead m hNull p T hData.1 hData.2.1 τ
  intro q hq
  exact hData.2.2.1 q (fun hK => hq (hBody q hK))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTensorDescent
