import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private ae_eq_from_two_lp_limits from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
universe u

/-- The original pointwise tensor return recovers any tensor from its literal
full cover read. This is an equality of actual tensors at the same point. -/
theorem same_literal_full_cover_read_returns_the_original_tensor_at_its_point
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ)
      (T : ASDAdjoint.CovariantTensor S.bundle p)
      (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel),
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (v : Fin p → Model 4), theta z.val v =
          (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        actualOriginalCoverTensorReturnAt S hGeom s z p (theta z.val) =
          T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p T theta hRead z
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  apply ContinuousMultilinearMap.ext
  intro v
  change ((S.atlas.charts s).fiberIsometry z).symm
    (theta z.val (fun i => e.symm (v i))) = T _ v
  rw [hRead]
  have hFrame (i : Fin p) : ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z
      (e.symm (v i)) = v i := by
    change e (e.symm (v i)) = v i
    exact e.apply_symm_apply _
  simp only [hFrame,LinearIsometryEquiv.symm_apply_apply]

/-- Fixed cover coordinates return continuously to the literal original
native zero slot at each point. No measurability of this pointwise family
is asserted or required. -/
theorem same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ),
      let V := Model 4
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z
      let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
      ∀ coord : Fc ≃L[ℝ] A,
        ∃ ret : Z → A →L[ℝ] J0, ∀ (z : Z) (v : A),
          ret z v = CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm v)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p V Fc A Z pc J0 coord
  letI : NormedAddCommGroup Fc := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ Fc := ContinuousMultilinearMap.normedSpace
  have hAdd (z : Z) (v w : Fc) :
      actualOriginalCoverTensorReturnAt S hGeom s z p (v + w) =
        actualOriginalCoverTensorReturnAt S hGeom s z p v +
          actualOriginalCoverTensorReturnAt S hGeom s z p w := by
    ext x
    simp [actualOriginalCoverTensorReturnAt]
  have hSmul (z : Z) (c : ℝ) (v : Fc) :
      actualOriginalCoverTensorReturnAt S hGeom s z p (c • v) =
        c • actualOriginalCoverTensorReturnAt S hGeom s z p v := by
    ext x
    simp [actualOriginalCoverTensorReturnAt]
  let ret : Z → A →L[ℝ] J0 := fun z => LinearMap.toContinuousLinearMap
    { toFun := fun v => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm v))
      map_add' := by
        intro v w
        rw [map_add coord.symm,hAdd,map_add]
      map_smul' := by
        intro c v
        simp only [map_smul, hSmul, RingHom.id_apply] }
  exact ⟨ret,fun _ _ => rfl⟩

/-- The original native zero slot of a completed core limit is the same
pointwise return of its coordinate Lp limit. The actual return is allowed
to depend nonmeasurably on the cover point: only its pointwise continuity
enters the fixed two-Lp-limit argument. -/
theorem same_actual_native_core_limit_has_the_return_of_its_coordinate_zero_limit
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ),
      let V := Model 4
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z
      let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
      ∀ (coord : Fc ≃L[ℝ] A) (ret : Z → A →L[ℝ] J0),
        (∀ (z : Z) (v : A), ret z v = CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm v))) →
        ∀ (flat : Measure V) (cover : Measure Z),
          Measure.QuasiMeasurePreserving pc cover S.measure →
          Measure.QuasiMeasurePreserving (Subtype.val : Z → V) cover flat →
          ∀ (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k)
            (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k)
            (theta : ℕ → V → Fc),
            (∀ (n : ℕ) (z : Z) (v : Fin p → V), theta n z.val v =
              (S.atlas.charts s).fiberIsometry z
                ((a n).val.val (pc z) (fun i =>
                  ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
            Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 x) →
            ∀ (f : ℕ → Lp A 2 flat) (f0 : Lp A 2 flat),
              (∀ n, (fun z => f n z) =ᵐ[flat] coord ∘ theta n) →
              Tendsto f atTop (𝓝 f0) →
              (fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
                fun z => ret z (f0 z.val) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k V Fc A Z pc J0 coord ret hRet flat cover hCover hSub a x theta hLiteral hLim f f0 hF hFLim
  let native := fun n => (ASDDomains.jetMap S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n))
      (0 : Fin (k+1))
  have hProjection : Continuous (fun v : ASDDomains.JetSpace S.measure p k =>
      v (0 : Fin (k+1))) :=
    PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hNativeLim : Tendsto native atTop (𝓝 (x.val (0 : Fin (k+1)))) :=
    hProjection.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hLim)
  have hCompare (n : ℕ) :
      (fun z : Z => native n (pc z)) =ᵐ[cover] fun z => ret z (f n z.val) := by
    have hNativeRead : (fun q => native n q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (a n).val.val 0 :=
      ((a n).val.property.2 (0 : Fin (k+1))).coeFn_toLp
    filter_upwards [hCover.ae hNativeRead,hSub.ae (hF n)] with z hz hf
    rw [hz,hf,hRet]
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [actual_original_native_zero_jet_readout S p (a n).val.val,
      same_literal_full_cover_read_returns_the_original_tensor_at_its_point
        S hGeom s p (a n).val.val (theta n) (hLiteral n) z]
  exact ae_eq_from_two_lp_limits hCover hSub id (fun z => ret z) continuous_id
    (fun z => (ret z).continuous) hNativeLim hFLim hCompare

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
