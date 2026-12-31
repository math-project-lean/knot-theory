import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFiniteBasisTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisMetricRows
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows

noncomputable section
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFiniteBasisTrace
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
universe u v

open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
open private hodge_in_physical_axes physical_volume_coefficient_in_actual_axes
  native_ambient_inclusion_orientation_ne_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem coordinate_sum (v : Model 4) :
    (∑ i : Fin 4, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) = v := by
  simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

/-- The actual physical Gram matrix in any full tangent basis is positive. -/
theorem same_actual_tangent_basis_has_its_positive_physical_gram
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (g : SmoothMetric (n := 4) M) (q : M)
    (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q) :
    Matrix.PosDef (fun i j : Fin 4 => g.tensor q
      (e (EuclideanSpace.single i (1 : ℝ)))
      (e (EuclideanSpace.single j (1 : ℝ)))) := by
  let PT := PhysicalTangentMetric.PhysicalTangent g q
  let tn := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let D : Module.Basis (Fin 4) ℝ PT :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (e.toLinearEquiv.trans tn.symm)
  have hDirection (i : Fin 4) : tn (D i) = e (EuclideanSpace.single i (1 : ℝ)) := by
    change tn (tn.symm (e (EuclideanSpace.basisFun (Fin 4) ℝ i))) = _
    rw [tn.apply_symm_apply,EuclideanSpace.basisFun_apply]
  have hGram : Matrix.gram ℝ D = (fun i j : Fin 4 => g.tensor q
      (e (EuclideanSpace.single i (1 : ℝ)))
      (e (EuclideanSpace.single j (1 : ℝ)))) := by
    ext i j
    change inner ℝ (D i) (D j) = _
    rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g]
    change g.tensor q (tn (D i)) (tn (D j)) = _
    rw [hDirection,hDirection]
  rw [←hGram]
  exact Matrix.posDef_gram_of_linearIndependent D.linearIndependent

/-- The original native metric trace has its exact inverse-Gram formula in
any actual full tangent basis. No new metric is chosen or extended. -/
theorem same_original_native_trace_in_any_actual_tangent_basis
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (q : M)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) F) :
    (∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      T ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
    let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q
      (e (EuclideanSpace.single i (1 : ℝ)))
      (e (EuclideanSpace.single j (1 : ℝ)))
    ∑ i : Fin 4, ∑ j : Fin 4, gram⁻¹ i j •
      T ![e (EuclideanSpace.single i (1 : ℝ)),e (EuclideanSpace.single j (1 : ℝ))] := by
  let gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q
    (e (EuclideanSpace.single i (1 : ℝ))) (e (EuclideanSpace.single j (1 : ℝ)))
  let PT := PhysicalTangentMetric.PhysicalTangent g q
  let tn := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let D : Module.Basis (Fin 4) ℝ PT :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (e.toLinearEquiv.trans tn.symm)
  have hDirection (i : Fin 4) : tn (D i) = e (EuclideanSpace.single i (1 : ℝ)) := by
    change tn (tn.symm (e (EuclideanSpace.basisFun (Fin 4) ℝ i))) = _
    rw [tn.apply_symm_apply,EuclideanSpace.basisFun_apply]
  have hGram : Matrix.gram ℝ D = gram := by
    ext i j
    change inner ℝ (D i) (D j) = _
    rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g]
    change g.tensor q (tn (D i)) (tn (D j)) = _
    rw [hDirection,hDirection]
  let ortho := CFCMetricReadout.originalMetricONB g q
  have hOrtho (i : Fin 4) : tn (ortho i) = CovariantSobolev.metricFrame g q i := by
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    exact tn.apply_symm_apply _
  let view := PhysicalTangentMetric.PhysicalTangent.physicalTensor g q T
  have h := same_inverse_gram_contracts_to_the_orthonormal_trace ortho D view.toMultilinearMap
  have hPair (v w : PT) : view ![v,w] = T ![tn v,tn w] := by
    change T (fun a : Fin 2 => tn (![v,w] a)) = _
    congr 1
    funext a
    fin_cases a <;> rfl
  calc
    _ = ∑ a : Fin 4, T ![CovariantSobolev.metricFrame g q a,CovariantSobolev.metricFrame g q a] :=
      (actual_metric_frame_trace g q T.toMultilinearMap).symm
    _ = ∑ a : Fin 4, view ![ortho a,ortho a] := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hPair,hOrtho]
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (Matrix.gram ℝ D)⁻¹ i j • view ![D i,D j] := h
    _ = ∑ i : Fin 4, ∑ j : Fin 4, gram⁻¹ i j •
        T ![e (EuclideanSpace.single i (1 : ℝ)),e (EuclideanSpace.single j (1 : ℝ))] := by
      rw [hGram]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hPair,hDirection,hDirection]

/-- This is the literal Gram formula retained by the original atom for its
same linear normalization L. The matrix codomain is explicit, so its inverse
is matrix inverse rather than pointwise inverse. -/
def affineCoverGram (g : Matrix (Fin 4) (Fin 4) ℝ) (L : Model 4 ≃L[ℝ] Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ∑ a : Fin 4, ∑ b : Fin 4,
    (L (EuclideanSpace.single i (1 : ℝ))).ofLp a * g a b *
      (L (EuclideanSpace.single j (1 : ℝ))).ofLp b

theorem same_actual_affine_cover_axes_have_the_retained_pullback_gram
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : Model 4 ≃L[ℝ] Model 4),
    let C := S.atlas.charts s
    let q := ASDAdjoint.coverPoint nu C.chart z
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    (fun i j : Fin 4 => S.metricData.metric.tensor q
      (ASDAdjoint.coverTangent nu C.chart z (L (EuclideanSpace.single i (1 : ℝ))))
      (ASDAdjoint.coverTangent nu C.chart z (L (EuclideanSpace.single j (1 : ℝ))))) =
      affineCoverGram (CovariantSobolev.metricGram gc z.val) L := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s z L C q gc
  let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let M := originalCoverMetricLinear gc z.val
  have hAxes (i j : Fin 4) : M (e i) (e j) = CovariantSobolev.metricGram gc z.val i j := by
    rw [←cover_gram_is_metric_gram]
    rfl
  funext i j
  change S.metricData.metric.tensor q
    (ASDAdjoint.coverTangent nu C.chart z (L (e i)))
    (ASDAdjoint.coverTangent nu C.chart z (L (e j))) = _
  calc
    _ = M (L (e i)) (L (e j)) := by
      rw [original_cover_metric_linear_value]
      exact actual_raw_original_metric_is_same_bundled_cover_pullback S hGeom s z (L (e i)) (L (e j))
    _ = affineCoverGram (CovariantSobolev.metricGram gc z.val) L i j := by
      rw [←coordinate_sum (L (e i)),←coordinate_sum (L (e j))]
      simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      change (∑ a : Fin 4, ∑ b : Fin 4,
        (L (e j)).ofLp b * ((L (e i)).ofLp a * M (e a) (e b))) = _
      simp only [hAxes]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      change (L (e j)).ofLp b * ((L (e i)).ofLp a *
        CovariantSobolev.metricGram gc z.val a b) =
          (L (e i)).ofLp a * CovariantSobolev.metricGram gc z.val a b * (L (e j)).ofLp b
      ring

/-- The actual original native trace is read in the same L-normalized cover
axes, with the literal retained pullback Gram. -/
theorem same_original_native_trace_has_its_actual_affine_cover_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : Model 4 ≃L[ℝ] Model 4),
    let C := S.atlas.charts s
    let q := ASDAdjoint.coverPoint nu C.chart z
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    C.fiberIsometry z
      (∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
        T q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
      ∑ i : Fin 4, ∑ j : Fin 4, (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)⁻¹ i j •
        actualOriginalNativeTensorRawCoverRead S.bundle C 2 T z.val
          ![L (EuclideanSpace.single i (1 : ℝ)),L (EuclideanSpace.single j (1 : ℝ))] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s T z L C q gc
  let e := L.trans (actualOriginalCoverNativeFrameEquiv S hGeom s z)
  have hGram : (fun i j : Fin 4 => S.metricData.metric.tensor q
      (e (EuclideanSpace.single i (1 : ℝ))) (e (EuclideanSpace.single j (1 : ℝ)))) =
      affineCoverGram (CovariantSobolev.metricGram gc z.val) L :=
    same_actual_affine_cover_axes_have_the_retained_pullback_gram S hGeom s z L
  have h := same_original_native_trace_in_any_actual_tangent_basis S.metricData.metric q e (T q)
  have hc := congrArg (C.fiberIsometry z) h
  have hRaw (i j : Fin 4) :
      actualOriginalNativeTensorRawCoverRead S.bundle C 2 T z.val
        ![L (EuclideanSpace.single i (1 : ℝ)),L (EuclideanSpace.single j (1 : ℝ))] =
      C.fiberIsometry z (T q
        ![e (EuclideanSpace.single i (1 : ℝ)),e (EuclideanSpace.single j (1 : ℝ))]) := by
    rw [actual_original_native_tensor_raw_cover_read_apply]
    apply congrArg (C.fiberIsometry z)
    apply congrArg (T q)
    funext a
    fin_cases a <;> rfl
  dsimp only at hc
  rw [hGram] at hc
  simpa only [map_sum,map_smul,hRaw] using hc

/-- Hodge uses the same normalized L axes and their actual orientation sign.
No positivity of det L is assumed. -/
theorem same_original_hodge_has_its_actual_affine_cover_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : Model 4 ≃L[ℝ] Model 4),
    let C := S.atlas.charts s
    let q := ASDAdjoint.coverPoint nu C.chart z
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z (L (EuclideanSpace.single i (1 : ℝ)))
    ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (l : Fin 6),
    ASDGeometry.hodgeAt S.completion S.metricData.metric q T
        ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
      (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) •
        ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
          (affineCoverGram (CovariantSobolev.metricGram gc z.val) L) l j •
            T ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s z L C q gc dir F _ _ T l
  let e := L.trans (actualOriginalCoverNativeFrameEquiv S hGeom s z)
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => S.metricData.metric.tensor q (dir i) (dir j)
  have hPos : A.PosDef := same_actual_tangent_basis_has_its_positive_physical_gram S.metricData.metric q e
  have hA : A = affineCoverGram (CovariantSobolev.metricGram gc z.val) L :=
    same_actual_affine_cover_axes_have_the_retained_pullback_gram S hGeom s z L
  have hv := physical_volume_coefficient_in_actual_axes S.completion S.metricData.metric q e hPos
    (native_ambient_inclusion_orientation_ne_zero S.completion q)
  have hh := hodge_in_physical_axes S.completion S.metricData.metric q e T hPos _ hv l
  change ASDGeometry.hodgeAt S.completion S.metricData.metric q T
      ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
    (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) •
      ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l j •
        T ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] at hh
  rw [hA] at hh
  exact hh

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
