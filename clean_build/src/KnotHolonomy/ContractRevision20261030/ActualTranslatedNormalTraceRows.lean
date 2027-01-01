import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetNorm
import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary
import KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast

/-!
SOURCE_ONLY: no elaboration, native execution or axiom inspection.

The scalar part of the translated physical output is identified with
the original fixed normal principal readout. The parameter basis is
constructed from the differential of the actual physical translation;
its Gram is the original full-cover Gram by the existing metric theorem.
No translation invariance of a Raw atlas, preferred frame, or physical
tensor is assumed. The input is any physical two-tensor.

The genuine scalar minus sign is included in the last theorem. This
does not assert the self-dual part: that part additionally requires the
actual signed orientation density under translation, not just Gram
equality. It also does not pass a rough pair's weak PDE to this chart.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalTraceRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeEndReferenceCalculus PositiveWeightSupply NativeTranslatedCoverGradient
open NativeRiemannianParameterGram NativeCovariantCalculus NativeMetricCoordinates
open NativeMetricPullbackTensorNorm NativeMetricTraceBasis NativeTensorTraceLast
open NativeNormalCoverMetricGram NativeNormalCoverMetricRegularity
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalTensorJet ActualTranslatedNormalJetNorm
open ActualNormalPhysicalFourRowDictionary ActualFrozenTwoTensorTrace ActualNormalCoulombCoefficients

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- Exact physical scalar trace in the SAME translated tangent basis.
This equality is algebraic and permits rough physical tensor values. -/
theorem actualTranslatedNormalTrace_cover
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q0 : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeTensorTraceLast S.metricData.metric T) z.val ![] =
      ∑ i : Fin 4, ∑ j : Fin 4, (nativeNormalCoverGram S s z.val)⁻¹ i j •
        actualTranslatedNormalTensor S side anchor c hc q0 s T z.val
          ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let F := nativeTranslatedCoverBase S side anchor c hc q0 s
  let L := actualParameterTangent S.completion F z.val
  let I := actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hL : Bijective L.toLinearMap := actualMetricPullback_bijective_of_positive
    S.metricData.metric (F z.val) L.toLinearMap (by
      intro v hv
      change 0 < S.metricData.metric.tensor (F z.val) (L v) (L v)
      rw [actualTranslatedNormal_parameter_metric S hS side anchor c hc q0 s z hend ht v v]
      exact actualCoverMetricTensor_positive nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val v hv)
  let b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (F z.val)) :=
    e.toBasis.map (LinearEquiv.ofBijective L.toLinearMap hL)
  have hb (i : Fin 4) : b i = L (e i) := rfl
  have hgram : (actualMetricBilinear S.metricData.metric (F z.val)).toMatrix b =
      nativeNormalCoverGram S s z.val := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,hb,hb]
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j)
      (nativeTranslatedCoverBase_gram_eq S hS side anchor c hc q0 s z hend ht)
  have htrace := actualTwoTensor_metricFrame_trace_in_basis S.metricData.metric
    (F z.val) b (T (F z.val))
  rw [hgram] at htrace
  have hzero (a : Fin 0 → TangentSpace (𝓡 4) (F z.val)) :
      nativeTensorTraceLast S.metricData.metric T (F z.val) a =
        ∑ i : Fin 4, T (F z.val)
          ![metricFrame S.metricData.metric (F z.val) i,metricFrame S.metricData.metric (F z.val) i] := by
    rw [nativeTensorTraceLast_zero]
    simp only [actualMetricTraceTensor,ContinuousMultilinearMap.constOfIsEmpty_apply,
      actualTwoTensor_trace_eq_metricFrame]
  have hslot (i j : Fin 4) :
      actualTranslatedNormalTensor S side anchor c hc q0 s T z.val ![e i,e j] =
        I (T (F z.val) ![L (e i),L (e j)]) := by
    change I (T (F z.val) (fun k : Fin 2 => L (![e i,e j] k))) = _
    rw [nativeTrace_twoTuple_map]
  change I (nativeTensorTraceLast S.metricData.metric T (F z.val)
    (fun i : Fin 0 => L (![] i))) = _
  rw [hzero]
  have hs := congrArg I htrace
  simp only [map_sum,map_smul,hb] at hs
  rw [map_sum]
  refine hs.trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun a => (nativeNormalCoverGram S s z.val)⁻¹ i j • a) (hslot i j).symm

include hS in
/-- The trace uses the same one frozen inverse-Gram matrix, with both
actual translated tangent slots retained. No shift enters the matrix. -/
theorem actualTranslatedNormalTrace_frozen
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q0 : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeTensorTraceLast S.metricData.metric T) z.val ![] =
      normalFourJetReadout S s z0 z.val
        (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s T z.val
          ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j]) 0 := by
  rw [actualTranslatedNormalTrace_cover S hS side anchor c hc q0 s T z hend ht]
  change (∑ i : Fin 4, ∑ j : Fin 4, (nativeNormalCoverGram S s z.val)⁻¹ i j •
    actualTranslatedNormalTensor S side anchor c hc q0 s T z.val
      ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j]) = _
  exact twoTensor_trace_fixed_frame (actualTranslatedNormalTensor S side anchor c hc q0 s T z.val)
    (EuclideanSpace.basisFun (Fin 4) ℝ) (nativeNormalCoverGram S s z.val)⁻¹
    (nativeNormalFrozenFrameMatrix S s z0) (nativeNormalFrozenFrameInverse S s z0)
    (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).1

include hS in
/-- The scalar sign is the actual minus trace from the genuine target
convention. The SD2 rows require their separate orientation identity. -/
theorem actualTranslatedNormalTrace_signed_row
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q0 : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    -(actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeTensorTraceLast S.metricData.metric T) z.val ![]) =
      actualCoulombTargetSign 0 • normalFourJetReadout S s z0 z.val
        (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s T z.val
          ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j]) 0 := by
  rw [actualTranslatedNormalTrace_frozen S hS side anchor c hc q0 s z0 hz0 T z hend ht]
  simp only [actualCoulombTargetSign,ite_true,neg_one_smul]

#print axioms actualTranslatedNormalTrace_cover
#print axioms actualTranslatedNormalTrace_frozen
#print axioms actualTranslatedNormalTrace_signed_row

end KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalTraceRows
end
