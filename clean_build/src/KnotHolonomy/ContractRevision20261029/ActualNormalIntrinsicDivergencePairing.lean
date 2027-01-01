import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicPairing
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates

/-! The actual first-two-slot covariant divergence pairing is expressed
in the original normal inverse Gram matrix. Both contracted derivative
slots and the remaining one-form slot are retained. Only finite
multilinearity and the already proved actual metric basis formulas enter. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicDivergencePairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeMetricTraceBasis NativeTensorTraceLast
open NativeNormalCoverTangentBasis NativeNormalCoverMetricGram NativeCanonicalNormalTensor
open NativeProductEndTangentBasis NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualSupportedEndSuspension ActualNormalIntrinsicPairing

section Finite
variable {I R : Type*} [Fintype I] [AddCommMonoid R]

theorem actualSum_finOne (f : (Fin 1 → I) → R) :
    (∑ v : Fin 1 → I, f v) = ∑ i : I, f (fun _ => i) := by
  have h := nativeSum_snoc (p := 0) f
  have he (i : I) : Fin.snoc (Fin.elim0 : Fin 0 → I) i = (fun _ : Fin 1 => i) := by
    funext j
    fin_cases j
    rfl
  have h0 : (default : Fin 0 → I) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [Fintype.sum_unique,h0,he] using h
end Finite

section TraceForm
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def actualFirstTwoTraceOneForm (e : Fin 4 → V)
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) W :=
  ContinuousMultilinearMap.ofSubsingleton ℝ V W (0 : Fin 1)
    (∑ d : Fin 4, J.toContinuousLinearMap ![e d,e d,0] (2 : Fin 3))

theorem actualFirstTwoTraceOneForm_apply (e : Fin 4 → V)
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) W) (v : Fin 1 → V) :
    actualFirstTwoTraceOneForm e J v = ∑ d : Fin 4, J ![e d,e d,v 0] := by
  classical
  have hu (d : Fin 4) : Function.update ![e d,e d,(0 : V)] (2 : Fin 3) (v 0) =
      ![e d,e d,v 0] := by
    funext i
    fin_cases i <;> simp
  simp only [actualFirstTwoTraceOneForm,ContinuousMultilinearMap.ofSubsingleton_apply_apply,
    ContinuousLinearMap.sum_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply,hu]

theorem actualSnoc_two (a b c : V) : Fin.snoc ![a,b] c = ![a,b,c] := by
  funext i
  fin_cases i <;> rfl
end TraceForm

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualEndFrame_oneform_pairing_in_basis
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (T U : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (Fiber S.bundle q)) :
    (∑ i : Fin 4,
      inner ℝ (T (fun _ => actualParallelEndFrame S.completion nu z0 side anchor i q))
        (U (fun _ => actualParallelEndFrame S.completion nu z0 side anchor i q))) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ((actualMetricBilinear S.metricData.metric q).toMatrix b)⁻¹ i j *
          inner ℝ (T (fun _ => b i)) (U (fun _ => b j)) := by
  simpa only [actualSum_finOne,Fin.prod_univ_one] using
    actualEndFrame_tensor_pairing_in_basis S hS z0 side anchor q hq b T U

include hS in
theorem actualEndFrame_trace_in_basis
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (Fiber S.bundle q)) :
    (∑ d : Fin 4, T ![actualParallelEndFrame S.completion nu z0 side anchor d q,
      actualParallelEndFrame S.completion nu z0 side anchor d q]) =
      ∑ a : Fin 4, ∑ c : Fin 4, ((actualMetricBilinear S.metricData.metric q).toMatrix b)⁻¹ a c • T ![b a,b c] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨r,ht,rfl⟩ := hq
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (r.1.val,r.2)).mpr r.1.property
  let eb := actualProductEndTangentBasis S.completion nu z0 side (r.1.val,r.2) hp S.metricData hS.metric ht
  have hGram : (actualMetricBilinear S.metricData.metric (nativeProductEndPoint S.completion side r)).toMatrix eb = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change S.metricData.metric.tensor _ (eb i) (eb j) = _
    simp only [eb,actualProductEndTangentBasis_apply,Matrix.one_apply]
    exact actualProductEndFrame_metric S.completion nu z0 side (r.1.val,r.2) hp S.metricData hS.metric ht i j
  have hE := actualTwoTensor_metricFrame_trace_in_basis S.metricData.metric
    (nativeProductEndPoint S.completion side r) eb T
  erw [hGram,inv_one] at hE
  simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hE
  have hB := actualTwoTensor_metricFrame_trace_in_basis S.metricData.metric
    (nativeProductEndPoint S.completion side r) b T
  rw [hE] at hB
  have he (i : Fin 4) : eb i = actualParallelEndFrame S.completion nu z0 side anchor i
      (nativeProductEndPoint S.completion side r) := by
    dsimp only [eb]
    erw [actualProductEndTangentBasis_apply,actualParallelEndFrame_atPoint]
  refine Eq.trans ?_ hB
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v => T ![v,v]) (he i).symm

include hS in
theorem actualEndFrame_firstTwoTrace_pairing_in_basis
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (Fiber S.bundle q))
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace (𝓡 4) q) (Fiber S.bundle q)) :
    let e := fun i => actualParallelEndFrame S.completion nu z0 side anchor i q
    let H := ((actualMetricBilinear S.metricData.metric q).toMatrix b)⁻¹
    (∑ i : Fin 4, inner ℝ (T (fun _ => e i)) (∑ d : Fin 4, J ![e d,e d,e i])) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
        (H i j * H a c) * inner ℝ (T (fun _ => b i)) (J ![b a,b c,b j]) := by
  dsimp only
  let e := fun i => actualParallelEndFrame S.completion nu z0 side anchor i q
  have hP := actualEndFrame_oneform_pairing_in_basis S hS z0 side anchor q hq b T
    (actualFirstTwoTraceOneForm e J)
  simp only [actualFirstTwoTraceOneForm_apply] at hP
  have htrace (j : Fin 4) : (∑ d : Fin 4, J ![e d,e d,b j]) =
      ∑ a : Fin 4, ∑ c : Fin 4,
        ((actualMetricBilinear S.metricData.metric q).toMatrix b)⁻¹ a c • J ![b a,b c,b j] := by
    have h := actualEndFrame_trace_in_basis S hS z0 side anchor q hq b (nativeTensorFixLast J (b j))
    simpa only [nativeTensorFixLast_apply,actualSnoc_two] using h
  simp_rw [htrace] at hP
  simpa only [inner_sum,real_inner_smul_right,Finset.mul_sum,← mul_assoc] using hP

include hS in
theorem actualEndFrame_firstTwoTrace_pairing_normal
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (T : CovariantTensor S.bundle 1) (J : CovariantTensor S.bundle 3) :
    let q := coverPoint nu (S.atlas.charts s).chart z
    let e := fun i => actualParallelEndFrame S.completion nu z0 side anchor i q
    let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹
    (∑ i : Fin 4, inner ℝ (T q (fun _ => e i)) (∑ d : Fin 4, J q ![e d,e d,e i])) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
        (H i j * H a c) * inner ℝ
          (nativeNormalTensorPullback S s T z.val (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
          (nativeNormalTensorPullback S s J z.val
            ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ c,
              EuclideanSpace.basisFun (Fin 4) ℝ j]) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  dsimp only
  rw [actualEndFrame_firstTwoTrace_pairing_in_basis S hS z0 side anchor _ hztail
    (actualAtlasCoverTangentBasis S hS s z),actualAtlasCoverTangentBasis_gram]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  rw [nativeNormalTensorPullback_offAxis,nativeNormalTensorPullback_offAxis,
    LinearIsometryEquiv.inner_map_map]
  congr 1
  apply congrArg (J (coverPoint nu (S.atlas.charts s).chart z))
  funext k
  fin_cases k <;> rfl

#print axioms actualFirstTwoTraceOneForm_apply
#print axioms actualEndFrame_oneform_pairing_in_basis
#print axioms actualEndFrame_trace_in_basis
#print axioms actualEndFrame_firstTwoTrace_pairing_normal
end KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicDivergencePairing
end
