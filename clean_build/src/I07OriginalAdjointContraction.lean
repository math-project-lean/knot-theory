import I07OriginalPhysicalNativePairing
import I07OriginalCoverTransportReadback

/-! Pointwise contraction readback of the original reference adjoint.
The derivative and the first two tensor slots are contracted in the actual
metric. Ordinary charts and the literal normal cover use the same intrinsic
tensor, with their original fibre and tangent transports. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointContraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeMetricTraceBasis
open NativeNormalCoverTangentBasis NativeNormalCoverMetricGram NativeNormalCoverLeviCivita
open NativeAdjointChartIsometry
open NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing
open ActualOrdinaryRankTwoGreen ActualOrdinaryScalarGreen ActualOrdinaryReferenceCoefficients
open ActualOrdinaryNativeCovariant
open I07OriginalPhysicalAdjoint I07OriginalCoverTransportReadback
open I07NativeCovariantCoefficients

section Algebra
variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Fix the third slot without changing the order of the first two slots. -/
def lastSlot (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) W) (v : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) W :=
  nativeTensorFixLast T v

theorem lastSlot_apply (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) W)
    (v a b : E) : lastSlot T v ![a,b] = T ![a,b,v] := by
  change T (Fin.snoc ![a,b] v) = T ![a,b,v]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Fix a first argument using only the original tangent topology. -/
def fixFirst {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => E) W) (a : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => E) W where
  toMultilinearMap := T.toMultilinearMap.curryLeft a
  cont := by
    change Continuous (fun v : Fin p → E => T (Fin.cons a v))
    apply T.cont.comp
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_const
    · exact continuous_apply k

theorem fixFirst_apply {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => E) W)
    (a : E) (v : Fin p → E) : fixFirst T a v = T (Fin.cons a v) := rfl

/-- Contraction of the first two slots, preserving the remaining covector. -/
def firstTwoTrace {n : ℕ} (e : Fin n → E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) W :=
  ∑ k, fixFirst (fixFirst T (e k)) (e k)

theorem firstTwoTrace_apply {n : ℕ} (e : Fin n → E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) W) (v : Fin 1 → E) :
    firstTwoTrace e T v = ∑ k, T ![e k,e k,v 0] := by
  simp only [firstTwoTrace, sum_apply, fixFirst_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext j
  fin_cases j <;> rfl

theorem firstTwoTrace_coordinates {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (e : Fin n → E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) W)
    (v : Fin 1 → E) :
    firstTwoTrace e T v =
      ∑ a, ∑ c, (b.toMatrix e * (b.toMatrix e).transpose) a c • T ![b a,b c,v 0] := by
  let P := b.toMatrix e
  have he (k : Fin n) : e k = ∑ a, P a k • b a := by
    simpa only [P, Module.Basis.toMatrix_apply] using (b.sum_repr (e k)).symm
  let L := lastSlot T (v 0)
  have hL (a c : E) : L ![a,c] = T ![a,c,v 0] := lastSlot_apply T (v 0) a c
  rw [firstTwoTrace_apply]
  calc
    _ = ∑ k, ∑ a, ∑ c, (P a k * P c k) • T ![b a,b c,v 0] := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← hL (e k) (e k)]
      rw [he]
      simp only [actualTwoTensor_sum_left, actualTwoTensor_sum_right,
        actualTwoTensor_smul_left, actualTwoTensor_smul_right,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      rw [mul_comm, hL]
    _ = ∑ a, ∑ c, (∑ k, P a k * P c k) • T ![b a,b c,v 0] := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := rfl

end Algebra

section Metric
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem firstTwoTrace_in_basis (g : SmoothMetric (n := n) M) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace (𝓡 n) x) W)
    (v : Fin 1 → TangentSpace (𝓡 n) x) :
    firstTwoTrace (metricFrame g x) T v =
      ∑ a, ∑ c, ((actualMetricBilinear g x).toMatrix b)⁻¹ a c •
        T ![b a,b c,v 0] := by
  rw [firstTwoTrace_apply]
  simpa only [lastSlot_apply] using
    actualTwoTensor_metricFrame_trace_in_basis g x b (lastSlot T (v 0))

end Metric

section NativeMetric
variable {M : Type*} [TopologicalSpace M] (A : NativeAtlasData M)
  (g : NativeMetricData A) {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The literal frame used by CP5 has its actual inverse-Gram contraction.
No regularity or replacement of that frame is used in this pointwise identity. -/
theorem nativeContractFirstTwo_in_coordinates (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (T : NativeOrdered A.dimension 3 W)
    (v : Fin 1 → A.Model) :
    contractFirstTwo (Geometry.GG37.nativeMetricFrame A g i x) T v =
      ∑ a, ∑ c,
        (KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
          (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i x))⁻¹ a c •
        T ![EuclideanSpace.basisFun (Fin A.dimension) ℝ a,
          EuclideanSpace.basisFun (Fin A.dimension) ℝ c,v 0] := by
  rw [Geometry.GG37.nativeMetricFrame_inverseGram A g i x hx]
  calc
    _ = firstTwoTrace (Geometry.GG37.nativeMetricFrame A g i x) T v := by
      rw [contractFirstTwo_apply, firstTwoTrace_apply]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      funext j
      fin_cases j <;> rfl
    _ = _ := firstTwoTrace_coordinates (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
      (Geometry.GG37.nativeMetricFrame A g i x) T v

end NativeMetric

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The intrinsic contraction of two actual covariant derivatives. -/
def intrinsicContraction (D0 : CovariantTensor S.bundle 1)
    (D2 : CovariantTensor S.bundle 3) : CovariantTensor S.bundle 1 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  exact fun x => -D0 x - firstTwoTrace (metricFrame S.metricData.metric x) (D2 x)

theorem intrinsicContraction_apply (D0 : CovariantTensor S.bundle 1)
    (D2 : CovariantTensor S.bundle 3) (x : ASDGeometry.Complement S.completion)
    (v : Fin 1 → TangentSpace (𝓡 4) x) :
    intrinsicContraction S D0 D2 x v = -D0 x v -
      ∑ k, D2 x ![metricFrame S.metricData.metric x k,
        metricFrame S.metricData.metric x k,v 0] := by
  simp only [intrinsicContraction, sub_apply, neg_apply, firstTwoTrace_apply]

theorem intrinsicContraction_ordinary (q : ASDGeometry.Complement S.completion)
    (D0 : CovariantTensor S.bundle 1) (D2 : CovariantTensor S.bundle 3)
    (z : Model 4)
    (hz : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) (e : Fin 4) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    ordinaryTensorCoefficient S q (intrinsicContraction S D0 D2) (fun _ => e) z =
      -ordinaryTensorCoefficient S q D0 (fun _ => e) z -
        ∑ a, ∑ c, ordinaryInverseMetric S.metricData.metric q z a c •
          ordinaryTensorCoefficient S q D2 ![a,c,e] z := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let x := (extChartAt (𝓡 4) q).symm z
  rw [ordinaryTensorCoefficient_isometry S q (intrinsicContraction S D0 D2) _ z hz]
  change (chartIsometry S.bundle S.adjoint q x hz.2)
    (-D0 x (fun _ => chartFrame q z e) -
      firstTwoTrace (metricFrame S.metricData.metric x) (D2 x) (fun _ => chartFrame q z e)) = _
  rw [firstTwoTrace_in_basis S.metricData.metric x (actualFixedChartTangentBasis q z hz.1),
    actualFixedChartTangentBasis_gram]
  simp only [map_sub, map_neg, map_sum, map_smul]
  rw [ordinaryTensorCoefficient_isometry S q D0 (fun _ => e) z hz]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [ordinaryTensorCoefficient_isometry S q D2 ![a,c,e] z hz]
  rw [actualFixedChartTangentBasis_apply, actualFixedChartTangentBasis_apply]
  congr 3
  funext j
  fin_cases j <;> rfl

/-- The existing ordinary-chart formal adjoint is precisely the intrinsic
metric contraction of the SAME original native reference derivatives. -/
theorem referenceAdjoint_eq_intrinsicContraction
    (q : ASDGeometry.Complement S.completion)
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (hf0 : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel f0)
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel F)
    (z : Model 4)
    (hz : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) (e : Fin 4) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    referenceAdjoint S q (ordinaryTensorCoefficient S q f0 Fin.elim0)
      (fun c d => ordinaryTensorCoefficient S q F ![c,d]) z e =
      ordinaryTensorCoefficient S q
        (intrinsicContraction S
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val f0 hf0)
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val F hF))
        (fun _ => e) z := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  rw [referenceAdjoint_actualTests S q f0 F hf0 hF z hz e,
    intrinsicContraction_ordinary S q _ _ z hz e]

/-- The same intrinsic adjoint contraction in the literal original cover.
All three tensor slots use the original covering tangent map, and the colour
factor is the original fibre isometry. -/
theorem intrinsicContraction_cover_coordinates (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (D0 : CovariantTensor S.bundle 1)
    (D2 : CovariantTensor S.bundle 3)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin 1 → Model 4) :
    coverTensorReadout S s (intrinsicContraction S D0 D2) z v =
      -coverTensorReadout S s D0 z v -
        ∑ a, ∑ c,
          (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) z.val)⁻¹ a c •
          coverTensorReadout S s D2 z
            ![EuclideanSpace.basisFun (Fin 4) ℝ a,
              EuclideanSpace.basisFun (Fin 4) ℝ c,v 0] := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let x := coverPoint nu (S.atlas.charts s).chart z
  let L := coverTangent nu (S.atlas.charts s).chart z
  let I := (S.atlas.charts s).fiberIsometry z
  rw [coverTensorReadout_apply]
  change I (-D0 x (fun j => L (v j)) -
    firstTwoTrace (metricFrame S.metricData.metric x) (D2 x) (fun j => L (v j))) = _
  rw [firstTwoTrace_in_basis S.metricData.metric x (actualAtlasCoverTangentBasis S hS s z),
    actualAtlasCoverTangentBasis_gram]
  simp only [map_sub, map_neg, map_sum, map_smul]
  rw [coverTensorReadout_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [coverTensorReadout_apply, actualAtlasCoverTangentBasis_apply,
    actualAtlasCoverTangentBasis_apply]
  congr 3
  funext j
  fin_cases j <;> rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointContraction
