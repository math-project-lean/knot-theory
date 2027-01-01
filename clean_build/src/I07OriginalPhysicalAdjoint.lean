import KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceGreen
import KnotHolonomy.ContractRevision20261030.ActualNativeSelfDualPairing

/-!
The original reference formal adjoint in the genuine scalar/self-dual target
normalization used by I02/I06.  That target has one half of the ordered
rank-two inner product.  Consequently the rank-two contraction below has
coefficient ONE.  The historical full-ordered Green integrand has coefficient
two; its use with the half-scaled two-form test is proved explicitly below.
All geometry, reference connection, Christoffel symbols, density and charts
are the original ones supplied by the SAME ASDSetup.Raw S.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace I07OriginalPhysicalAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryReferenceCoefficients ActualOrdinaryNativeCovariant
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen
open ActualOrdinaryReferenceGreen
open KnotHolonomy.ContractRevision20261030.ActualNativeSelfDualPairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- Actual original reference formal-adjoint value in ordinary chart components.
Its argument F is the raw genuine self-dual target tensor, with no factor two. -/
def referenceAdjoint (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → AdjointModel) (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (z : Model 4) (e : Fin 4) : AdjointModel := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  exact -ordinaryScalarDerivative (actualOrdinaryReferenceCoefficients S q) f e z -
    ∑ a : Fin 4, ∑ c : Fin 4, ordinaryInverseMetric S.metricData.metric q z a c •
      ordinaryTwoDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) F a c e z

/-- Physical source pairing, including the original positive metric density. -/
def physicalOnePairing (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (v : Fin 4 → AdjointModel) (z : Model 4) : ℝ := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  exact ordinaryVolumeDensity S.metricData.metric q z *
    ∑ b : Fin 4, ∑ e : Fin 4, ordinaryInverseMetric S.metricData.metric q z b e *
      inner ℝ (u b z) (v e)

/-- Original primal pairing with the genuine half-ordered self-dual norm. -/
def genuinePrimalPairing (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  exact ordinaryScalarFirstPairing S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) u f z +
    ordinaryRankTwoFirstPairing S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) u F z

/-- The genuine-half target transpose integrand. -/
def genuineTransposePairing (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  exact -(ordinaryScalarSecondPairing S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) u f z +
    ordinaryRankTwoSecondPairing S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) u F z)

private theorem four_sum_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ b, ∑ e, ∑ a, ∑ c, f b e a c) = ∑ a, ∑ c, ∑ b, ∑ e, f b e a c := by
  calc
    _ = ∑ p : Fin 4 × Fin 4, ∑ r : Fin 4 × Fin 4, f p.1 p.2 r.1 r.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ r : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4, f p.1 p.2 r.1 r.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

private theorem inverseMetric_symm (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (i j : Fin 4) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    ordinaryInverseMetric S.metricData.metric q z j i =
      ordinaryInverseMetric S.metricData.metric q z i j := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  have h : (chartMetric S.metricData.metric q z).IsSymm := by
    ext a b
    exact chartMetric_symmetric S.metricData.metric q z b a
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) h.inv

/-- Riesz readout in the ORIGINAL metric, not a Euclidean transpose of an
arbitrary localization frame.  No differentiability assumption is needed
for this exact pointwise expansion of the differential expression. -/
theorem physicalPairing_eq_genuineTranspose
    (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) :
    physicalOnePairing S q u (referenceAdjoint S q f F z) z =
      genuineTransposePairing S q u f F z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  let H := ordinaryInverseMetric S.metricData.metric q z
  let B := actualOrdinaryReferenceCoefficients S q
  have hscalar : (∑ b : Fin 4, ∑ e : Fin 4, H b e *
      inner ℝ (u b z) (ordinaryScalarDerivative B f e z)) =
      ∑ a : Fin 4, ∑ b : Fin 4, H a b *
        inner ℝ (u b z) (ordinaryScalarDerivative B f a z) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show H b a = H a b from inverseMetric_symm S q z a b]
  have htwo : (∑ b : Fin 4, ∑ e : Fin 4, H b e * inner ℝ (u b z)
      (∑ a : Fin 4, ∑ c : Fin 4, H a c • ordinaryTwoDerivative S.metricData.metric q B F a c e z)) =
      ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ e : Fin 4,
        (H a c * H b e) * inner ℝ (u b z) (ordinaryTwoDerivative S.metricData.metric q B F a c e z) := by
    simp only [inner_sum, real_inner_smul_right, Finset.mul_sum]
    rw [four_sum_swap]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro e _
    ring
  change ordinaryVolumeDensity S.metricData.metric q z *
      (∑ b : Fin 4, ∑ e : Fin 4, H b e * inner ℝ (u b z)
        (-ordinaryScalarDerivative B f e z -
          ∑ a : Fin 4, ∑ c : Fin 4, H a c • ordinaryTwoDerivative S.metricData.metric q B F a c e z)) = _
  simp only [inner_sub_right, inner_neg_right, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hscalar, htwo]
  dsimp only [genuineTransposePairing, ordinaryScalarSecondPairing,
    ordinaryRankTwoSecondPairing, H, B]
  ring

/-- Compact Green identity for the SAME original reference connection, genuine
half-ordered target pairing and original physical density. -/
theorem referenceAdjoint_compactGreen
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hf : ContDiff ℝ ∞ f)
    (hF : ∀ c d, ContDiff ℝ ∞ (F c d))
    (hfs : tsupport f ⊆ P) (hFs : ∀ c d, tsupport (F c d) ⊆ P) :
    IntegrableOn (fun z => physicalOnePairing S q u (referenceAdjoint S q f F z) z) P ∧
      IntegrableOn (genuinePrimalPairing S q u f F) P ∧
      (∫ z in P, physicalOnePairing S q u (referenceAdjoint S q f F z) z) =
        ∫ z in P, genuinePrimalPairing S q u f F z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  have hB := (actualOrdinaryReferenceCoefficients_contDiffOn S q).continuousOn.mono hPQ
  have hskew (z : Model 4) (hz : z ∈ P) (x y : AdjointModel) (w : Model 4) :=
    actualOrdinaryReferenceCoefficients_skew S q z (hPQ hz) w x y
  have htarget : P ⊆ (extChartAt (𝓡 4) q).target := fun z hz => (hPQ hz).1
  have hs := ordinaryScalarGreen_compact_integral S.metricData.metric q
    (actualOrdinaryReferenceCoefficients S q) P hP htarget hB hskew u f hu hf hfs
  have ht := ordinaryRankTwoGreen_compact_integral S.metricData.metric q
    (actualOrdinaryReferenceCoefficients S q) P hP htarget hB hskew u F hu hF hFs
  simp_rw [physicalPairing_eq_genuineTranspose]
  dsimp only [genuineTransposePairing,genuinePrimalPairing]
  refine ⟨(hs.2.1.add ht.2.1).neg,hs.1.add ht.1,?_⟩
  rw [integral_neg,integral_add hs.2.1 ht.2.1,
    integral_add hs.1 ht.1,hs.2.2,ht.2.2]
  ring


/-- The literal half in the genuine target norm cancels precisely the
factor two in the original ordered self-dual-output pairing. -/
theorem genuineTargetPairing_eq_metric
    (T : CovariantTensor S.bundle 2) (b : CovariantTensor S.bundle 0)
    (F : ASDClosedGraph.TwoForm S.bundle) (x : ASDGeometry.Complement S.completion)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x) :
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast.nativeTensorTraceLast S.metricData.metric T) x)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b x) +
    (1/2 : ℝ) * inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) x)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun y => (F y).toContinuousMultilinearMap) x) =
    inner ℝ (∑ i : Fin 4, T x ![metricFrame S.metricData.metric x i,
      metricFrame S.metricData.metric x i]) (b x ![]) +
      ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ
        (T x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x j])
        (F x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x j]) := by
  rw [actualNativeTraceOutput_inner, actualNativeSelfDualOutput_inner S T F x hF,
    KnotHolonomy.ContractRevision20261030.ActualNativeCoefficientInner.actualNativeTwoTensorCoefficient_inner]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  ring

/-- Direct supply of genuine original smooth scalar and two-tensor tests.
Both differentiated terms are the SAME original native covariant derivative,
with its exact ordinary-chart coefficient theorem. -/
theorem referenceAdjoint_actualTests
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
      -ordinaryTensorCoefficient S q
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val f0 hf0)
        (fun _ => e) z -
        ∑ a : Fin 4, ∑ c : Fin 4, ordinaryInverseMetric S.metricData.metric q z a c •
          ordinaryTensorCoefficient S q
            (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val F hF)
            ![a,c,e] z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  simp only [referenceAdjoint, actualOrdinaryNativeZero_coefficient S q f0 hf0 e z hz,
    actualOrdinaryNativeTwo_coefficient S q F hF _ _ _ z hz]


/-- Linearity of the actual original rank-two covariant derivative under a
constant target normalization.  Both Levi-Civita slots remain present. -/
theorem ordinaryTwoDerivative_const_smul
    (q : ASDGeometry.Complement S.completion)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4)
    (hF : ∀ c d, DifferentiableAt ℝ (F c d) z) (k : ℝ) (a c d : Fin 4) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    ordinaryTwoDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
      (fun c d z => k • F c d z) a c d z =
      k • ordinaryTwoDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) F a c d z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  have hd : fderiv ℝ (fun y => k • F c d y) z = k • fderiv ℝ (F c d) z :=
    fderiv_const_smul (hF c d) k
  simp only [ordinaryTwoDerivative,hd,smul_apply,map_smul,
    smul_sub,smul_add,Finset.smul_sum,smul_comm k]

/-- Exact normalization bridge to the verified original full-ordered transpose.
The doubled target here is explicit; it is never substituted for the I06 input. -/
theorem genuineTranspose_doubled_eq_original
    (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4)
    (hF : ∀ c d, DifferentiableAt ℝ (F c d) z) :
    genuineTransposePairing S q u f (fun c d y => (2:ℝ) • F c d y) z =
      actualOrdinaryWeightedTranspose S q u f F z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  simp only [genuineTransposePairing,actualOrdinaryWeightedTranspose,
    ordinaryRankTwoSecondPairing,ordinaryTwoDerivative_const_smul S q F z hF,
    real_inner_smul_right]
  simp_rw [← mul_assoc, mul_comm _ (2:ℝ), mul_assoc]
  simp only [←Finset.mul_sum]
  ring

/-- SAME original physical scalar weight pulled back by the original chart. -/
def physicalWeight (q : ASDGeometry.Complement S.completion) (z : Model 4) : ℝ := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  exact S.weight ((extChartAt (𝓡 4) q).symm z)

/-- The adjoint direction of the original primal conjugation phi^{-1} P0 phi.
The physical weight occurs once, with phi on output and phi^{-1} on input. -/
def weightedReferenceAdjoint (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → AdjointModel) (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (z : Model 4) (e : Fin 4) : AdjointModel :=
  physicalWeight S q z • referenceAdjoint S q
    (fun y => (physicalWeight S q y)⁻¹ • f y)
    (fun c d y => (physicalWeight S q y)⁻¹ • F c d y) z e

/-- Pointwise physical pairing transports with precisely the original weight
and its adjoint direction; no isometry of the I06 frames is asserted. -/
theorem weightedReferenceAdjoint_pairing
    (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) :
    physicalOnePairing S q u (weightedReferenceAdjoint S q f F z) z =
      genuineTransposePairing S q (fun b y => physicalWeight S q y • u b y)
        (fun y => (physicalWeight S q y)⁻¹ • f y)
        (fun c d y => (physicalWeight S q y)⁻¹ • F c d y) z := by
  rw [←physicalPairing_eq_genuineTranspose]
  simp only [physicalOnePairing,weightedReferenceAdjoint,real_inner_smul_left,
    real_inner_smul_right]


/-- The primal side of the original scalar conjugation, tested in the same
physical pairing.  The input is multiplied by phi and the target test by
phi^{-1}, exactly the primal phi^{-1} P0 phi convention. -/
def weightedPrimalPairing (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ :=
  genuinePrimalPairing S q (fun b y => physicalWeight S q y • u b y)
    (fun y => (physicalWeight S q y)⁻¹ • f y)
    (fun c d y => (physicalWeight S q y)⁻¹ • F c d y) z

/-- Narrow smooth compact-test formal-adjoint identity with the original
physical weight, density, scalar sign and genuine half-SD normalization.
Smoothness and support assumptions concern the explicit actual test functions;
no operator identity, estimate, or downstream conclusion is assumed. -/
theorem weightedReferenceAdjoint_compactGreen
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (hu : ∀ b, ContDiff ℝ ∞ (fun y => physicalWeight S q y • u b y))
    (hf : ContDiff ℝ ∞ (fun y => (physicalWeight S q y)⁻¹ • f y))
    (hF : ∀ c d, ContDiff ℝ ∞ (fun y => (physicalWeight S q y)⁻¹ • F c d y))
    (hfs : tsupport (fun y => (physicalWeight S q y)⁻¹ • f y) ⊆ P)
    (hFs : ∀ c d, tsupport (fun y => (physicalWeight S q y)⁻¹ • F c d y) ⊆ P) :
    IntegrableOn (fun z => physicalOnePairing S q u (weightedReferenceAdjoint S q f F z) z) P ∧
      IntegrableOn (weightedPrimalPairing S q u f F) P ∧
      (∫ z in P, physicalOnePairing S q u (weightedReferenceAdjoint S q f F z) z) =
        ∫ z in P, weightedPrimalPairing S q u f F z := by
  have h := referenceAdjoint_compactGreen S q P hP hPQ
    (fun b y => physicalWeight S q y • u b y)
    (fun y => (physicalWeight S q y)⁻¹ • f y)
    (fun c d y => (physicalWeight S q y)⁻¹ • F c d y) hu hf hF hfs hFs
  simp_rw [physicalPairing_eq_genuineTranspose] at h
  unfold weightedPrimalPairing
  simpa only [weightedReferenceAdjoint_pairing] using h

end I07OriginalPhysicalAdjoint
end
