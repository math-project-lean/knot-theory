import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDIndexKeepsItsSameMeasuredBackground

universe u

def ExpectedOriginalASDIndexKeepsItsSameMeasuredBackground : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    (∀ (a : S.Configuration) (r t : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E J S.atlas g μ A D S.order a r →
      ASDLinearization.RepresentsBackground E J S.atlas g μ A D S.order a t →
      ∀ᵐ q ∂μ, r q = t q) ∧
    (∀ (m : ℕ) (φ : ASDGeometry.Complement G → ℝ),
      (∀ (r t : ASDAdjoint.CovariantTensor E 1), (∀ᵐ q ∂μ, r q = t q) →
        ASDLinearization.CoreGraph E J S.atlas g μ A D m φ r =
          ASDLinearization.CoreGraph E J S.atlas g μ A D m φ t) ∧
      ASDLinearization.RepresentativeIndependenceGoal E J S.atlas g μ A D m φ) ∧
    (∀ (a : S.Configuration) (r : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E J S.atlas g μ A D S.order a r →
      (ASDLinearization.FredholmGoal E J S.atlas g μ A D S.order S.weight r →
        ASDLinearization.CompletedFredholmGoal E J S.atlas g μ A D S.order S.weight a) ∧
      (∀ i : ℤ, ASDLinearization.IndexRelation E J S.atlas g μ A D S.order S.weight r i →
        S.IndexRelation a i))

open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent

/-- The unit-weight coefficient readout of the same completed configuration
determines its physical adjoint one-form almost everywhere. -/
private theorem same_background_representatives_ae
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : S.Configuration)
    (r t : ASDAdjoint.CovariantTensor S.bundle 1)
    (hr : ASDLinearization.RepresentsBackground S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order a r)
    (ht : ASDLinearization.RepresentsBackground S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order a t) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ᵐ q ∂S.measure, r q = t q := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  change ∀ᵐ q ∂μ, r q = t q
  unfold ASDLinearization.RepresentsBackground ASDDomains.PhysicalRealization at hr ht
  filter_upwards [hr, ht] with q hrq htq
  have hread :
      originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q
        ASDDomains.coefficientBasis (r q) =
      originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q
        ASDDomains.coefficientBasis (t q) := by
    simpa only [CovariantWeakSobolev.weightedTensor, originalTensorReadout_full_value, one_mul]
      using hrq.trans htq.symm
  let B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (originalMetricONB g q).toBasis.map (toNative g q)
  have hB (i : Fin 4) : B i = CovariantSobolev.metricFrame g q i := by
    simp [B, originalMetricONB_full_value]
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 1 => B)
  intro slots
  let isometry := originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q
    ASDDomains.coefficientBasis
  apply isometry.injective
  change isometry (r q (fun j => B (slots j))) = isometry (t q (fun j => B (slots j)))
  simp only [hB]
  have hValue := originalFiberIsometry_full_value (n := 4) (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  refine Eq.trans (congrFun hValue _) (Eq.trans ?_ (congrFun hValue _).symm)
  apply congrArg (WithLp.toLp 2)
  funext i
  have hi := congrArg
    (fun z : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension) =>
      z (slots, i)) hread
  simpa only [originalTensorReadout_full_value] using hi

/-- At a point of equality the background enters the original native action
through its two literal evaluations in the commutator. -/
private theorem covariant_action_eq_at
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (r t b : ASDAdjoint.CovariantTensor S.bundle 1)
    (q : ASDGeometry.Complement S.completion) (hq : r q = t q)
    (X Y : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q) :
    ASDLinearization.covariantAction S.bundle S.adjoint S.metricData.metric S.reference
        S.nativeAdjoint r b q X Y s =
      ASDLinearization.covariantAction S.bundle S.adjoint S.metricData.metric S.reference
        S.nativeAdjoint t b q X Y s := by
  unfold ASDLinearization.covariantAction
  rw [hq]

/-- Reuse the input, target representatives and exterior form from the same
core graph witness. Their defining equations survive the a.e. change. -/
private theorem core_graph_subset_of_background_ae
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (m : ℕ)
    (φ : ASDGeometry.Complement S.completion → ℝ)
    (r t : ASDAdjoint.CovariantTensor S.bundle 1)
    (h : letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
      ∀ᵐ q ∂S.measure, r q = t q) :
    ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m φ r ⊆
      ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m φ t := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro uv huv
  rcases huv with ⟨b, u0, u2, r0, r2, F, hSource, hTarget, hTargetSet, hReal0, hReal2,
    hExterior, hScalar, hSelfDual⟩
  let v := ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint m φ b
  refine ⟨b, u0, u2, r0, r2, F, hSource, hTarget, hTargetSet, hReal0, hReal2,
    ?_, ?_, hSelfDual⟩
  · unfold ASDLinearization.ExteriorDerivativeRepresents at hExterior ⊢
    filter_upwards [h, hExterior] with q hq hExteriorq
    intro X Y s
    rw [← covariant_action_eq_at S r t v q hq X Y s,
      ← covariant_action_eq_at S r t v q hq Y X s]
    exact hExteriorq X Y s
  · filter_upwards [h, hScalar] with q hq hScalarq
    intro s
    have hTrace :
        ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
            S.reference S.nativeAdjoint r v q s =
          ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
            S.reference S.nativeAdjoint t v q s := by
      simp only [ASDLinearization.negativeCodifferentialAction,
        covariant_action_eq_at S r t v q hq]
    exact (hScalarq s).trans hTrace

/-- The same native graph, Fredholm operator and integer index serve every
physical representative of the original completed configuration. -/
theorem original_asd_index_keeps_its_same_measured_background :
    ExpectedOriginalASDIndexKeepsItsSameMeasuredBackground.{u} := by
  intro K disk ν omega S
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference
  let D := S.nativeAdjoint
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have coreGraph_eq (m : ℕ) (φ : ASDGeometry.Complement S.completion → ℝ)
      (r t : ASDAdjoint.CovariantTensor E 1) (h : ∀ᵐ q ∂μ, r q = t q) :
      ASDLinearization.CoreGraph E J S.atlas g μ A D m φ r =
        ASDLinearization.CoreGraph E J S.atlas g μ A D m φ t :=
    Set.Subset.antisymm (core_graph_subset_of_background_ae S m φ r t h)
      (core_graph_subset_of_background_ae S m φ t r (h.mono fun _ hq => hq.symm))
  have closedGraph_eq (m : ℕ) (φ : ASDGeometry.Complement S.completion → ℝ) :
      ASDLinearization.RepresentativeIndependenceGoal E J S.atlas g μ A D m φ := by
    intro r t h
    exact congrArg closure (coreGraph_eq m φ r t h)
  have realizes_same_graph (a : S.Configuration) (r t : ASDAdjoint.CovariantTensor E 1)
      (hr : ASDLinearization.RepresentsBackground E J S.atlas g μ A D S.order a r)
      (ht : ASDLinearization.RepresentsBackground E J S.atlas g μ A D S.order a t)
      {P : Submodule ℝ (ASDLinearization.SourceSpace μ S.order)}
      {Q : Submodule ℝ (ASDLinearization.TargetSpace μ S.order)} {L : P →L[ℝ] Q}
      (hL : ASDLinearization.Realizes E J S.atlas g μ A D S.order S.weight r P Q L) :
      ASDLinearization.Realizes E J S.atlas g μ A D S.order S.weight t P Q L := by
    rcases hL with ⟨hP, hQ, hPclosed, hQclosed, hGraph⟩
    exact ⟨hP, hQ, hPclosed, hQclosed, hGraph.trans
      (closedGraph_eq S.order S.weight r t (same_background_representatives_ae S a r t hr ht))⟩
  refine ⟨same_background_representatives_ae S, fun m φ => ⟨coreGraph_eq m φ, closedGraph_eq m φ⟩,
    ?_⟩
  intro a r hr
  constructor
  · rintro ⟨P, Q, L, hL, hFredholm⟩
    exact ⟨⟨r, hr⟩, fun t ht => ⟨P, Q, L, realizes_same_graph a r t hr ht hL, hFredholm⟩⟩
  · rintro i ⟨P, Q, L, hL, hFredholm, hIndex⟩
    exact ⟨⟨r, hr⟩, fun t ht => ⟨P, Q, L, realizes_same_graph a r t hr ht hL, hFredholm, hIndex⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDIndexKeepsItsSameMeasuredBackground
