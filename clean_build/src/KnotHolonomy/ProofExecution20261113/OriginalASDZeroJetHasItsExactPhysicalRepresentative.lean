import KnotHolonomy.ProofExecution20261113.OriginalASDIndexKeepsItsSameMeasuredBackground

noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDZeroJetHasItsExactPhysicalRepresentative
universe u

def ExpectedOriginalASDZeroJetHasItsExactPhysicalRepresentative : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun _ => inferInstance
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun _ => inferInstance
    (∀ (k : ℕ) (φ : P → ℝ) (a : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k),
      ∃ r : ASDAdjoint.CovariantTensor E 1,
        (∀ q, CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
          g (V := ASDAdjoint.Fiber E) ASDDomains.coefficientBasis (p := 1) (fun _ => 1) r q =
          φ q • ASDDomains.zeroJet E J S.atlas g μ A.val.val D 1 k a q) ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 k φ a r) ∧
    (∀ (a : S.Configuration), ∃ r : ASDAdjoint.CovariantTensor E 1,
      ASDLinearization.RepresentsBackground E J S.atlas g μ A D S.order a r ∧
      ∀ t : ASDAdjoint.CovariantTensor E 1,
        ASDLinearization.RepresentsBackground E J S.atlas g μ A D S.order a t →
        ∀ᵐ q ∂μ, r q = t q) ∧
    (∀ (k m : ℕ) (φ ψ : P → ℝ)
      (a : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k)
      (b : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m),
      (∃ r : ASDAdjoint.CovariantTensor E 1,
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 k φ a r ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m ψ b r) ↔
      (∀ᵐ q ∂μ, φ q • ASDDomains.zeroJet E J S.atlas g μ A.val.val D 1 k a q =
        ψ q • ASDDomains.zeroJet E J S.atlas g μ A.val.val D 1 m b q))

open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent

section Pointwise

variable {n d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- The original pointwise coefficient isometry fills its full coefficient space. -/
private theorem original_fiber_coefficients_surjective (q : M)
    (b : Module.Basis (Fin d) ℝ F) :
    Function.Surjective (originalFiberIsometry (V := V) F q b) := by
  let fiberBasis := b.map (CovariantSobolev.fiberCoordinates F (V := V) q).symm.toLinearEquiv
  let _ : FiniteDimensional ℝ (V q) := fiberBasis.finiteDimensional_of_finite
  have hdim : Module.finrank ℝ (V q) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    ((Module.finrank_eq_card_basis fiberBasis).trans (Fintype.card_fin d)).trans
      finrank_euclideanSpace_fin.symm
  let I := originalFiberIsometry (V := V) F q b
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := I.toLinearMap)).mp I.injective

/-- Prescribe a one-form on the basis of the original physical metric at one point. -/
private theorem original_one_form_readout_surjective
    (g : SmoothMetric (n := n) M) (q : M)
    (b : Module.Basis (Fin d) ℝ F) :
    Function.Surjective (originalTensorReadout (V := V) (p := 1) F g q b) := by
  intro z
  let B : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
    (originalMetricONB g q).toBasis.map (toNative g q)
  have hB (i : Fin n) : B i = CovariantSobolev.metricFrame g q i := by
    simp [B, originalMetricONB_full_value]
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) q) := B.finiteDimensional_of_finite
  let column (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j => z (fun _ : Fin 1 => i, j))
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice fun i =>
    original_fiber_coefficients_surjective (V := V) q b (column i)
  let L : TangentSpace (𝓡 n) q →L[ℝ] V q := (B.constr ℝ x).toContinuousLinearMap
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 n) q) (V q) :=
    (continuousMultilinearCurryFin1 ℝ (Model n) (V q)).symm L
  refine ⟨T, ?_⟩
  apply WithLp.ofLp_injective
  funext a
  have hslots : (fun _ : Fin 1 => a.1 0) = a.1 := by
    funext j
    exact congrArg a.1 (Subsingleton.elim 0 j)
  have hT : T (fun j => CovariantSobolev.metricFrame g q (a.1 j)) = x (a.1 0) := by
    rw [show T (fun j => CovariantSobolev.metricFrame g q (a.1 j)) =
      L (CovariantSobolev.metricFrame g q (a.1 0)) from
        continuousMultilinearCurryFin1_symm_apply (G := Model n) _ _, ← hB]
    exact B.constr_basis ℝ x (a.1 0)
  have hvalue := congrFun (originalFiberIsometry_full_value (n := n) (V := V) F q b)
    (x (a.1 0))
  have hcolumn := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w a.2)
    (hvalue.symm.trans (hx (a.1 0)))
  rw [originalTensorReadout_full_value]
  change CovariantSobolev.metricFiberCoefficient F (V := V) b q
    (T (fun j => CovariantSobolev.metricFrame g q (a.1 j))) a.2 = z a
  rw [hT]
  have ha : (fun _ : Fin 1 => a.1 0, a.2) = a := Prod.ext hslots rfl
  simpa only [column, ha] using hcolumn

end Pointwise

/-- The original weighted zero jet admits a physical adjoint one-form with
pointwise coefficient agreement. The same representative realizes every
other zero-jet row with which it agrees almost everywhere. -/
theorem the_original_asd_zero_jet_has_its_exact_physical_representative :
    ExpectedOriginalASDZeroJetHasItsExactPhysicalRepresentative.{u} := by
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference
  let D := S.nativeAdjoint
  let P := ASDGeometry.Complement G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun _ => inferInstance
  let _ : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun _ => inferInstance
  have representative (k : ℕ) (φ : P → ℝ)
      (a : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k) :
      ∃ r : ASDAdjoint.CovariantTensor E 1,
        (∀ q, CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
          g (V := ASDAdjoint.Fiber E) ASDDomains.coefficientBasis (p := 1) (fun _ => 1) r q =
          φ q • ASDDomains.zeroJet E J S.atlas g μ A.val.val D 1 k a q) ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 k φ a r := by
    obtain ⟨r, hr⟩ := Classical.axiomOfChoice fun q : P =>
      original_one_form_readout_surjective (V := ASDAdjoint.Fiber E) g q
        ASDDomains.coefficientBasis
        (φ q • ASDDomains.zeroJet E J S.atlas g μ A.val.val D 1 k a q)
    have hpoint (q : P) :
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
          g (V := ASDAdjoint.Fiber E) ASDDomains.coefficientBasis (p := 1) (fun _ => 1) r q =
          φ q • ASDDomains.zeroJet E J S.atlas g μ A.val.val D 1 k a q := by
      simpa only [CovariantWeakSobolev.weightedTensor, originalTensorReadout_full_value,
        one_mul] using hr q
    exact ⟨r, hpoint, Filter.Eventually.of_forall hpoint⟩
  refine ⟨representative, ?_, ?_⟩
  · intro a
    obtain ⟨r, _, hr⟩ := representative (S.order - 1) (fun _ => 1) a
    exact ⟨r, hr, fun t ht =>
      (OriginalASDIndexKeepsItsSameMeasuredBackground.original_asd_index_keeps_its_same_measured_background
        S).1 a r t hr ht⟩
  · intro k m φ ψ a b
    constructor
    · rintro ⟨r, ha, hb⟩
      unfold ASDDomains.PhysicalRealization at ha hb
      filter_upwards [ha, hb] with q hq hq'
      exact hq.symm.trans hq'
    · intro h
      obtain ⟨r, hpoint, ha⟩ := representative k φ a
      refine ⟨r, ha, ?_⟩
      unfold ASDDomains.PhysicalRealization
      filter_upwards [h] with q hq
      exact (hpoint q).trans hq

end KnotHolonomy.ProofExecution20261113.OriginalASDZeroJetHasItsExactPhysicalRepresentative

