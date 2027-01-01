import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricRestriction001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapCoverFiber001

/-!
The incoming DOWNSTAIRS ordinary metric, obtained from actual local
inverses of the original C_n. The actual derivative continuous linear
equivalence is inverted in BOTH tensor slots. Its independence of lift
uses the original deck fibre theorem and the proved upstairs invariance.
The local inverse tensors agree, hence glue on the actual ordinary cap.
No covering, coherence, metric or physical supplier is a new hypothesis.

NEW_UNBUILT. Exact source build and recursive owner audit are required.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDescent001
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingOrdinaryCover001 SourceActualIncomingNativeCapDescent001
open SourceActualIncomingMetricRestriction001
open SourcePartialMetricPullback001 SourceOpenMetricGlue001

def incomingMetricDescentOpen (n : ℕ) (hn : 0 < n) (a : incomingComplementOpen) :
    TopologicalSpace.Opens incomingComplementOpen :=
  ⟨(actualIncomingOrdinaryProjectionChart n hn a).target,
    (actualIncomingOrdinaryProjectionChart n hn a).open_target⟩

theorem incomingMetricDescentOpen_cover (n : ℕ) (hn : 0 < n)
    (y : incomingComplementOpen) :
    ∃ a, y ∈ incomingMetricDescentOpen n hn a :=
  actualIncomingOrdinaryProjectionChart_target_cover n hn y

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

def incomingMetricDescentLocalTensor (a y : incomingComplementOpen) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  partialInverseMetric (𝓡 4) (actualIncomingOrdinaryProjectionChart nu hnu a)
    (incomingUpstairsTensor x d S hnu) y

theorem incomingMetricDescentLocalTensor_symmetric (a y : incomingComplementOpen)
    (u v : TangentSpace (𝓡 4) y) :
    incomingMetricDescentLocalTensor x d S hnu a y u v =
      incomingMetricDescentLocalTensor x d S hnu a y v u :=
  partialInverseMetric_symmetric (𝓡 4) (actualIncomingOrdinaryProjectionChart nu hnu a)
    (incomingUpstairsTensor x d S hnu) (incomingUpstairsTensor_symmetric x d S hnu) y u v

theorem incomingMetricDescentLocalTensor_positive (a y : incomingComplementOpen)
    (hy : y ∈ incomingMetricDescentOpen nu hnu a)
    (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingMetricDescentLocalTensor x d S hnu a y u u :=
  partialInverseMetric_positive (𝓡 4) (actualIncomingOrdinaryProjectionChart nu hnu a)
    (incomingUpstairsTensor x d S hnu) (incomingUpstairsTensor_positive x d S hnu) y hy u hu

include hS in
theorem incomingMetricDescentLocalTensor_quadratic_smoothOn (a : incomingComplementOpen) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingComplementOpen =>
        incomingMetricDescentLocalTensor x d S hnu a z.proj z.2 z.2)
      {z | z.proj ∈ incomingMetricDescentOpen nu hnu a} :=
  partialInverseMetric_quadratic_smoothOn (𝓡 4) (actualIncomingOrdinaryProjectionChart nu hnu a)
    (incomingUpstairsTensor x d S hnu) (incomingUpstairsTensor_quadratic_smooth x d S hS hnu)

/-- Both inverse derivative slots are the inverse of the actual C_n
derivative equivalence, as opposed to an arbitrary linear identification. -/
theorem incomingMetricDescentLocalTensor_inverse_formula (a y : incomingComplementOpen)
    (hy : y ∈ incomingMetricDescentOpen nu hnu a)
    (u v : TangentSpace (𝓡 4) y) :
    let p := (actualIncomingOrdinaryProjectionChart nu hnu a).symm y
    incomingMetricDescentLocalTensor x d S hnu a y u v =
      incomingUpstairsTensor x d S hnu p
        ((actualIncomingOrdinaryDerivativeEquiv nu hnu p).symm u)
        ((actualIncomingOrdinaryDerivativeEquiv nu hnu p).symm v) := by
  let e := actualIncomingOrdinaryProjectionChart nu hnu a
  let p := e.symm y
  let L : E4 ≃L[ℝ] E4 := actualIncomingOrdinaryDerivativeEquiv nu hnu p
  have hp : p ∈ e.source := e.map_target hy
  have he : (e : incomingComplementOpen → incomingComplementOpen) =
      actualIncomingNativeCapProjection nu := actualIncomingOrdinaryProjectionChart_toFun nu hnu a
  have hu : mfderiv (𝓡 4) (𝓡 4) e p (L.symm u) = u := by
    rw [he, ← actualIncomingOrdinaryDerivativeEquiv_apply nu hnu p (L.symm u)]
    exact L.apply_symm_apply u
  have hv : mfderiv (𝓡 4) (𝓡 4) e p (L.symm v) = v := by
    rw [he, ← actualIncomingOrdinaryDerivativeEquiv_apply nu hnu p (L.symm v)]
    exact L.apply_symm_apply v
  have h := partialInverseMetric_actual_readback (𝓡 4) e
    (incomingUpstairsTensor x d S hnu) p hp (L.symm u) (L.symm v)
  rw [hu, hv] at h
  have hep : e p = y := e.right_inv hy
  have hpoint := congrArg (fun z : incomingComplementOpen =>
    (partialInverseMetric (𝓡 4) e (incomingUpstairsTensor x d S hnu) z :
      E4 →L[ℝ] E4 →L[ℝ] ℝ) u v) hep
  exact hpoint.symm.trans h

/-- The inverse-derivative expression is independent of the actual lift
of one downstairs point. The proof cancels the true derivative of C_n. -/
theorem incomingMetricDescent_inverse_value_eq (p q : incomingComplementOpen)
    (hpq : actualIncomingNativeCapProjection nu q = actualIncomingNativeCapProjection nu p)
    (u v : E4) :
    incomingUpstairsTensor x d S hnu q
        ((actualIncomingOrdinaryDerivativeEquiv nu hnu q).symm u)
        ((actualIncomingOrdinaryDerivativeEquiv nu hnu q).symm v) =
      incomingUpstairsTensor x d S hnu p
        ((actualIncomingOrdinaryDerivativeEquiv nu hnu p).symm u)
        ((actualIncomingOrdinaryDerivativeEquiv nu hnu p).symm v) := by
  obtain ⟨k, rfl⟩ := actualIncomingNativeCapProjection_fiber nu hnu p q hpq
  let D := incomingOrdinaryMetricDeck nu k
  let L : E4 ≃L[ℝ] E4 := actualIncomingOrdinaryDerivativeEquiv nu hnu p
  let LD : E4 ≃L[ℝ] E4 := actualIncomingOrdinaryDerivativeEquiv nu hnu (D p)
  have hD (w : E4) :
      @Eq E4 (mfderiv (𝓡 4) (𝓡 4) D p (L.symm w)) (LD.symm w) := by
    apply LD.injective
    exact (incomingOrdinaryMetricDeck_cover_derivative_apply nu hnu k p (L.symm w)).trans
      ((L.apply_symm_apply w).trans (LD.apply_symm_apply w).symm)
  change incomingUpstairsTensor x d S hnu (D p) (LD.symm u) (LD.symm v) =
    incomingUpstairsTensor x d S hnu p (L.symm u) (L.symm v)
  rw [← hD u, ← hD v]
  exact incomingUpstairsTensor_deck x d S hnu k p (L.symm u) (L.symm v)

theorem incomingMetricDescentLocalTensor_agree (a b y : incomingComplementOpen)
    (ha : y ∈ incomingMetricDescentOpen nu hnu a)
    (hb : y ∈ incomingMetricDescentOpen nu hnu b) :
    incomingMetricDescentLocalTensor x d S hnu a y =
      incomingMetricDescentLocalTensor x d S hnu b y := by
  let ea := actualIncomingOrdinaryProjectionChart nu hnu a
  let eb := actualIncomingOrdinaryProjectionChart nu hnu b
  have hpa : actualIncomingNativeCapProjection nu (ea.symm y) = y := by
    rw [← actualIncomingOrdinaryProjectionChart_apply nu hnu a]
    exact ea.right_inv ha
  have hpb : actualIncomingNativeCapProjection nu (eb.symm y) = y := by
    rw [← actualIncomingOrdinaryProjectionChart_apply nu hnu b]
    exact eb.right_inv hb
  ext u v
  rw [incomingMetricDescentLocalTensor_inverse_formula x d S hnu a y ha,
    incomingMetricDescentLocalTensor_inverse_formula x d S hnu b y hb]
  exact incomingMetricDescent_inverse_value_eq x d S hnu (eb.symm y) (ea.symm y)
    (hpa.trans hpb.symm) u v

def incomingDownstairsTensor (y : incomingComplementOpen) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  openMetricTensor (incomingMetricDescentOpen nu hnu) (incomingMetricDescentOpen_cover nu hnu)
    (incomingMetricDescentLocalTensor x d S hnu) y

def incomingDownstairsMetric : SmoothMetric (n := 4) incomingComplementOpen :=
  openSmoothMetric (incomingMetricDescentOpen nu hnu) (incomingMetricDescentOpen_cover nu hnu)
    (incomingMetricDescentLocalTensor x d S hnu)
    (incomingMetricDescentLocalTensor_agree x d S hnu)
    (fun a y _ u v => incomingMetricDescentLocalTensor_symmetric x d S hnu a y u v)
    (incomingMetricDescentLocalTensor_positive x d S hnu)
    (incomingMetricDescentLocalTensor_quadratic_smoothOn x d S hS hnu)

theorem incomingDownstairsMetric_tensor :
    (incomingDownstairsMetric x d S hS hnu).tensor = incomingDownstairsTensor x d S hnu := rfl

theorem incomingDownstairsTensor_on (a y : incomingComplementOpen)
    (hy : y ∈ incomingMetricDescentOpen nu hnu a) :
    incomingDownstairsTensor x d S hnu y = incomingMetricDescentLocalTensor x d S hnu a y :=
  openMetricTensor_on (incomingMetricDescentOpen nu hnu) (incomingMetricDescentOpen_cover nu hnu)
    (incomingMetricDescentLocalTensor x d S hnu)
    (incomingMetricDescentLocalTensor_agree x d S hnu) a y hy

/-- The actual covering pullback, with the actual tangent derivatives. -/
theorem incomingDownstairsTensor_actual_pullback (p : incomingComplementOpen)
    (u v : TangentSpace (𝓡 4) p) :
    incomingDownstairsTensor x d S hnu (actualIncomingNativeCapProjection nu p)
      (mfderiv (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection nu) p u)
      (mfderiv (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection nu) p v) =
      incomingUpstairsTensor x d S hnu p u v := by
  let e := actualIncomingOrdinaryProjectionChart nu hnu p
  have hp := actualIncomingOrdinaryProjectionChart_source nu hnu p
  have he : (e : incomingComplementOpen → incomingComplementOpen) =
      actualIncomingNativeCapProjection nu := actualIncomingOrdinaryProjectionChart_toFun nu hnu p
  have ht : actualIncomingNativeCapProjection nu p ∈ incomingMetricDescentOpen nu hnu p := by
    change actualIncomingNativeCapProjection nu p ∈ e.target
    rw [← he]
    exact e.map_source hp
  rw [incomingDownstairsTensor_on x d S hnu p _ ht]
  change partialInverseMetric (𝓡 4) e (incomingUpstairsTensor x d S hnu)
    (actualIncomingNativeCapProjection nu p)
    (mfderiv (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection nu) p u)
    (mfderiv (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection nu) p v) = _
  rw [← he]
  exact partialInverseMetric_actual_readback (𝓡 4) e (incomingUpstairsTensor x d S hnu) p hp u v

theorem incomingDownstairsTensor_pullback :
    smoothTensorPullback (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection nu)
      (incomingDownstairsTensor x d S hnu) = incomingUpstairsTensor x d S hnu := by
  funext p
  ext u v
  exact incomingDownstairsTensor_actual_pullback x d S hnu p u v

#print axioms incomingMetricDescentLocalTensor_inverse_formula
#print axioms incomingMetricDescent_inverse_value_eq
#print axioms incomingMetricDescentLocalTensor_agree
#print axioms incomingDownstairsMetric
#print axioms incomingDownstairsTensor_actual_pullback
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDescent001
