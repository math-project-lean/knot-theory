import KnotHolonomy.Dots.Development.FlatCorrespondence.GaugeParallelFrames
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameRealization

/-!
# The actual map of full parallel-frame coverings induced by a genuine gauge

Local coefficients are proved locally constant by the native differential
equations. Thus the explicit fiberwise full-SU2 map is continuous for the actual
discrete covering topologies, not merely for the ordinary matrix topology.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι κ : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hUPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))
  (D : SimplyConnectedOpenCover M κ)
  (B : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (V : κ → M → SU2)
  (hV : ∀ j x, x ∈ D.baseSet j →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V j y : Matrix2)) x)
  (hVPDE : ∀ j x, x ∈ D.baseSet j → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (V j y : Matrix2)) x v = -(B x v * (V j x : Matrix2)))
  (g : M → SU2)

/-- The supplied gauge acts on the actual full physical frame and is then
expressed in the target native covering's distinguished coordinate. -/
def parallelFrameGaugeCoverMap
    (e : (parallelFrameCoverCore C A U hU hUPDE).TotalSpace) :
    (parallelFrameCoverCore D B V hV hVPDE).TotalSpace :=
  ⟨e.proj, ⟨(V (D.indexAt e.proj) e.proj)⁻¹ *
    (g e.proj * parallelFrameCoverValue C A U hU hUPDE e)⟩⟩

@[simp] theorem parallelFrameGaugeCoverMap_proj
    (e : (parallelFrameCoverCore C A U hU hUPDE).TotalSpace) :
    (parallelFrameGaugeCoverMap C A U hU hUPDE D B V hV hVPDE g e).proj = e.proj := rfl

/-- The map retains the literal full-group gauge action on physical frames. -/
theorem parallelFrameGaugeCoverMap_value
    (e : (parallelFrameCoverCore C A U hU hUPDE).TotalSpace) :
    parallelFrameCoverValue D B V hV hVPDE
      (parallelFrameGaugeCoverMap C A U hU hUPDE D B V hV hVPDE g e) =
      g e.proj * parallelFrameCoverValue C A U hU hUPDE e := by
  change V (D.indexAt e.proj) e.proj *
    ((V (D.indexAt e.proj) e.proj)⁻¹ * (g e.proj * parallelFrameCoverValue C A U hU hUPDE e)) = _
  exact mul_inv_cancel_left _ _

/-- Every actual source and target chart sees precisely the proved full gauge
coefficient multiplying the actual source discrete coordinate. -/
theorem parallelFrameGaugeCoverMap_localTriv (i : ι) (j : κ)
    (e : (parallelFrameCoverCore C A U hU hUPDE).TotalSpace) :
    ((parallelFrameCoverCore D B V hV hVPDE).localTriv j
      (parallelFrameGaugeCoverMap C A U hU hUPDE D B V hV hVPDE g e)).2 =
      ⟨parallelFrameGaugeCoefficient g (U i) (V j) e.proj *
        ((parallelFrameCoverCore C A U hU hUPDE).localTriv i e).2.value⟩ := by
  apply DiscretePrimitiveFiber.ext
  change ((V j e.proj)⁻¹ * V (D.indexAt e.proj) e.proj) *
    ((V (D.indexAt e.proj) e.proj)⁻¹ *
      (g e.proj * parallelFrameCoverValue C A U hU hUPDE e)) = _
  rw [parallelFrameCoverValue_localTriv C A U hU hUPDE i]
  simp only [parallelFrameGaugeCoefficient, parallelFrameChange, mul_assoc, mul_inv_cancel_left]

variable
  (hg : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun x => (g x : Matrix2)))
  (hAB : manifoldGaugeTransform 𝓘(ℝ, E) A g = B)

include hU hUPDE hV hVPDE hg hAB in
/-- Actual differential equations give a constant full-group coefficient germ
on any genuine open overlap of the source and target frame atlases. -/
theorem parallelFrameGaugeCoefficient_germ (i : ι) (j : κ) {x : M}
    (hx : x ∈ C.baseSet i ∩ D.baseSet j) :
    (fun y => parallelFrameGaugeCoefficient g (U i) (V j) y) =ᶠ[𝓝 x]
      (fun _ => parallelFrameGaugeCoefficient g (U i) (V j) x) := by
  let S := C.baseSet i ∩ D.baseSet j
  have hS : IsOpen S := (C.isOpen_baseSet i).inter (D.isOpen_baseSet j)
  have hc := parallelFrameGaugeCoefficient_locallyConstant A B g (U i) (V j) hS
    (fun y _ => hg y) (fun y hy => hU i y hy.1) (fun y hy => hV j y hy.2)
    (fun y hy => hUPDE i y hy.1) (fun y hy => hVPDE j y hy.2)
    (fun y _ => congrFun hAB y)
  have hw := (eventually_nhds_subtype_iff S (⟨x, hx⟩ : S)
    (fun y => parallelFrameGaugeCoefficient g (U i) (V j) y =
      parallelFrameGaugeCoefficient g (U i) (V j) x)).mp (hc.eventually_eq ⟨x, hx⟩)
  change ∀ᶠ y in 𝓝 x, parallelFrameGaugeCoefficient g (U i) (V j) y =
    parallelFrameGaugeCoefficient g (U i) (V j) x
  simpa only [hS.nhdsWithin_eq hx] using hw

include hg hAB in
/-- The gauge-induced full-frame map is genuinely continuous in both native
covering topologies, by its proved constant chart-coordinate germs. -/
theorem parallelFrameGaugeCoverMap_continuous :
    Continuous (parallelFrameGaugeCoverMap C A U hU hUPDE D B V hV hVPDE g) := by
  apply continuous_discreteCurve_of_local_germs (parallelFrameCoverCore D B V hV hVPDE)
  · exact (parallelFrameCoverCore C A U hU hUPDE).continuous_proj
  · intro e j hj
    let i := C.indexAt e.proj
    have hi : e.proj ∈ C.baseSet i := C.mem_baseSet_at e.proj
    have hc := parallelFrameGaugeCoefficient_germ C A U hU hUPDE D B V hV hVPDE g hg hAB i j
      (x := e.proj) ⟨hi, hj⟩
    have hp := (parallelFrameCoverCore C A U hU hUPDE).continuous_proj.continuousAt (x := e)
    have hcomp := hp.eventually hc
    have he := discreteCurve_local_germ (parallelFrameCoverCore C A U hU hUPDE)
      (fun z => z) continuous_id e i hi
    filter_upwards [hcomp, he] with z hz hz'
    rw [parallelFrameGaugeCoverMap_localTriv C A U hU hUPDE D B V hV hVPDE g i j,
      parallelFrameGaugeCoverMap_localTriv C A U hU hUPDE D B V hV hVPDE g i j, hz, hz']

end KnotHolonomy.Dots.Development.FlatCorrespondence
