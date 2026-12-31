import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointFormReconstruction

/-! Actual native D0 and D1 intertwining under the proved adjoint reconstruction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle FiberBundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [LocallyPathConnectedSpace M]
  {ι κ : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))
  (D : SimplyConnectedOpenCover M κ) {b : M}
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (hsmooth : ∀ j x, x ∈ C.baseSet j →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞ (fun y => (U j y : Matrix2)) x)

variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable (hA : ∀ x v, A x v ∈ su2)
include hsmooth

omit [CompleteSpace E] in
/-- The actual smooth D0 maps intertwine under the constructed native section
and one-form equivalences, with original connection smoothness explicitly supplied. -/
theorem reconstructedAdjointSmooth_D0
    (hreg : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle 𝓘(ℝ, E) M => A z.proj z.2))
    (σ : ContMDiffSection 𝓘(ℝ, E) su2 ∞ (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber) :
    nativeSmoothD0 (nativeAdjointConnection 𝓘(ℝ, E) A hA)
      (nativeAdjointConnection_contMDiff 𝓘(ℝ, E) A hA hreg)
      (reconstructedAdjointSmoothEquiv C A U hU hPDE D p hsmooth σ) =
    reconstructedAdjointSmoothFormEquiv C A U hU hPDE D p hsmooth
      (nativeSmoothD0 (coreChartConnection 𝓘(ℝ, E) (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)))
        (coreChartConnection_contMDiff 𝓘(ℝ, E) (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b))
          (fun i j _ hx => adjointTransition_eventually_eq D p
            (parallelFrameHolonomy C A U hU hPDE b) i j hx)) σ) := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  exact reconstructedAdjointSection_connection C A U hU hPDE D p hA σ σ.mdifferentiableAt v

/-- Genuine native exterior differentiation intertwines on actual tangent
values. Actual differentiable local vector-field extensions justify every term
of the Koszul formula; no derivative of an arbitrary totalization is used. -/
theorem reconstructedAdjointSmooth_D1
    (B : ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] su2) ∞
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x))
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    nativeSmoothD1 (nativeAdjointConnection 𝓘(ℝ, E) A hA)
      (reconstructedAdjointSmoothFormEquiv C A U hU hPDE D p hsmooth B) x v w =
    reconstructedAdjointMap C A U hU hPDE D p x
      (nativeSmoothD1 (coreChartConnection 𝓘(ℝ, E) (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b))) B x v w) := by
  rw [nativeSmoothD1_apply, nativeSmoothD1_apply,
    nativeCovariantExteriorDerivative_apply_extend, nativeCovariantExteriorDerivative_apply_extend]
  have hv := mdifferentiableAt_extend 𝓘(ℝ, E) E v
  have hw := mdifferentiableAt_extend 𝓘(ℝ, E) E w
  have hBv := B.mdifferentiableAt.clm_bundle_apply hv
  have hBw := B.mdifferentiableAt.clm_bundle_apply hw
  change nativeAdjointConnection 𝓘(ℝ, E) A hA
      (reconstructedAdjointSection C A U hU hPDE D p (fun y => B y (extend E w y))) x v -
    nativeAdjointConnection 𝓘(ℝ, E) A hA
      (reconstructedAdjointSection C A U hU hPDE D p (fun y => B y (extend E v y))) x w -
    reconstructedAdjointMap C A U hU hPDE D p x
      (B x (VectorField.mlieBracket 𝓘(ℝ, E) (extend E v) (extend E w) x)) = _
  rw [reconstructedAdjointSection_connection C A U hU hPDE D p hA _ hBw v,
    reconstructedAdjointSection_connection C A U hU hPDE D p hA _ hBv w, map_sub, map_sub]

/-- Vanishing of the actual native exterior derivative is preserved in both
directions, by the injective actual fiber equivalence. -/
theorem reconstructedAdjointSmooth_closed_iff
    (B : ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] su2) ∞
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x)) :
    nativeSmoothD1 (nativeAdjointConnection 𝓘(ℝ, E) A hA)
      (reconstructedAdjointSmoothFormEquiv C A U hU hPDE D p hsmooth B) = 0 ↔
    nativeSmoothD1 (coreChartConnection 𝓘(ℝ, E) (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b))) B = 0 := by
  constructor
  · intro h
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    apply (reconstructedAdjointEquiv C A U hU hPDE D p x).injective
    change reconstructedAdjointMap C A U hU hPDE D p x
      (nativeSmoothD1 (coreChartConnection 𝓘(ℝ, E) (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b))) B x v w) =
      reconstructedAdjointMap C A U hU hPDE D p x 0
    rw [← reconstructedAdjointSmooth_D1 C A U hU hPDE D p hsmooth hA B x v w, h, map_zero]
    rfl
  · intro h
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [reconstructedAdjointSmooth_D1 C A U hU hPDE D p hsmooth hA B x v w, h]
    exact map_zero _

end KnotHolonomy.Dots.Development.FlatCorrespondence
