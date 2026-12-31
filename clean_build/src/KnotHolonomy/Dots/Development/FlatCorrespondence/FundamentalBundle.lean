import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleRegularity

/-!
# Full SU2 bundle and its faithful fundamental vector bundle

The defining complex two-dimensional representation is retained as a real
four-dimensional native vector bundle. Its SU2 action is proved faithful, so
central holonomy has not been erased by passing to the adjoint representation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The genuine defining complex two-dimensional fiber, used over the real base. -/
abbrev FundamentalFiber := Fin 2 → ℂ

/-- Actual multiplication of a complex column by the frozen SU2 matrix. -/
def fundamentalAction (U : SU2) : FundamentalFiber →L[ℝ] FundamentalFiber :=
  (((U : Matrix2).mulVecLin).restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem fundamentalAction_apply (U : SU2) (v : FundamentalFiber) :
    fundamentalAction U v = (U : Matrix2) *ᵥ v := rfl

@[simp] theorem fundamentalAction_one (v : FundamentalFiber) : fundamentalAction 1 v = v := by
  exact Matrix.one_mulVec v

theorem fundamentalAction_mul (U V : SU2) (v : FundamentalFiber) :
    fundamentalAction (U * V) v = fundamentalAction U (fundamentalAction V v) :=
  (Matrix.mulVec_mulVec v (U : Matrix2) (V : Matrix2)).symm

/-- Faithfulness explicitly retains every SU2 element, including its center. -/
theorem fundamentalAction_injective : Function.Injective fundamentalAction := by
  intro U V h
  apply Subtype.ext
  apply Matrix.mulVec_injective
  exact congrArg (fun L : FundamentalFiber →L[ℝ] FundamentalFiber => (L : FundamentalFiber → FundamentalFiber)) h

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)

/-- Actual full SU2 fiber bundle, separate from the associated adjoint bundle. -/
def su2PrincipalBundleCore : FiberBundleCore ι X SU2 := representationBundleCore C p ρ

/-- Native faithful associated vector-bundle core. -/
def fundamentalBundleCore : VectorBundleCore ℝ X FundamentalFiber ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x := fundamentalAction (representationTransition C p ρ i j x)
  coordChange_self i x _ v := by rw [representationTransition_self, fundamentalAction_one]
  continuousOn_coordChange i j :=
    continuousOn_iff_continuous_domRestrict.mpr
      (((representationTransition_locallyConstant C p ρ i j).comp fundamentalAction).continuous)
  coordChange_comp i j k x _ v := by
    rw [← fundamentalAction_mul, representationTransition_comp]

theorem fundamentalBundleCore_eventually_eq (i j : ι) {x : X}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    ∀ᶠ y in 𝓝 x, (fundamentalBundleCore C p ρ).coordChange i j y =
      (fundamentalBundleCore C p ρ).coordChange i j x :=
  (representationTransition_eventually_eq C p ρ i j hx).mono
    (fun _ h => congrArg fundamentalAction h)

section SmoothBase
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H)

/-- Native smoothness of the faithful bundle follows from actual constant transition germs. -/
instance fundamentalBundleCore_isContMDiff : (fundamentalBundleCore C p ρ).IsContMDiff I ∞ where
  contMDiffOn_coordChange i j _x hx :=
    (contMDiffAt_const.congr_of_eventuallyEq
      (fundamentalBundleCore_eventually_eq C p ρ i j hx)).contMDiffWithinAt

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The actual native connection on the faithful associated bundle. -/
def fundamentalBundleConnection :
    CovariantDerivative I FundamentalFiber (fundamentalBundleCore C p ρ).Fiber :=
  coreChartConnection I (fundamentalBundleCore C p ρ)

/-- Its native C∞ connection predicate is proved, not an input assumption. -/
theorem fundamentalBundleConnection_contMDiff [IsManifold I ∞ X] :
    CovariantDerivative.ContMDiffCovariantDerivative (fundamentalBundleConnection C p ρ I) ∞ :=
  coreChartConnection_contMDiff I (fundamentalBundleCore C p ρ)
    (fun i j _x hx => fundamentalBundleCore_eventually_eq C p ρ i j hx)

end SmoothBase
end KnotHolonomy.Dots.Development.FlatCorrespondence
