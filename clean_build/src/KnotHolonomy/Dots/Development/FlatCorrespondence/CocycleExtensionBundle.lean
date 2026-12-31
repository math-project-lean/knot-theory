import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleExtension
import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleRegularity

/-!
# Actual constant-transition native bundle of a group cocycle extension

The native carrier, topology and local trivializations are constructed from the
same actual path-frame loops as the existing adjoint bundle. The real homogeneous
coordinate is preserved, and its zero subspace has exactly the adjoint transitions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance extensionBundleSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))

/-- Actual extension transition, evaluated on the genuine native path-change loop. -/
def cocycleExtensionTransition (i j : ι) (x : M) : (su2 × ℝ) →L[ℝ] (su2 × ℝ) :=
  cocycleExtensionCLM ρ c
    (frameChangeLoop (localFrameAt p (C.simplyConnected i) x)
      (localFrameAt p (C.simplyConnected j) x))

/-- The transition is genuinely constant on a neighborhood in its actual overlap. -/
theorem cocycleExtensionTransition_eventually_eq (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    ∀ᶠ y in 𝓝 x, cocycleExtensionTransition C p ρ c i j y = cocycleExtensionTransition C p ρ c i j x :=
  (frameChangeLoop_eventually_eq p (C.simplyConnected i) (C.simplyConnected j)
    (C.isOpen_baseSet i) (C.isOpen_baseSet j) hx).mono
      (fun _ h => congrArg (cocycleExtensionCLM ρ c) h)

/-- A genuine native real vector-bundle core on the actual homogeneous extension fiber. -/
def cocycleExtensionBundleCore : VectorBundleCore ℝ M (su2 × ℝ) ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange := cocycleExtensionTransition C p ρ c
  coordChange_self i x _ z := by
    change cocycleExtensionLinear ρ c (frameChangeLoop
      (localFrameAt p (C.simplyConnected i) x) (localFrameAt p (C.simplyConnected i) x)) z = z
    rw [frameChangeLoop_self, cocycleExtensionLinear_one]
    rfl
  continuousOn_coordChange i j := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((frameChangeLoop_locallyConstant p (C.simplyConnected i) (C.simplyConnected j)
      (C.isOpen_baseSet i) (C.isOpen_baseSet j)).comp (cocycleExtensionCLM ρ c)).continuous
  coordChange_comp i j k x _ z := by
    change cocycleExtensionCLM ρ c (frameChangeLoop (localFrameAt p (C.simplyConnected j) x)
      (localFrameAt p (C.simplyConnected k) x))
      (cocycleExtensionCLM ρ c (frameChangeLoop (localFrameAt p (C.simplyConnected i) x)
        (localFrameAt p (C.simplyConnected j) x)) z) = _
    rw [← ContinuousLinearMap.comp_apply, ← cocycleExtensionCLM_mul, frameChangeLoop_comp]
    rfl

/-- The last coordinate is preserved by every actual bundle transition. -/
theorem cocycleExtensionBundleCore_coordChange_snd (i j : ι) (x : M) (z : su2 × ℝ) :
    ((cocycleExtensionBundleCore C p ρ c).coordChange i j x z).2 = z.2 := rfl

/-- The zero hyperplane literally has the existing actual adjoint coordinate changes. -/
theorem cocycleExtensionBundleCore_coordChange_zero (i j : ι) (x : M) (v : su2) :
    (cocycleExtensionBundleCore C p ρ c).coordChange i j x (v, 0) =
      ((adjointBundleCore C p ρ).coordChange i j x v, 0) :=
  cocycleExtensionCLM_zero ρ c _ v

/-- Native local coordinates preserve the literal homogeneous coordinate of an
actual section, without a global continuity assertion for its first component. -/
theorem cocycleExtensionSectionCoordinate_snd (i : ι)
    (σ : (x : M) → (cocycleExtensionBundleCore C p ρ c).Fiber x) (x : M) :
    (sectionCoordinate (cocycleExtensionBundleCore C p ρ c) i σ x).2 = (σ x).2 := rfl

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Actual locally constant transition germs prove the native smooth-bundle mixin. -/
instance cocycleExtensionBundleCore_isContMDiff : (cocycleExtensionBundleCore C p ρ c).IsContMDiff I ∞ where
  contMDiffOn_coordChange i j x hx :=
    (contMDiffAt_const.congr_of_eventuallyEq
      (cocycleExtensionTransition_eventually_eq C p ρ c i j hx)).contMDiffWithinAt

variable [IsManifold I ∞ M]
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The actual native chart derivative of the extension bundle is a C∞ connection. -/
theorem cocycleExtensionConnection_contMDiff :
    CovariantDerivative.ContMDiffCovariantDerivative
      (coreChartConnection I (cocycleExtensionBundleCore C p ρ c)) ∞ :=
  coreChartConnection_contMDiff I (cocycleExtensionBundleCore C p ρ c)
    (fun i j _ hx => cocycleExtensionTransition_eventually_eq C p ρ c i j hx)

end Smooth
end KnotHolonomy.Dots.Development.FlatCorrespondence
