import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleAffineSection
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveAffineMonodromy

/-!
# Actual local coordinate primitives of a smooth cocycle-extension section

The locally smooth coordinate functions have their exact cocycle differences
proved on actual overlaps. Their existing primitive correction cover therefore
has the displayed positive affine cocycle transition, with no sign convention
left implicit. The derivative/class comparison is a subsequent obligation.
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
local instance cocyclePrimitiveSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  (σ : ContMDiffSection I (su2 × ℝ) ∞ (cocycleExtensionBundleCore C p ρ c).Fiber)
  (hσ : ∀ x, (σ x).2 = 1)

local instance cocyclePrimitiveTriv_memAtlas (i : ι) :
    MemTrivializationAtlas ((cocycleExtensionBundleCore C p ρ c).localTriv i) := ⟨⟨i, rfl⟩⟩

/-- Actual first coordinate of the actual smooth extension section in each native chart. -/
def cocycleLocalPrimitive (i : ι) (x : M) : su2 :=
  (sectionCoordinate (cocycleExtensionBundleCore C p ρ c) i σ x).1

/-- Each such coordinate is genuinely smooth exactly on its actual local chart. -/
theorem cocycleLocalPrimitive_contMDiffAt (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    ContMDiffAt I 𝓘(ℝ, su2) ∞ (cocycleLocalPrimitive C p ρ c I σ i) x := by
  have hc := (((cocycleExtensionBundleCore C p ρ c).localTriv i).contMDiffAt_section_iff hx).mp
    (σ.contMDiff x)
  exact (ContinuousLinearMap.fst ℝ su2 ℝ).contDiff.contDiffAt.comp_contMDiffAt hc

include hσ in
/-- The actual coordinate differences are exactly minus the supplied native
cocycle evaluated on the same genuine path-frame transition loop. -/
theorem cocycleLocalPrimitive_shift (i j : ι) {x : M} (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    primitiveShift (adjointBundleCore C p ρ) (cocycleLocalPrimitive C p ρ c I σ) i j x =
      -c (frameChangeLoop (localFrameAt p (C.simplyConnected i) x)
        (localFrameAt p (C.simplyConnected j) x)) := by
  have h := congrArg Prod.fst
    (sectionCoordinate_change (cocycleExtensionBundleCore C p ρ c) i j σ hx)
  change adjointLinear (representationTransition C p ρ i j x)
      (cocycleLocalPrimitive C p ρ c I σ i x) -
      (sectionCoordinate (cocycleExtensionBundleCore C p ρ c) i σ x).2 •
        c (frameChangeLoop (localFrameAt p (C.simplyConnected i) x)
          (localFrameAt p (C.simplyConnected j) x)) =
      cocycleLocalPrimitive C p ρ c I σ j x at h
  rw [cocycleExtensionSectionCoordinate_snd, hσ x, one_smul] at h
  change cocycleLocalPrimitive C p ρ c I σ j x -
    adjointLinear (representationTransition C p ρ i j x) (cocycleLocalPrimitive C p ρ c I σ i x) = _
  rw [← h]
  abel

include hσ in
/-- The existing primitive-cover local-constancy input is derived from the actual
representation-generated transition loops and the proved coordinate identity. -/
theorem cocycleLocalPrimitive_shift_locallyConstant (i j : ι) :
    IsLocallyConstant (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩
      (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) (cocycleLocalPrimitive C p ρ c I σ) i j x.val) := by
  have he : (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) (cocycleLocalPrimitive C p ρ c I σ) i j x.val) =
      (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
        -c (frameChangeLoop (localFrameAt p (C.simplyConnected i) x.val)
          (localFrameAt p (C.simplyConnected j) x.val))) :=
    funext (fun x => cocycleLocalPrimitive_shift C p ρ c I σ hσ i j x.property)
  change IsLocallyConstant (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
    primitiveShift (adjointBundleCore C p ρ) (cocycleLocalPrimitive C p ρ c I σ) i j x.val)
  rw [he]
  exact (frameChangeLoop_locallyConstant p (C.simplyConnected i) (C.simplyConnected j)
    (C.isOpen_baseSet i) (C.isOpen_baseSet j)).comp (fun γ => -c γ)

/-- The actual correction-cover transition has the positive affine cocycle
sign. This is proved on the true overlap of its native local trivializations. -/
theorem cocyclePrimitiveCover_coordChange (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (v : DiscretePrimitiveFiber su2) :
    ((adjointPrimitiveCore C p ρ (cocycleLocalPrimitive C p ρ c I σ)
      (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)).coordChange i j x v).value =
      adjointLinear (representationTransition C p ρ i j x) v.value +
        c (frameChangeLoop (localFrameAt p (C.simplyConnected i) x)
          (localFrameAt p (C.simplyConnected j) x)) := by
  change adjointLinear (representationTransition C p ρ i j x) v.value -
    primitiveShift (adjointBundleCore C p ρ) (cocycleLocalPrimitive C p ρ c I σ) i j x = _
  rw [cocycleLocalPrimitive_shift C p ρ c I σ hσ i j hx, sub_neg_eq_add]

end KnotHolonomy.Dots.Development.FlatCorrespondence
