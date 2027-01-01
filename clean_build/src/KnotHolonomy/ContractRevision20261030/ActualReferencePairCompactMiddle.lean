import KnotHolonomy.ContractRevision20261030.ActualH0CompactPhysicalRestriction
import KnotHolonomy.ContractRevision20261030.ActualReferencePairLocalRellich
import KnotHolonomy.ContractRevision20261030.ActualReferencePairGlobalEstimate

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual pair local weak/H1/Rellich callers discharge every local
compact-map premise in the finite physical gluing receiver. The result
is compactness of the SAME C4 middle observation appearing in the already
proved uniform pair estimate. The whole ambient attached-time sublevel
is used, including the removed surface; no moving unit slab replaces it.

No new physical/analytic final assumption, high regularity, density,
Fredholm conclusion, or numerical index is claimed. Local compactness
may depend on the admitted profile, while the earlier epsilon and C(delta)
witnesses remain before all profiles exactly as already proved.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairCompactMiddle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeOriginalComplementAnchor PositiveWeightSupply NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualReferencePairClosure ActualReferencePairGlobalEstimate ActualReferencePairLocalRellich
open ActualH0CompactCoefficientMaps ActualH0CompactPhysicalRestriction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
theorem actualReferencePairValue_ambientCompact_isCompact
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    IsCompactOperator (actualH0PhysicalReadout S 1 (actualReferencePairValue S D0)
      (Subtype.val ⁻¹' C)) := by
  have hOrdinary : ActualH0OrdinaryLocalCompact S hS
      (X := actualReferencePairSpace S D0) 1 (actualReferencePairValue S D0) := by
    intro q z0 hz0
    have hlocal := actualReferencePairOrdinary_local_compact_map S hS
      (reducible := reducible) (delta := delta) hphi q z0 hz0
    rcases hlocal with ⟨Q,hQ,hzQ,hQU,hcompact⟩
    refine ⟨Q,hQ,hzQ,hQU,?_⟩
    intro index out P hP hPQ
    exact hcompact D0 hD0 index out P hP hPQ
  have hNormal : ActualH0NormalLocalCompact S hS
      (X := actualReferencePairSpace S D0) 1 (actualReferencePairValue S D0) := by
    intro s z0 hz0
    let q0 := nativeOriginalComplementAnchor S.completion
    have hlocal := actualReferencePairNormal_local_compact_map S hS
      (reducible := reducible) (delta := delta) hphi q0 s z0 hz0
    rcases hlocal with ⟨Q,hQ,hzQ,hQU,hcompact⟩
    refine ⟨Q,hQ,hzQ,hQU,?_⟩
    intro index out P hP hPQ
    exact hcompact D0 hD0 index out P hP hPQ
  exact actualH0_ambientCompact_isCompact S hS (X := actualReferencePairSpace S D0)
    1 (actualReferencePairValue S D0)
    hOrdinary hNormal C hC

include hS hphi in
theorem actualReferencePairMiddleReadout_isCompact
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0) :
    IsCompactOperator (actualReferencePairMiddleReadout S D0) := by
  have h := actualReferencePairValue_ambientCompact_isCompact S hS hphi D0 hD0
    {z : Completion.Ambient d | actualAttachedTime d z ≤ (4 : ℝ)}
    (nativeAttachedTime_sublevel_isCompact d 4)
  exact h

#print axioms actualReferencePairValue_ambientCompact_isCompact
#print axioms actualReferencePairMiddleReadout_isCompact
end KnotHolonomy.ContractRevision20261030.ActualReferencePairCompactMiddle
end
