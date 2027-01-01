import OutgoingRetainedCross
import ExtendScalar036
import MapEvaluation036
import NativeComparison036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

open OX07 SC24
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

theorem extend_integration [T2Space M] [CompactSpace M] (B : NativeAtlasLaws N)
    (L : isLinearAtlas N) (I : OX04Input N) (k : ℕ) (a : InvariantForm N k)
    (ha : OX07.Closed N a) :
    ∃ b : Cochain (ordinarySSet (M:=M)) k,
      cochainD _ k b = 0 ∧ cochainPullback (nativeInclusion N) k b = integration N I k a :=
  extend_closed N k (relative_fill B L (k+1) univ isOpen_univ) _ (integration_closed N I k a ha)

def extend_prism [T2Space M] [CompactSpace M] (B : NativeAtlasLaws N)
    (L : isLinearAtlas N) (I : OX04Input N) : OX04DRInput N I :=
  OX04DRInput.mk (fun k a ha => (extend_integration B L I k a ha).choose)
    (fun k a ha => (extend_integration B L I k a ha).choose_spec.1)
    (fun a ha => (extend_integration B L I 0 a ha).choose_spec.2)
    (fun k _ _ => (0 : Cochain (nativeSSet N) k))
    (fun k a ha => by
      have hh := (extend_integration B L I (k+1) a ha).choose_spec.2
      rw [hh,sub_self]
      change ((nativeSSet N).chainComplex rationalCoeff).d (k+1) k ≫ (0 : _ ⟶ complexCoeff) = 0
      exact Limits.comp_zero)

#print axioms extend_integration
#print axioms extend_prism
end Knot036.Chains
end
