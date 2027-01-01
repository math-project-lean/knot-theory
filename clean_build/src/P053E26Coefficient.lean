import P053E26Signed
import P046CutoffFormalTranspose

noncomputable section
set_option autoImplicit false
set_option maxErrors 1
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 P038.Cutoffs P038.WeakFirstOrderCommutator P038.SignedFourier

namespace P053.E26
open P046.LocalTranspose

variable {d r : ℕ}

/-- A field-preserving adapter between the two already verified compact
coefficient records. No chart, cutoff, matrix or support is selected anew. -/
def compactMatrixOfCoefficient (C : CompactCoefficient d r) : CompactMatrix d r r where
  value := C.value
  smooth := C.smooth
  carrier := C.carrier
  compact := C.compact
  support := C.support

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}

/-- The actual differential on Schwartz tests, made with the identical
compact coefficient fields used by the P046 q-composition. -/
def strongTest (C : Fin A.dimension → CompactCoefficient A.dimension r)
    (Z : CompactCoefficient A.dimension r)
    (g : P046.SignedTests.Test A.dimension r) : P046.SignedTests.Test A.dimension r :=
  testOperator (A := A) (fun j => compactMatrixOfCoefficient (C j))
    (compactMatrixOfCoefficient Z) g

theorem strongTest_apply (C : Fin A.dimension → CompactCoefficient A.dimension r)
    (Z : CompactCoefficient A.dimension r)
    (g : P046.SignedTests.Test A.dimension r) (x : A.Model) :
    strongTest (A:=A) C Z g x = differential C Z g x := by
  rw [strongTest,testOperator_apply]
  simp only [differential,compactMatrixOfCoefficient,EuclideanSpace.basisFun_apply]

/-- E26 for the same P046 compact leading and zero coefficient fields.
The only input equation is Pu=P u in the original real-test weak graph. -/
theorem same_P046_weak_graph
    (C : Fin A.dimension → CompactCoefficient A.dimension r)
    (Z : CompactCoefficient A.dimension r) (c : NativeCutoff A i K) (s : ℤ)
    (u Pu : Chart A.dimension r s)
    (hPu : ∀ g : P046.SignedTests.Test A.dimension r,
      P046.SignedTests.distribution A.dimension r s u (strongTest (A:=A) C Z g) =
        P046.SignedTests.distribution A.dimension r s Pu g)
    (g : P046.SignedTests.Test A.dimension r) :
    P046.SignedTests.distribution A.dimension r s (c.signedMultiplier r s u)
      (strongTest (A:=A) C Z g) =
    P046.SignedTests.distribution A.dimension r s
      (localizedRHS (fun j => compactMatrixOfCoefficient (C j)) c s u Pu) g :=
  localized_weak_graph (fun j => compactMatrixOfCoefficient (C j))
    (compactMatrixOfCoefficient Z) c s u Pu hPu g

/-- Every localized test is supported in the same outer plateau. -/
theorem inner_test_support (c : NestedCutoffs A i K) (r : ℕ)
    (g : P046.SignedTests.Test A.dimension r) :
    tsupport (c.inner.cutoffTest r g : A.Model → NativeE r) ⊆ c.outer.plateau := by
  change tsupport (fun x => c.inner.value x • g x) ⊆ c.outer.plateau
  exact (tsupport_smul_subset_left c.inner.value g).trans
    (c.inner.support_subset.trans (c.actual_nested_supports.2.2.1.trans c.outer.contains))

/-- Localization needs the original graph only on the same inner-cutoff
Schwartz tests, whose support lies in the outer plateau. No equation is imposed
on tests outside the physical chart. -/
theorem same_P046_weak_graph_on_inner
    (C : Fin A.dimension → CompactCoefficient A.dimension r)
    (Z : CompactCoefficient A.dimension r) (c : NativeCutoff A i K) (s : ℤ)
    (u Pu : Chart A.dimension r s)
    (hPu : ∀ g : P046.SignedTests.Test A.dimension r,
      P046.SignedTests.distribution A.dimension r s u
        (strongTest (A:=A) C Z (c.cutoffTest r g)) =
      P046.SignedTests.distribution A.dimension r s Pu (c.cutoffTest r g))
    (g : P046.SignedTests.Test A.dimension r) :
    P046.SignedTests.distribution A.dimension r s (c.signedMultiplier r s u)
      (strongTest (A:=A) C Z g) =
    P046.SignedTests.distribution A.dimension r s
      (localizedRHS (fun j => compactMatrixOfCoefficient (C j)) c s u Pu) g := by
  change P046.SignedTests.distribution A.dimension r s (c.signedMultiplier r s u)
    (testOperator (fun j => compactMatrixOfCoefficient (C j)) (compactMatrixOfCoefficient Z) g) = _
  rw [signed_commutator]
  change P046.SignedTests.distribution A.dimension r s u
    (strongTest (A:=A) C Z (c.cutoffTest r g)) + _ = _
  rw [hPu,localizedRHS,distribution_add,cutoff_distribution]

end P053.E26
