import KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetFamilies

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open scoped ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetFamilies
namespace P038.FamilyJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {q : ℕ} {R : NativeLinearTransport A (fun i => NativeOrdered A.dimension q (V i))}

abbrev familyJet (C : LocalConnectionCoefficients A V)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R) :=
  coreJet C s

theorem familyJet_succ (C : LocalConnectionCoefficients A V)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R)
    (k : ℕ) (i : A.Chart) (x : A.Model) :
    familyJet C s (k+1) i x = orderedCovariantTensor C i (familyJet C s k i) x := rfl

theorem familyJet_smooth (C : LocalConnectionCoefficients A V)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) (k : ℕ) (i : A.Chart) :
    ContDiffOn ℝ ∞ (familyJet C s k i) (A.domain i) := coreJet_smooth C s hC hΓ k i

def familyJetPairing (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R)
    (m : ℕ) (i : A.Chart) (x : A.Model) : ℝ :=
  ∑ k ∈ Finset.range (m+1), nativeOrderedPairing g i x (familyJet C s k i x) (familyJet C t k i x)

end P038.FamilyJets
