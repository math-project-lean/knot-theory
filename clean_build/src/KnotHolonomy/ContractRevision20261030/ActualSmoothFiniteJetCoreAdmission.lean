import KnotHolonomy.ContractRevision20261021.BracketGraphTerm

/-!
SOURCE_ONLY: no elaboration or kernel receipt exists.

Direct admission into the literal original E21 orbifold core. Its source
definition is SmoothTensor + finitely many actual jet MemLp assertions +
OrbifoldSmoothTensor; it has no compact-support field. This file therefore
adds no end cutoff and proves no maximal/minimal-domain density theorem.

The smooth representative and its global finite physical jet norms are
separate actual output obligations. The hypotheses here expose the exact
constructor they must satisfy, and are not added to any final contract
Input. The physical tensor, original measure, native covariant derivative,
and literal weight-one coordinates remain unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualSmoothFiniteJetCoreAdmission
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The exact constructor, with no support hypothesis and no change in
the original rank, finite order, measure, derivative, or tensor. -/
def actualSmoothFiniteJetCore (p k : ℕ) (T : CovariantTensor S.bundle p)
    (hT : SmoothTensor AdjointModel T)
    (hcover : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (hjets : ∀ j : Fin (k+1),
      MemLp (weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
        coefficientBasis (fun _ => 1) T j.val) 2 S.measure) :
    OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k :=
  ⟨⟨T,hT,hjets⟩,hcover⟩

theorem actualSmoothFiniteJetCore_value (p k : ℕ) (T : CovariantTensor S.bundle p)
    (hT : SmoothTensor AdjointModel T)
    (hcover : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (hjets : ∀ j : Fin (k+1),
      MemLp (weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
        coefficientBasis (fun _ => 1) T j.val) 2 S.measure) :
    (actualSmoothFiniteJetCore S p k T hT hcover hjets).val.val = T := rfl

/-- The original completed zero jet of the directly admitted core is
literally the given original H0 zero jet. This proves same-value admission
and does not infer an unsupplied global higher-jet estimate. -/
theorem actualSmoothFiniteJetCore_zeroJet_eq
    (p k : ℕ) (v : OriginalTensorSobolevModule S p 0) (T : CovariantTensor S.bundle p)
    (hT : SmoothTensor AdjointModel T)
    (hcover : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (hjets : ∀ j : Fin (k+1),
      MemLp (weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
        coefficientBasis (fun _ => 1) T j.val) 2 S.measure)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T) :
    (ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k
        (actualSmoothFiniteJetCore S p k T hT hcover hjets)).val 0 = v.val 0 := by
  let b := actualSmoothFiniteJetCore S p k T hT hcover hjets
  have hcore := originalCore_physical_self S p k b
  apply Lp.ext
  filter_upwards [hcore,hphysical] with q hq hv
  change weightedTensor AdjointModel S.metricData.metric coefficientBasis
    (fun _ => 1) T q = (1 : ℝ) • _ at hq hv
  rw [one_smul] at hq hv
  exact hq.symm.trans hv

#print axioms actualSmoothFiniteJetCore
#print axioms actualSmoothFiniteJetCore_value
#print axioms actualSmoothFiniteJetCore_zeroJet_eq
end KnotHolonomy.ContractRevision20261030.ActualSmoothFiniteJetCoreAdmission
end
