import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
import KnotHolonomy.ContractRevision20261020.NativeLocalWeakFourMembership

/-! Local compact L4 membership of each nonterminal member of the SAME
E21 canonical full-cover family follows from its actual weak scalar tests.
The carrier-free compact-cutoff theorem is reused. SOURCE CANDIDATE. -/
/-! E21 SOURCE CANDIDATE. Compact L4 for nonterminal jets, H3-to-local-
L-infinity for the SAME zero jet at the terminal budget, and the SAME
actual B/Gamma weak product equation are used. No L-infinity convergence
of the approximants or global L4 condition is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverPartials
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance e21CanonicalCoverFourMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance e21CanonicalCoverFourBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- Every nonterminal member of the SAME original canonical cover
family is locally L4 on compact FULL-cover sets, including the axis. -/
theorem originalSobolev_canonicalCoverScalar_compact_memLp_four
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (degree k : ℕ)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin k)
    (index : Fin (tensorRank degree j.val) → Fin 4) (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (canonicalCoverScalarCoefficient S hS s degree k u j.castSucc index out)
      4 (volume.restrict C) :=
  nativeLocalWeakScalar_compact_memLp_four _
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    (canonicalCoverScalarCoefficient S hS s degree k u j.castSucc index out)
    (fun i => canonicalCoverScalarPartial S hS s degree k u j i index out)
    (originalSobolev_canonicalCoverScalar_locallyL2 S hS q₀ s degree k u j.castSucc index out)
    (fun i => originalSobolev_canonicalCoverScalarPartial_locallyL2 S hS q₀ s degree k u j i index out)
    (fun i => originalSobolev_canonicalCoverScalar_test_identity S hS q₀ s degree k u j i index out)
    C hC hCU

#print axioms originalSobolev_canonicalCoverScalar_compact_memLp_four
end KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
