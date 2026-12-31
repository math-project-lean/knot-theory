import KnotHolonomy.ProofExecution20261113.OriginalBoundaryNormalFormDeterminesEveryBasedPositiveMeridian
import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalFlatDifferencePreservesEveryMeridionalCondition
import KnotHolonomy.ProofExecution20261113.OriginalBasedIncomingMeridianGeneratesTheEntireFundamentalGroup
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.ProofExecution20261020
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 13500000
open KnotHolonomy.ProofExecution20261113
open OriginalPositiveMeridianHasTheSameConjugacyClassOnEveryActualSlice
open OriginalFlatBoundaryModelsHaveTheActualPositiveMeridianOnTheirOwnCollar
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
set_option maxHeartbeats 16800000
open MeasureTheory KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.SphereIntegration
open OriginalBoundaryNormalFormDeterminesEveryBasedPositiveMeridian
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
open OriginalBasedIncomingMeridianGeneratesTheEntireFundamentalGroup
open OriginalFinitePhysicalFlatDifferencePreservesEveryMeridionalCondition
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge

theorem the_true_flat_limit_is_meridional_and_is_the_unique_based_gauge_transform_on_the_incoming_end :
  ∀ (K : Representative) (ν ell : ℕ) (freq : ℝ), 0 < (ν : ℝ) → (ν : ℝ) * freq = (ell : ℝ) →
    ∀ (A B : FlatConnection K), BoundaryModel.NormalForm K ν ell B.val →
    MemLp (fun p => formRows ν A.val p - formRows ν B.val p) 2 (patchedConeMeasure K (ν : ℝ)) →
    ∀ (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x),
      let μ := collarBasedPositiveMeridian K b p
      (∃ u : SU2, holonomy A b μ = u * deckHolonomy freq 0 (Multiplicative.ofAdd (1, 0)) * u⁻¹) ∧
      (K = unknotRepresentative →
        ∃ u : SU2, (∀ c : FundamentalGroup (Complement K) b, holonomy A b c = u * holonomy B b c * u⁻¹) ∧
          ∃! g : Gauge K, g.val b = u ∧ act g B.val = A.val) := by
  intro K ν ell freq hν hfreq A B hnormal hL b p μ
  obtain ⟨hAB,hclass⟩ :=
    a_finite_physical_difference_of_flat_connections_preserves_the_true_su2_meridian_class
      K ν A B hν hL b p
  constructor
  · exact (hclass (deckHolonomy freq 0 (Multiplicative.ofAdd (1, 0)))).mpr
      (the_actual_boundary_normal_form_forces_the_prescribed_deck_holonomy_up_to_conjugation_at_every_basepoint
        K ν ell freq hν hfreq B hnormal b p)
  intro hK
  obtain ⟨u,hu⟩ := hAB
  have hgen (c : FundamentalGroup (Complement K) b) : ∃ n : ℤ, c = μ ^ n := by
    subst K
    exact the_literal_positive_meridian_on_the_incoming_unknot_generates_the_entire_actual_fundamental_group
      b p c
  have hall (c : FundamentalGroup (Complement K) b) :
      holonomy A b c = u * holonomy B b c * u⁻¹ := by
    obtain ⟨n,hn⟩ := hgen c
    change holonomy A b μ = u * holonomy B b μ * u⁻¹ at hu
    rw [hn, map_zpow, map_zpow, hu]
    simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj u) (holonomy B b μ) n).symm
  exact ⟨u,hall,
    (the_two_actual_flat_connections_have_a_unique_intertwining_gauge_at_the_prescribed_base_value_exactly_for_holonomy_conjugacy
      K B A b u).mp hall⟩

end KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
