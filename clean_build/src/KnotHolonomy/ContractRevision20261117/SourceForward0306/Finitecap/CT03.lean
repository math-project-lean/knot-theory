import P031CT03ActualEuler

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4096
open Set Topology CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open GP031045V2 Geometry.GP03.OriginalEulerRanks CT03RationalCoefficient
open CT03Construction CT03ClosedEulerMV

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- Original CT03 on the fixed original W and actual closed X. Every rank
is an actual singular-homology rank; there is no free Euler target or
TopologyData field standing for the desired result. -/
structure CT03Data where
  ct02 : CT02Data x d n S
  ct02_exact : ct02 = actual_CT02Data_fromRaw x d n S
  originalIntegralFinite : ∀ k, Module.Finite ℤ (integralSingularHomology k (GlobalBlowup d.disk))
  originalRationalFinite : ∀ k, Module.Finite ℚ (HC (GlobalBlowup d.disk) k)
  originalRankComparison : ∀ k, Module.finrank ℚ (HC (GlobalBlowup d.disk) k) =
    Module.finrank ℤ (integralSingularHomology k (GlobalBlowup d.disk))
  closedIntegralFinite : letI := actualAmbientTopology x d S.completion
    ∀ k, Module.Finite ℤ (integralSingularHomology k (ActualTwoCapAttachment x d S.completion))
  closedRationalFinite : letI := actualAmbientTopology x d S.completion
    ∀ k, Module.Finite ℚ (HC (ActualTwoCapAttachment x d S.completion) k)
  closedRankComparison : letI := actualAmbientTopology x d S.completion
    ∀ k, Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) k) =
      Module.finrank ℤ (integralSingularHomology k (ActualTwoCapAttachment x d S.completion))
  originalEulerRankComparison :
    rationalEuler (GlobalBlowup d.disk) = ExceptionalPairing.eulerCharacteristic d.disk
  closedEulerRankComparison : chiX x d S.completion = integralChiX x d S.completion
  lowExactEulerBlock : letI := actualAmbientTopology x d S.completion
    (Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 1) : ℤ) -
      Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 0) = -1
  highExactEulerBlock : letI := actualAmbientTopology x d S.completion
    (Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 4) : ℤ) -
      Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 3) = 1
  middleRank : letI := actualAmbientTopology x d S.completion
    Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 2) = totalDoublePointCount d.disk
  euler : chiX x d S.completion = ExceptionalPairing.eulerCharacteristic d.disk + 2
  integralEuler : integralChiX x d S.completion = ExceptionalPairing.eulerCharacteristic d.disk + 2

/-- Construct the whole original CT03 packet from the same original
geometric inputs and actual CT02. The finite exact MV computation and
original coefficient map are used in the fields themselves. -/
def actual_CT03Data_fromRaw : CT03Data x d n S where
  ct02 := actual_CT02Data_fromRaw x d n S
  ct02_exact := rfl
  originalIntegralFinite := originalWIntegral_finite d.disk
  originalRationalFinite := originalWRational_finite d.disk
  originalRankComparison := actual_finrank_eq (GlobalBlowup d.disk)
  closedIntegralFinite := actual_closed_integral_finite x d S.completion
  closedRationalFinite := actual_closed_rational_finite x d S.completion
  closedRankComparison := actual_closed_rank_comparison x d S.completion
  originalEulerRankComparison := actual_original_euler_rank_comparison x d
  closedEulerRankComparison := actual_closed_euler_coefficient_comparison x d S.completion
  lowExactEulerBlock := (actual_closed_finite_euler_blocks x d n S).2.1
  highExactEulerBlock := (actual_closed_finite_euler_blocks x d n S).2.2.1
  middleRank := (P031CT03H2.actual_closedH2_finite_rank x d n S).2
  euler := actual_original_euler x d n S
  integralEuler := actual_original_integral_euler x d n S

/-- Exact literal rational rank-sum terminal required by the original CT03 contract. -/
theorem actual_CT03_original_euler :
    letI := actualAmbientTopology x d S.completion
    (∑ k ∈ Finset.range 5, (-1 : ℤ)^k *
      (Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) k) : ℤ)) =
        ExceptionalPairing.eulerCharacteristic d.disk + 2 :=
  (actual_CT03Data_fromRaw x d n S).euler

/-- The same terminal with the actual integral ranks on X. -/
theorem actual_CT03_original_integral_euler :
    letI := actualAmbientTopology x d S.completion
    (∑ k ∈ Finset.range 5, (-1 : ℤ)^k *
      (Module.finrank ℤ (integralSingularHomology k (ActualTwoCapAttachment x d S.completion)) : ℤ)) =
        ExceptionalPairing.eulerCharacteristic d.disk + 2 :=
  (actual_CT03Data_fromRaw x d n S).integralEuler

/-- Original W and actual closed X are finite in both coefficient systems,
and their respective integral/rational ranks agree in every degree. -/
theorem actual_CT03_finite_rank_comparison (k : ℕ) :
    letI := actualAmbientTopology x d S.completion
    Module.Finite ℤ (integralSingularHomology k (GlobalBlowup d.disk)) ∧
    Module.Finite ℚ (HC (GlobalBlowup d.disk) k) ∧
    Module.finrank ℚ (HC (GlobalBlowup d.disk) k) =
      Module.finrank ℤ (integralSingularHomology k (GlobalBlowup d.disk)) ∧
    Module.Finite ℤ (integralSingularHomology k (ActualTwoCapAttachment x d S.completion)) ∧
    Module.Finite ℚ (HC (ActualTwoCapAttachment x d S.completion) k) ∧
    Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) k) =
      Module.finrank ℤ (integralSingularHomology k (ActualTwoCapAttachment x d S.completion)) := by
  let D := actual_CT03Data_fromRaw x d n S
  exact ⟨D.originalIntegralFinite k,D.originalRationalFinite k,D.originalRankComparison k,
    D.closedIntegralFinite k,D.closedRationalFinite k,D.closedRankComparison k⟩

#print axioms actual_CT03Data_fromRaw
#print axioms actual_CT03_original_euler
#print axioms actual_CT03_original_integral_euler
#print axioms actual_CT03_finite_rank_comparison
end KnotHolonomy.ContractRevision20261117.SourceForward0306
