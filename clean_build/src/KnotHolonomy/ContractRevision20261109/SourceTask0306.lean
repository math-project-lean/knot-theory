import KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
import KnotHolonomy.ContractRevision20261028.Task0306
import KnotHolonomy.ContractRevision20261024.SourceFullRealLT
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.ContractRevision20261024.SourcePairingTranspose
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
namespace Task0306

/-- Literal original Input through the unchanged E28 alias. No index or
signature conclusion, SOURCE selector certificate or U is added. -/
abbrev Input : Prop :=
  KnotHolonomy.ContractRevision20261028.EndpointIndexContracts.Task0306.Input
/-- Actual previously supplied SOURCE mathematics, with no new premise. -/
theorem actualSourceFullRealLT_of_originalInput (hInput : Input) :
    ActualSourceFullRealLTGoal :=
  KnotHolonomy.ContractRevision20261024.SourceFullRealLT.actualSourceFullRealLT_of_originalInput
    hInput
end Task0306

/-- Actual SOURCE inertia at an original rational spectral point, derived from
the full-real theorem. Rationality is not a new classical restriction. -/
theorem sourceLTSignature_eq_neg_two (hInput : Task0306.Input)
    (x : TargetSpectralPoint) : SourceLTSignature x.m x.hm (x.omega : ℝ) = -2 := by
  exact Task0306.actualSourceFullRealLT_of_originalInput hInput x.m
    (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) x.hm) x.hm x.parameter x.spectral.1
end KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
end
