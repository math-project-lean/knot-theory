import KnotHolonomy.ProofExecution20261113.Original0306Assumption
import KnotHolonomy.ProofExecution20261113.SourceAnnulusBoundary
import KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover

noncomputable section

open Set
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts
open DifferentialGeometry.Topology
open scoped Topology BigOperators Classical ContDiff Manifold

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.Original0306SuppliesTheActualSourceDiskTopology

universe u

def ExpectedActualSourceAnnulusRanks : Prop :=
  ∀ {K : Representative} (d : ImmersedDisk K),
    Module.finrank ℤ (integralSingularHomology 0 (PuncturedSource d)) = 1 ∧
    Module.finrank ℤ (integralSingularHomology 1 (PuncturedSource d)) = 1 ∧
    Module.finrank ℤ (integralSingularHomology 2 (PuncturedSource d)) = 0 ∧
    TopologyData.surfaceEuler (d := d) = 0

def ExpectedActualSourceDiskTopologyAndBulk : Prop :=
  Original0306Assumption.OriginalInput →
    ∀ (x : SourcePoint) (d : x.WorkingDisk),
      ∃ T : TopologyData d.disk,
        T.Conditions ∧
        Function.Bijective (ExceptionalPairing.exceptionalCombination d.disk) ∧
        (∀ y z : ActualDoublePoint d.disk,
          T.pairing (ExceptionalPairing.exceptionalClass d.disk y)
            (ExceptionalPairing.exceptionalClass d.disk z) = if y = z then -1 else 0) ∧
        T.surface = ExceptionalPairing.exceptionalCombination d.disk
          (fun y => if y.val ∈ positiveDoubleImages d.disk.map then (-2 : ℤ) else 0) ∧
        T.pairing T.surface T.surface = -4 * (positiveDoublePointCount d.disk : ℤ) ∧
        ExceptionalPairing.RemainingHomologySizes d.disk ∧
        ExceptionalPairing.positiveIndex d.disk T.pairing = 0 ∧
        ExceptionalPairing.negativeIndex d.disk T.pairing = totalDoublePointCount d.disk ∧
        ExceptionalPairing.signature d.disk T.pairing = -(totalDoublePointCount d.disk : ℤ) ∧
        ExceptionalPairing.eulerCharacteristic d.disk = (totalDoublePointCount d.disk : ℤ) ∧
        ExceptionalPairing.eulerCharacteristic d.disk +
          ExceptionalPairing.signature d.disk T.pairing = 0 ∧
        TopologyData.surfaceEuler (d := d.disk) = 0 ∧
        ∀ (ν : ℕ) (S : SourceRaw.{u} x d ν) (κ monopole : ℝ),
          T.bulk S κ monopole =
            8 * κ + 2 * (1 - 4 * (x.omega : ℝ)) * monopole -
              32 * (x.omega : ℝ)^2 * (positiveDoublePointCount d.disk : ℝ)

open CategoryTheory
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover

/-- Low-degree homology of the supplied punctured source, using its actual annulus. -/
theorem the_same_original_source_annulus_has_its_actual_homology_ranks :
    ExpectedActualSourceAnnulusRanks := by
  intro K d
  let _ : ContractibleSpace Completion.ClosedAnnulusTime :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
  let retraction :=
    (SourceAnnulusBoundary.actualSourceAnnulus K d).toHomotopyEquiv.trans
      (productContractibleHomotopyEquivZ Circle Completion.ClosedAnnulusTime)
  let h0Circle : HnZ 0 Circle ≃ₗ[ℤ] ℤ :=
    (asIso ((TopCat.of Circle).singularHomology₀ε integerCoefficient)).toLinearEquiv.trans
      integerCoefficientLinearEquiv
  have h0 : Module.finrank ℤ (integralSingularHomology 0 (PuncturedSource d)) = 1 := by
    change Module.finrank ℤ (HnZ 0 (PuncturedSource d)) = 1
    exact ((homotopyEquivHnZLinearEquiv 0 retraction).trans h0Circle).finrank_eq.trans
      (Module.finrank_self ℤ)
  have h1 : Module.finrank ℤ (integralSingularHomology 1 (PuncturedSource d)) = 1 := by
    change Module.finrank ℤ (HnZ 1 (PuncturedSource d)) = 1
    exact ((homotopyEquivHnZLinearEquiv 1 retraction).trans
      circleH1CoordinatesZ).finrank_eq.trans (Module.finrank_self ℤ)
  have h2 : Module.finrank ℤ (integralSingularHomology 2 (PuncturedSource d)) = 0 := by
    let clockEquiv := homotopyEquivHnZLinearEquiv 2
      (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm.toHomotopyEquiv
    let e := (homotopyEquivHnZLinearEquiv 2 retraction).trans clockEquiv
    let _ : Subsingleton (HnZ 2 ClockZ) := clockH2_subsingletonZ
    let _ : Subsingleton (HnZ 2 (PuncturedSource d)) :=
      ⟨fun x y => e.injective (Subsingleton.elim (e x) (e y))⟩
    change Module.finrank ℤ (HnZ 2 (PuncturedSource d)) = 0
    exact Module.finrank_eq_zero_of_subsingleton ℤ (HnZ 2 (PuncturedSource d))
  refine ⟨h0, h1, h2, ?_⟩
  norm_num [TopologyData.surfaceEuler, Finset.sum_range_succ, h0, h1, h2]

/-- The original 3.6 assumption supplies one actual intersection pairing and
surface cycle before any later singularity degree or raw datum is chosen. -/
theorem the_original_0306_chooses_actual_topology_for_every_source_disk :
    ExpectedActualSourceDiskTopologyAndBulk.{u} := by
  intro hInput x d
  have hExceptional : ExceptionalPairing.Output := hInput.2
  obtain ⟨zW, zS, Q, s, hW, hS, hQ, hBasis, hRep, hDiag, hSurface, hSquare,
    hRemaining, hPos, hNeg, hSig, hEuler, hCancel⟩ := hExceptional.2.2 _ d.disk
  let T : TopologyData d.disk := ⟨zW, zS, Q, s⟩
  have hTEuler := (the_same_original_source_annulus_has_its_actual_homology_ranks d.disk).2.2.2
  refine ⟨T, ⟨hW, hS, hQ, hRep⟩, hBasis, hDiag, hSurface, hSquare, hRemaining,
    hPos, hNeg, hSig, hEuler, hCancel, hTEuler, ?_⟩
  intro ν S κ monopole
  have hRealCancel : (ExceptionalPairing.eulerCharacteristic d.disk : ℝ) +
      (ExceptionalPairing.signature d.disk T.pairing : ℝ) = 0 := by
    exact_mod_cast hCancel
  have hRealSquare : (T.pairing T.surface T.surface : ℝ) =
      -4 * (positiveDoublePointCount d.disk : ℝ) := by
    exact_mod_cast hSquare
  unfold TopologyData.bulk
  rw [hRealCancel, hTEuler, hRealSquare]
  push_cast
  ring


end KnotHolonomy.ProofExecution20261113.Original0306SuppliesTheActualSourceDiskTopology
