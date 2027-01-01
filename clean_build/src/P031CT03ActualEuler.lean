import CT03ClosedEulerMV
import CT03IntegralFiniteMV
import CT03RationalFiniteMV
import CT03OriginalWRationalHomology
import P031CT03PieceRanks
import P031CT03ClosedH2

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open Set Topology Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03Construction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing GP031044Record GP031045V2 GP031050
open CT01CurrentActualAmbientOpenCover
open Geometry.GP03.OriginalEulerRanks
open CT03ClosedEulerMV CT03IntegralFiniteMV CT03RationalFiniteMV CT03RationalCoefficient P031CT03Pieces
open KnotHolonomy.ContractRevision20261027
open NativeActualAmbientH1 NativeActualAmbientHigherHomology NativeActualAmbientHomologyConsequences
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

/-- The actual rational rank definition on the same closed attachment X. -/
def chiX : ℤ := by
  letI := actualAmbientTopology x d G
  exact rationalEuler (ActualTwoCapAttachment x d G)

/-- The integral rank definition on exactly that same X. -/
def integralChiX : ℤ := by
  letI := actualAmbientTopology x d G
  exact ∑ k ∈ Finset.range 5,
    (-1 : ℤ)^k * (Module.finrank ℤ (integralSingularHomology k (ActualTwoCapAttachment x d G)) : ℤ)

/-- Integral finiteness in every degree comes from the actual integral
open-cover MV triple, the original W computation, and the two actual caps
and seams. No closed-X finiteness premise is introduced. -/
theorem actual_closed_integral_finite (m : ℕ) :
    letI := actualAmbientTopology x d G
    Module.Finite ℤ (integralSingularHomology m (ActualTwoCapAttachment x d G)) := by
  letI := actualAmbientTopology x d G
  let K := actual_CT01Data x d G
  letI := originalWIntegral_finite d.disk m
  letI : Module.Finite ℤ (HZ (ambientRetainedOpen x d G) m) := retainedZHfinite x d G m
  letI : Module.Finite ℤ (HZ (ambientCapsOpen x d G) m) := capsZHfinite x d G m
  cases m with
  | zero =>
    exact mv_integral_finite_zero (X := TopCat.of (ActualTwoCapAttachment x d G))
      (U := ambientRetainedOpen x d G) (V := ambientCapsOpen x d G) K.ambient.1.1 K.ambient.1.2.1 K.ambient.1.2.2
  | succ j =>
    letI : Module.Finite ℤ (HZ ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) j) := overlapZHfinite x d G j
    exact mv_integral_finite_succ (X := TopCat.of (ActualTwoCapAttachment x d G))
      (U := ambientRetainedOpen x d G) (V := ambientCapsOpen x d G) K.ambient.1.1 K.ambient.1.2.1 K.ambient.1.2.2 j

/-- Rational finiteness in every degree, with the same original open-cover MV maps. -/
theorem actual_closed_rational_finite (m : ℕ) :
    letI := actualAmbientTopology x d G
    Module.Finite ℚ (HC (ActualTwoCapAttachment x d G) m) := by
  letI := actualAmbientTopology x d G
  let K := actual_CT01Data x d G
  letI : Module.Finite ℚ (HC (GlobalBlowup d.disk) m) := originalWRational_finite d.disk m
  letI : Module.Finite ℚ (HC (ambientRetainedOpen x d G) m) := retainedHCfinite x d G m
  letI : Module.Finite ℚ (HC (ambientCapsOpen x d G) m) := capsHCfinite x d G m
  cases m with
  | zero =>
    exact mv_rational_finite_zero (X := TopCat.of (ActualTwoCapAttachment x d G))
      (U := ambientRetainedOpen x d G) (V := ambientCapsOpen x d G) K.ambient.1.1 K.ambient.1.2.1 K.ambient.1.2.2
  | succ j =>
    letI : Module.Finite ℚ (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) j) := overlapHCfinite x d G j
    exact mv_rational_finite_succ (X := TopCat.of (ActualTwoCapAttachment x d G))
      (U := ambientRetainedOpen x d G) (V := ambientCapsOpen x d G) K.ambient.1.1 K.ambient.1.2.1 K.ambient.1.2.2 j

/-- Equality between literal integral and rational ranks, including torsion,
through the original absolute coefficient map and its torsion kernel. -/
theorem actual_closed_rank_comparison (m : ℕ) :
    letI := actualAmbientTopology x d G
    Module.finrank ℚ (HC (ActualTwoCapAttachment x d G) m) =
      Module.finrank ℤ (integralSingularHomology m (ActualTwoCapAttachment x d G)) := by
  letI := actualAmbientTopology x d G
  exact actual_finrank_eq (ActualTwoCapAttachment x d G) m

theorem actual_closed_euler_coefficient_comparison : chiX x d G = integralChiX x d G := by
  letI := actualAmbientTopology x d G
  unfold chiX integralChiX rationalEuler
  apply Finset.sum_congr rfl
  intro k _
  rw [actual_closed_rank_comparison x d G k]

/-- The original W Euler quantity is the original rank definition itself,
not a field selected from an arbitrary TopologyData witness. -/
theorem actual_original_euler_rank_comparison :
    rationalEuler (GlobalBlowup d.disk) = ExceptionalPairing.eulerCharacteristic d.disk := by
  unfold rationalEuler ExceptionalPairing.eulerCharacteristic
  apply Finset.sum_congr rfl
  intro k _
  have hk : Module.finrank ℚ (HC (GlobalBlowup d.disk) k) =
      Module.finrank ℤ (integralSingularHomology k (GlobalBlowup d.disk)) :=
    actual_finrank_eq (GlobalBlowup d.disk) k
  rw [hk]

private theorem originalWQoneZero : IsZero (HC (GlobalBlowup d.disk) 1) := by
  letI := actualGlobalBlowupH1_subsingleton d.disk
  letI : Subsingleton (HC (GlobalBlowup d.disk) 1) := actualRational_subsingleton (GlobalBlowup d.disk) 1
  exact ModuleCat.isZero_of_subsingleton _

private theorem originalWQfourZero : IsZero (HC (GlobalBlowup d.disk) 4) := by
  letI := actualGlobalBlowupH4_subsingleton d.disk
  letI : Subsingleton (HC (GlobalBlowup d.disk) 4) := actualRational_subsingleton (GlobalBlowup d.disk) 4
  exact ModuleCat.isZero_of_subsingleton _

universe u
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- The finite exact MV dimension sum for the actual same-clock cover.
It retains both nontrivial end blocks as evidence, rather than importing
a desired Euler value. -/
theorem actual_closed_finite_euler_blocks :
    letI := actualAmbientTopology x d S.completion
    (∀ k, k < 5 → Module.Finite ℚ (HC (ActualTwoCapAttachment x d S.completion) k)) ∧
    ((Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 1) : ℤ) -
      Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 0) = -1) ∧
    ((Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 4) : ℤ) -
      Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 3) = 1) ∧
    chiX x d S.completion = (totalDoublePointCount d.disk : ℤ) + 2 := by
  letI := actualAmbientTopology x d S.completion
  let K := actual_CT01Data x d S.completion
  have ru0 : Module.finrank ℚ (HC (ambientRetainedOpen x d S.completion) 0) = 1 := by
    rw [retainedHCrank x d S.completion 0]
    exact originalWRational_rank_zero d.disk
  have ru3 : Module.finrank ℚ (HC (ambientRetainedOpen x d S.completion) 3) = 1 := by
    rw [retainedHCrank x d S.completion 3]
    exact originalWRational_rank_three d.disk
  have h2 := P031CT03H2.actual_closedH2_finite_rank x d n S
  exact actual_cover_euler (X := TopCat.of (ActualTwoCapAttachment x d S.completion))
    (U := ambientRetainedOpen x d S.completion) (V := ambientCapsOpen x d S.completion) K.ambient.1.1 K.ambient.1.2.1 K.ambient.1.2.2
    (retainedHCzero x d S.completion 1 (originalWQoneZero x d))
    (capsHCzero x d S.completion 1 (by decide))
    (retainedHCzero x d S.completion 4 (originalWQfourZero x d))
    (capsHCzero x d S.completion 4 (by decide))
    (overlapHCzero x d S.completion 2 (by decide) (by decide))
    (capsHCzero x d S.completion 3 (by decide))
    (overlapH0rank x d S.completion) ru0 (capsH0rank x d S.completion)
    (overlapH3rank x d S.completion) ru3 (totalDoublePointCount d.disk) h2.1 h2.2

/-- Literal original CT03 terminal, on the actual closed-X homology ranks. -/
theorem actual_original_euler :
    chiX x d S.completion = ExceptionalPairing.eulerCharacteristic d.disk + 2 := by
  rw [(actual_closed_finite_euler_blocks x d n S).2.2.2,
    actualOriginalAmbientEulerCharacteristic d.disk]

/-- The same literal terminal also holds for the integral rank sum. -/
theorem actual_original_integral_euler :
    integralChiX x d S.completion = ExceptionalPairing.eulerCharacteristic d.disk + 2 := by
  rw [← actual_closed_euler_coefficient_comparison x d S.completion]
  exact actual_original_euler x d n S

#print axioms actual_closed_integral_finite
#print axioms actual_closed_rank_comparison
#print axioms actual_original_euler
#print axioms actual_original_integral_euler
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03Construction
