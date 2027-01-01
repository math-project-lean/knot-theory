import BoundaryFibreCoordinates
import FamilyCovariantEnergy
import PrincipalTraceFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualPairOrderedCore BoundaryActualJetFamilies BoundaryActualConnection
open P038.FamilyCovariantEnergy P038.FamilyJets P038.BoundaryCoordinates
namespace P038.BoundaryOrdinaryEnergy
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "C" => connection S hS side
local notation "B" => (fun _ : (A).Chart => colour)
local notation "g" => BoundaryActualMetric.metric S hS side

def energy (i : (A).Chart) (m : ℕ) (s : BoundaryActualCore.Core S hS side) (x : (A).Model) : ℝ :=
  ordinaryEnergy B C i 0 m (rankTransport S hS side 0) (scalarCore S hS side s) x +
    ordinaryEnergy B C i 1 m (rankTransport S hS side 1) (covectorCore S hS side s) x

theorem energy_nonneg (i : (A).Chart) (m : ℕ) (s : BoundaryActualCore.Core S hS side) (x : (A).Model) :
    0 ≤ energy S hS side i m s x :=
  add_nonneg (ordinaryEnergy_nonneg B C i 0 m _ _ x) (ordinaryEnergy_nonneg B C i 1 m _ _ x)

theorem family_pair_energy (i : (A).Chart) (m : ℕ) (s : BoundaryActualCore.Core S hS side) (x : (A).Model) :
    familyJetPairing C g (scalarCore S hS side s) (scalarCore S hS side s) m i x +
      familyJetPairing C g (covectorCore S hS side s) (covectorCore S hS side s) m i x =
      pairJetEnergy S hS side s m i x := by
  unfold familyJetPairing pairJetEnergy
  rw [← Finset.sum_add_distrib]
  rfl

theorem scalar_ordinary (i : (A).Chart) (m : ℕ) (s : BoundaryActualCore.Core S hS side) (x : (A).Model) :
    ordinaryEnergy B C i 0 m (rankTransport S hS side 0) (scalarCore S hS side s) x =
      ∑ a : JetIndex 3 m, ‖iteratedFDeriv ℝ a.1.val (fun y => colour (s.val i y).1) x
        (reverseBasisTuple 3 a.1.val a.2)‖^2 := by
  classical
  unfold ordinaryEnergy
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Fintype.sum_unique]
  rfl

theorem covector_ordinary (i : (A).Chart) (m : ℕ) (s : BoundaryActualCore.Core S hS side) (x : (A).Model) :
    ordinaryEnergy B C i 1 m (rankTransport S hS side 1) (covectorCore S hS side s) x =
      ∑ a : JetIndex 3 m, ∑ j : Fin 3,
        ‖iteratedFDeriv ℝ a.1.val (fun y => colour ((s.val i y).2
          (EuclideanSpace.basisFun (Fin 3) ℝ j))) x
        (reverseBasisTuple 3 a.1.val a.2)‖^2 := by
  classical
  unfold ordinaryEnergy
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k hk
  rw [P038Commutator.sum_function_fin_one,Finset.sum_comm]
  rfl

/-- Every original scalar/covector derivative, exactly the original four probes. -/
theorem energy_eq_four_probes (i : (A).Chart) (m : ℕ) (s : BoundaryActualCore.Core S hS side) (x : (A).Model) :
    energy S hS side i m s x =
      P038.FiniteCoefficientEnergy.coefficientEnergy slots.toContinuousLinearMap m (s.val i) x := by
  classical
  rw [energy,scalar_ordinary,covector_ordinary,← Finset.sum_add_distrib]
  unfold P038.FiniteCoefficientEnergy.coefficientEnergy
  apply Finset.sum_congr rfl
  intro a ha
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [ContinuousLinearEquiv.coe_coe,slots_zero,slots_succ]
  rfl

end P038.BoundaryOrdinaryEnergy
