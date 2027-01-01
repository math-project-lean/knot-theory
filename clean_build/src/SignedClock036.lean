import SilentPhysicalDeck036
import ClockEntries036

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open KnotHolonomy.Dots.SharedGeometry P040MP07 P040DG11 P040DG11.Coefficient DG01 DG01.RationalCap PD05 PD06 P040DG03 P040DG06 DG07 Metric

open SourceCapAngularNormalBox SourceCapSmallRadialBody SourceActualCapSlitSheets SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry

@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

open P040Sphere

open DG08 CurrentCoefficients MP01Port SC36P035 MP05986
open SourceCapClockwiseDeck SourceCapSourceNormalSign
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open scoped TensorProduct
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "φ₁" => (currentNumberedRadialSheet x d n hn)
local notation "prev₁" => (currentPreviousSheet n)
local notation "l₁" => (currentOriginalOrderedSurfaceLoop x)
local notation "cw₁" => (capClockwiseSlitIndex x d n)



local notation "E₃" => (fun j i => currentFilledComplexMembrane x d n hn j i)
local notation "Q₃" => (Qform x d n hn)
local notation "K₃" => (fun (j : CapSlitCoverFiber x d n) (i : Fin 2) =>
    extendCap x d n (capCycle x d n hn j (l₁ i)))
local notation "W₃" => (fun i j => (sourceW x i j : ℂ))
open scoped Classical

def clockMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  if sourceNormalSign x d = 1 then (fun i j => W₃ i j) else (fun i j => W₃ j i)

theorem clock_entries [NeZero n] (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (h : ActualPairingRealizationGoal)
    (j k : Fin n) (hj : 0 < j.val) (hk : 0 < k.val) (i l : Fin 2) :
    Q₃ (E₃ j i) (E₃ k l) =
      circulant n (clockMatrix x d i l) (clockMatrix x d l i) j k := by
  unfold clockMatrix circulant
  rcases sourceNormalSign_cases x d with hs | hs
  · have hq := two_entries x d n hn raw h (φ₁ j) (φ₁ k) i l
    rw [same_entry x d n hn j i hj hs,same_entry x d n hn k l hk hs] at hq
    have ht : cw₁ (φ₁ j) = φ₁ k ↔ k+1=j := eq_comm.trans (sheet_eq_pos x d n hn k j hj hs)
    have hf : φ₁ j = φ₁ k ↔ j=k := (φ₁).injective.eq_iff
    simpa only [hs,if_true,hf,sheet_eq_pos x d n hn j k hk hs,ht] using hq
  · have hq := two_entries x d n hn raw h (φ₁ (prev₁ j)) (φ₁ (prev₁ k)) i l
    rw [reverse_entry x d n hn j i hj hs,reverse_entry x d n hn k l hk hs] at hq
    have ht : cw₁ (φ₁ (prev₁ j)) = φ₁ (prev₁ k) ↔ j+1=k :=
      eq_comm.trans (sheet_eq_neg x d n hn k j hk hj hs)
    have hf : φ₁ (prev₁ j) = φ₁ (prev₁ k) ↔ j=k :=
      (φ₁).injective.eq_iff.trans (prev_eq n hn j k hj hk)
    have hs' : sourceNormalSign x d ≠ 1 := by rw [hs]; norm_num
    simp only [map_neg,LinearMap.neg_apply,neg_neg,hf,sheet_eq_neg x d n hn j k hj hk hs,ht] at hq
    simp only [hs',if_false]
    refine hq.trans ?_
    split_ifs <;> ring

#print axioms clockMatrix
#print axioms clock_entries
end Knot036.Membrane
end
