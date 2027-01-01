import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualBoundaryCoordinate
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09OutwardFirstCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryTransitionMinor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalBoundaryOrientation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

theorem tangentialTrace_native_coordinate (p : Bc) (β : OmegaF x d n hn 3)
    (u : Fin 3 → ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    u ∈ (extChartAt IB p).target →
    nativeCoordinate IB 3 (tangentialTrace x d n hn 3 β).val p u
      (fun j => Pi.single j (1 : ℝ)) =
      nativeCoordinate IF 3 β.val p.val (tangentialInsertCLM4 u) boundaryFrame := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  intro hu
  let i : Bc → Fc := Subtype.val
  let T := (extChartAt IB p).target
  have hd := boundaryCoordinate_domain x d n hn p
  have huD : u ∈ mapDomain IF IB i p p.val := hd.symm ▸ hu
  have heq : ∀ᶠ w in 𝓝[T] u, coordMap IF IB i p p.val w = tangentialInsertCLM4 w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact boundaryCoordinate_eq x d n hn p w hw
  have hD := tangentialInsertCLM4.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq heq
    (boundaryCoordinate_eq x d n hn p u hu)
  have hDeriv : fderivWithin ℝ (coordMap IF IB i p p.val) T u = tangentialInsertCLM4 :=
    hD.fderivWithin (uniqueDiffOn_extChartAt_target p u hu)
  change nativeCoordinate IB 3 (rawPullback IF IB i 3 β.val) p u
    (fun j => Pi.single j (1 : ℝ)) = _
  rw [nativeCoordinate_rawPullback IF IB (actualBoundary_inclusion_smooth x d n hn)
    p p.val 3 β.val huD, hd, hDeriv, boundaryCoordinate_eq x d n hn p u hu]
  apply congrArg (nativeCoordinate IF 3 β.val p.val (tangentialInsertCLM4 u))
  funext j
  exact tangentialInsert_single j

/-- Outward-first, not inward-first: relative to the retained native frame
the boundary integration uses the negative of the old normal-first sign. -/
def outwardBoundarySign (p : Bc) (u : Fin 3 → ℝ) : ℝ :=
  -actualBoundaryCoordinateCalibration x d n hn p u

theorem outwardBoundarySign_square (p : Bc) (u : Fin 3 → ℝ) :
    outwardBoundarySign x d n hn p u ^ 2 = 1 := by
  simp [outwardBoundarySign, actualBoundaryCoordinateCalibration_sq]

#print axioms tangentialTrace_native_coordinate
#print axioms outwardBoundarySign_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
