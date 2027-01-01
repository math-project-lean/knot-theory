import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08BoundaryLiftDerivativeSupport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualBoundaryNeighborhoods
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 SC05 SC07 SC08 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Mi" => ↥(capInteriorOpen x d n hn)
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)
local notation "OB" => OmegaB x d n hn
local notation "OF" => OmegaF x d n hn
def filledToGerm (k : ℕ) := (piR x d n hn k).comp (filledInteriorRestriction x d n hn k)
theorem filledToGerm_eq_of_local (U : TopologicalSpace.Opens Fc) (hB : Bc ⊆ U)
    (k : ℕ) (a b : OF k)
    (h : fillRestrictOpen x d n hn U k a = fillRestrictOpen x d n hn U k b) :
    filledToGerm x d n hn k a = filledToGerm x d n hn k b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  apply (quotient_eq_iff_boundary_germ x d n hn k _ _).mpr
  refine ⟨U,U.isOpen,hB,?_⟩
  intro p hp
  let q : U := ⟨p.val,hp⟩
  have he := congrArg (fun z : NativeSmooth (M:=U) IF k => z.val q) h
  have hi := sc08OpenInclusionDeriv IF U q
  change (a.val p.val).compContinuousLinearMap (mfderiv IF IF (Subtype.val : U → Fc) q) =
    (b.val p.val).compContinuousLinearMap (mfderiv IF IF (Subtype.val : U → Fc) q) at he
  rw [hi] at he
  have hraw : a.val p.val = b.val p.val := he
  exact congrArg (fun l : E4 [⋀^Fin k]→L[ℝ] ℂ =>
    l.compContinuousLinearMap (mfderiv IM IF (Subtype.val : Mi → Fc) p)) hraw
#print axioms filledToGerm_eq_of_local
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
