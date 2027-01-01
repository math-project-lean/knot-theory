import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01FullCapDeckHomeomorph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapAxisUniqueness
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier
open SourceCapFullDiskTransition SourceActualCapPositiveDeck
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualFullCapNegativeDeck_projection (n : ℕ) (e : CapFilledCarrier x d n) :
    capBranchedProjection x d n (actualFullCapNegativeDeck x d n e)=capBranchedProjection x d n e := by
  have h := actualFullCapPositiveDeck_projection x d n (actualFullCapNegativeDeck x d n e)
  rw [actualFullCapPositive_negative] at h
  exact h.symm

theorem actualFullCapNegativeDeck_axis (n : ℕ) (p : CapSurface x) :
    actualFullCapNegativeDeck x d n (capBranchInclusion x d n p)=capBranchInclusion x d n p := rfl

/-- An internal continuation theorem: the punctured equivariance law must be
produced for the actual frame, not supplied as a new SOURCE hypothesis. -/
theorem actualFullCapDeck_equivariance_extend {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (n : ℕ) (hn : 0<n) (f : CapFilledCarrier x d n → Y) (rho : Y → Y)
    (hf : Continuous f) (hrho : Continuous rho)
    (hpuncture : ∀ a, f (capCoverInclusion x d n (capPositiveDeck x d n a))=
      rho (f (capCoverInclusion x d n a))) :
    ∀ e, f (capFilledPositiveDeck x d n e)=rho (f e) := by
  have h := actualFullCapExtensions_unique x d n
    (f ∘ capFilledPositiveDeck x d n) (rho ∘ f)
    (hf.comp (actualFullCapPositiveDeck_continuous x d n hn)) (hrho.comp hf)
    hpuncture
  intro e
  exact congrFun h e

/-- The actual branch is fixed by the positive deck map, so any continuously
extended equivariant section has values in the fixed subspace at the axis. -/
theorem actualFullCapDeck_axis_constraint {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (n : ℕ) (hn : 0<n) (f : CapFilledCarrier x d n → Y) (rho : Y → Y)
    (hf : Continuous f) (hrho : Continuous rho)
    (hpuncture : ∀ a, f (capCoverInclusion x d n (capPositiveDeck x d n a))=
      rho (f (capCoverInclusion x d n a))) (p : CapSurface x) :
    rho (f (capBranchInclusion x d n p))=f (capBranchInclusion x d n p) := by
  have h := actualFullCapDeck_equivariance_extend x d n hn f rho hf hrho hpuncture
    (capBranchInclusion x d n p)
  rw [actualFullCapPositiveDeck_axis] at h
  exact h.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapNegativeDeck_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapDeck_equivariance_extend
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapDeck_axis_constraint
