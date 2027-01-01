import KnotHolonomy.ContractRevision20261114.ActualCapComplexLinearDifferential030
noncomputable section
set_option autoImplicit false
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030

theorem finiteForm_degree_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : Module.finrank ℝ E < k)
    (a : E [⋀^Fin k]→L[ℝ] ℂ) : a = 0 := by
  ext v
  have h : ¬ LinearIndependent ℝ v := by
    intro h
    have hcard := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact (not_le_of_gt hk) hcard
  exact a.toAlternatingMap.map_linearDependent v h

theorem ordinaryOutOfRange (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : 4 < k)
    (a : capComplexSmoothSubmodule x d n hn k) : a = 0 := by
  apply Subtype.ext
  funext p
  exact finiteForm_degree_vanish (E := E4) (by simpa [E4, finrank_euclideanSpace_fin] using hk) (a.val p)

#print axioms ordinaryOutOfRange
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
