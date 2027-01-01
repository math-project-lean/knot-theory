import DG10R989StableSeeds
noncomputable section
set_option autoImplicit false
open KnotHolonomy.Dots.SharedGeometry
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R990
abbrev E2 := EuclideanSpace ℝ (Fin 2)
def sourcePairFrame : E4 ≃L[ℝ] (E2×E2) :=
 (LinearEquiv.ofFinrankEq (R := ℝ) E4 (E2×E2) (by simp [E2])).toContinuousLinearEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R990
