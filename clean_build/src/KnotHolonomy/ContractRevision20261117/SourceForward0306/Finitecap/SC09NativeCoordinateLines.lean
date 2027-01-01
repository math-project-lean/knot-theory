import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09HalfspaceMeasure
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09OutwardFirstCoefficient
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry

def nativeLine (j : Fin 4) (y : Fin 3 → ℝ) (t : ℝ) : E4 :=
  nativePlaneCoordinates.symm (j.insertNth (α := fun _ => ℝ) t y)

theorem nativeLine_deriv (j : Fin 4) (y : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (nativeLine j y) (filledFrame j) t := by
  have hc := nativePlaneCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (IF03.insertion_hasDerivAt 3 j y t)
  have hs : nativePlaneCoordinates.symm (Pi.single j (1 : ℝ)) = filledFrame j := by
    apply (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective
    funext i
    simp [nativePlaneCoordinates,filledFrame]
  rw [← hs]
  exact hc

/-- Chain rule along an actual native line, using only within derivatives
of the cap halfspace and no smooth exterior extension. -/
theorem nativeLine_coefficient_deriv {S : Set E4} (f : E4 → ℂ) (j : Fin 4)
    (y : Fin 3 → ℝ) (t : ℝ) (D : E4 →L[ℝ] ℂ)
    (hD : HasFDerivWithinAt f D S (nativeLine j y t))
    (hline : ∀ᶠ u in 𝓝 t, nativeLine j y u ∈ S) :
    HasDerivAt (fun u => f (nativeLine j y u)) (D (filledFrame j)) t := by
  simpa [Function.comp_def] using
    (hD.comp_hasFDerivAt t (nativeLine_deriv j y t).hasFDerivAt hline).hasDerivAt

#print axioms nativeLine_deriv
#print axioms nativeLine_coefficient_deriv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
