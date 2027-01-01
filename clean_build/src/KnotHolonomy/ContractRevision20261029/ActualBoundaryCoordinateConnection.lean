import KnotHolonomy.ContractRevision20261029.ActualBoundaryConeMetric
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeKoszul

/-! The original patched-cone LC connection in the SAME original global
complement coordinates. Its symmetry and metric compatibility are derived
from the actual smooth commuting coordinate fields and the actual LC formula.
No coordinate connection or divergence identity is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundaryCoordinateConnection
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualBoundaryConeMetric

variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)

abbrev actualBoundaryCoordinateField (i : Fin 3) (p : Complement K) :=
  complementCoordinateFrame K z₀ p (Pi.single i 1)

/-- The actual coefficient of the original LC derivative, in the actual
coordinate frame. It is not a replacement Christoffel connection. -/
def actualBoundaryCoordinateChristoffel (p : Complement K) (k i j : Fin 3) : ℝ :=
  nativeCoordinateCovector K z₀ p k
    (leviCivitaFormula (actualBoundaryConeMetric K hnu)
      (actualBoundaryCoordinateField K z₀ j) (actualBoundaryCoordinateField K z₀ i) p)

theorem actualBoundaryCoordinate_expansion (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    (∑ k : Fin 3, nativeCoordinateCovector K z₀ p k v •
      actualBoundaryCoordinateField K z₀ k p) = v := by
  let e := complementCoordinateDerivativeEquiv K z₀ p
  have hv : (∑ k : Fin 3, (e v) k • (Pi.single k 1 : R3)) = e v := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin 3)).sum_repr (e v)
  have hh := congrArg e.symm hv
  simp only [map_sum,map_smul,ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh

theorem actualBoundaryCoordinateChristoffel_symmetric (p : Complement K) (k i j : Fin 3) :
    actualBoundaryCoordinateChristoffel K hnu z₀ p k i j =
      actualBoundaryCoordinateChristoffel K hnu z₀ p k j i := by
  have ht := nativeLeviCivita_torsion (actualBoundaryConeMetric K hnu)
    (actualBoundaryCoordinateField K z₀ i) (actualBoundaryCoordinateField K z₀ j) p
  rw [complementCoordinateFrame_mlieBracket] at ht
  have he := sub_eq_zero.mp ht
  exact congrArg (nativeCoordinateCovector K z₀ p k) he

/-- Genuine metric compatibility in the actual original coordinate frame. -/
theorem actualBoundaryCoordinateGram_derivative (p : Complement K) (i r s : Fin 3) :
    mvfderiv (𝓡 3) (fun q => patchedConeCoordinateGram K nu z₀ q r s) p
      (actualBoundaryCoordinateField K z₀ i p) =
      (∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p k i r *
        patchedConeCoordinateGram K nu z₀ p k s) +
      ∑ k : Fin 3, patchedConeCoordinateGram K nu z₀ p r k *
        actualBoundaryCoordinateChristoffel K hnu z₀ p k i s := by
  let E := actualBoundaryCoordinateField K z₀
  let g := actualBoundaryConeMetric K hnu
  have hm := nativeLeviCivita_metricCompatibility g p (E i) (E r) (E s)
    (complementCoordinateFrame_contMDiff K z₀ (Pi.single r 1) p)
    (complementCoordinateFrame_contMDiff K z₀ (Pi.single s 1) p)
  change mvfderiv (𝓡 3) (fun q => patchedConeCoordinateGram K nu z₀ q r s) p (E i p) = _ at hm
  have hleft : g.tensor p (leviCivitaFormula g (E r) (E i) p) (E s p) =
      ∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p k i r *
        patchedConeCoordinateGram K nu z₀ p k s := by
    rw [← actualBoundaryCoordinate_expansion K z₀ p (leviCivitaFormula g (E r) (E i) p)]
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rfl
  have hright : g.tensor p (E r p) (leviCivitaFormula g (E s) (E i) p) =
      ∑ k : Fin 3, patchedConeCoordinateGram K nu z₀ p r k *
        actualBoundaryCoordinateChristoffel K hnu z₀ p k i s := by
    rw [← actualBoundaryCoordinate_expansion K z₀ p (leviCivitaFormula g (E s) (E i) p)]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  exact hm.trans (congrArg₂ (fun a b : ℝ => a+b) hleft hright)

theorem actualBoundaryCoordinateGram_contMDiff (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun p => patchedConeCoordinateGram K nu z₀ p i j) := by
  intro p
  exact actualBoundaryConePair_contMDiffAt K nu
    (actualBoundaryCoordinateField K z₀ i) (actualBoundaryCoordinateField K z₀ j) p
    (complementCoordinateFrame_contMDiff K z₀ (Pi.single i 1) p)
    (complementCoordinateFrame_contMDiff K z₀ (Pi.single j 1) p)

#print axioms actualBoundaryCoordinateChristoffel_symmetric
#print axioms actualBoundaryCoordinateGram_derivative
end KnotHolonomy.ContractRevision20261029.ActualBoundaryCoordinateConnection
end
