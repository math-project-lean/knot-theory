import KnotHolonomy.ContractRevision20261029.ActualBoundaryScalarFlux

/-! The SAME original boundary coordinate divergence equals the covariant
Levi-Civita trace of the SAME smooth one-form. Density, inverse Gram,
connection, and original coordinate directions are retained literally.
All correction cancellation is proved below, not assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundaryScalarTrace
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualBoundaryConeMetric ActualBoundaryCoordinateConnection ActualBoundaryRaisedCoordinates
open ActualBoundaryScalarFlux

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem densityCorrection_cancel
    (H : Matrix (Fin 3) (Fin 3) ℝ) (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hC : ∀ k i j, C k i j = C k j i) (a : Fin 3 → V) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      ((∑ k : Fin 3, C k i k) * H i j -
        (∑ k : Fin 3, C i i k * H k j) -
        ∑ k : Fin 3, H i k * C j i k) • a j) =
      -(∑ i : Fin 3, ∑ j : Fin 3, H i j • ∑ k : Fin 3, C k i j • a k) := by
  have hfirst :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (C k i k * H i j) • a j) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (C i i k * H k j) • a j := by
    calc
      _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, (C k i k * H i j) • a j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, (C i i k * H k j) • a j := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [hC i k i]
      _ = _ := Finset.sum_comm
  have hlast :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (H i k * C j i k) • a j) =
        ∑ i : Fin 3, ∑ j : Fin 3, H i j • ∑ k : Fin 3, C k i j • a k := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum,smul_smul]
  simp only [sub_smul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_smul]
  rw [hfirst,hlast]
  abel

variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)

/-- The original LC term is expanded in the genuine original coordinate
basis, preserving the same one-form rather than introducing another witness. -/
theorem actualBoundaryOneForm_LC_expansion (α : ConeSmoothOneForm K V)
    (p : Complement K) (i j : Fin 3) :
    α p (leviCivitaFormula (actualBoundaryConeMetric K hnu)
      (actualBoundaryCoordinateField K z₀ j) (actualBoundaryCoordinateField K z₀ i) p) =
    ∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p k i j •
      α p (actualBoundaryCoordinateField K z₀ k p) := by
  rw [← actualBoundaryCoordinate_expansion K z₀ p
    (leviCivitaFormula (actualBoundaryConeMetric K hnu)
      (actualBoundaryCoordinateField K z₀ j) (actualBoundaryCoordinateField K z₀ i) p)]
  simp only [map_sum,map_smul]
  rfl

/-- Exact original scalar boundary block, including every original
Levi-Civita correction. This has no divergence, trace, or normal-form premise. -/
theorem actualBoundaryCoordinateDivergence_LCTrace
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) (p : Complement K) :
    coneSmoothCoordinateDivergence K hnu z₀ cov hcov α p =
      ∑ i : Fin 3, ∑ j : Fin 3, actualBoundaryRaisedGram K nu z₀ p i j •
        (cov (fun q => α q (actualBoundaryCoordinateField K z₀ j q)) p
          (actualBoundaryCoordinateField K z₀ i p) -
        α p (leviCivitaFormula (actualBoundaryConeMetric K hnu)
          (actualBoundaryCoordinateField K z₀ j) (actualBoundaryCoordinateField K z₀ i) p)) := by
  let H := actualBoundaryRaisedGram K nu z₀ p
  let C := actualBoundaryCoordinateChristoffel K hnu z₀ p
  let a : Fin 3 → V := fun j => α p (actualBoundaryCoordinateField K z₀ j p)
  let da : Fin 3 → Fin 3 → V := fun i j =>
    cov (fun q => α q (actualBoundaryCoordinateField K z₀ j q)) p
      (actualBoundaryCoordinateField K z₀ i p)
  have hr : nativeConeCoordinateDensity K nu z₀ p ≠ 0 :=
    (nativeConeCoordinateDensity_pos K hnu z₀ p).ne'
  have hcancel := densityCorrection_cancel H C
    (fun k i j => actualBoundaryCoordinateChristoffel_symmetric K hnu z₀ p k i j) a
  have hdiv : coneSmoothCoordinateDivergence K hnu z₀ cov hcov α p =
      (∑ i : Fin 3, ∑ j : Fin 3, H i j • da i j) +
        (∑ i : Fin 3, ∑ j : Fin 3, actualBoundaryDensityCorrection K hnu z₀ p i j • a j) := by
    rw [coneSmoothCoordinateDivergence_apply]
    simp only [actualBoundaryRaisedFlux_covariantDerivative K hnu z₀ cov α p,
      ← Finset.smul_sum,smul_smul,inv_mul_cancel₀ hr,one_smul,Finset.sum_add_distrib]
    rfl
  rw [hdiv]
  change (∑ i : Fin 3, ∑ j : Fin 3, H i j • da i j) +
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((∑ k : Fin 3, C k i k) * H i j -
          (∑ k : Fin 3, C i i k * H k j) - ∑ k : Fin 3, H i k * C j i k) • a j) = _
  rw [hcancel]
  simp only [actualBoundaryOneForm_LC_expansion K hnu z₀ α p,smul_sub,Finset.sum_sub_distrib]
  simp only [sub_eq_add_neg]
  rfl

#print axioms actualBoundaryCoordinateDivergence_LCTrace
end KnotHolonomy.ContractRevision20261029.ActualBoundaryScalarTrace
end
