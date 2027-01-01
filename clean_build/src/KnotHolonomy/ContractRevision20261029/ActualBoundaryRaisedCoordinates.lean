import KnotHolonomy.ContractRevision20261029.ActualBoundaryCoordinateConnection

/-! Genuine raised coordinates for the original patched-cone metric.
The actual original sharp operation supplies the smooth inverse Gram family;
it is identified with the actual matrix inverse, without a new metric premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundaryRaisedCoordinates
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualBoundaryConeMetric ActualBoundaryCoordinateConnection

variable (K : Representative) (nu : ℝ) (z₀ : Circle)

def actualBoundaryRaisedGram (p : Complement K) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => nativeCoordinateCovector K z₀ p i (nativeConeRaisedCoordinate K nu z₀ p j)

theorem actualBoundaryRaisedCoordinate_expansion (p : Complement K) (j : Fin 3) :
    (∑ i : Fin 3, actualBoundaryRaisedGram K nu z₀ p i j •
      actualBoundaryCoordinateField K z₀ i p) = nativeConeRaisedCoordinate K nu z₀ p j :=
  actualBoundaryCoordinate_expansion K z₀ p _

theorem actualBoundaryRaisedGram_contMDiff (hnu : nu ≠ 0) (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun p => actualBoundaryRaisedGram K nu z₀ p i j) := by
  have hf : ContMDiff (𝓡 3).tangent 𝓘(ℝ,ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => nativeCoordinateCovector K z₀ u.proj i u.2) :=
    nativeCoordinateCovector_contMDiff K z₀ i
  have hg : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K => (⟨p,nativeConeRaisedCoordinate K nu z₀ p j⟩ : TangentBundle (𝓡 3) (Complement K))) :=
    nativeConeRaisedCoordinate_contMDiff K hnu z₀ j
  change ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞
    ((fun u : TangentBundle (𝓡 3) (Complement K) => nativeCoordinateCovector K z₀ u.proj i u.2) ∘
      (fun p : Complement K => (⟨p,nativeConeRaisedCoordinate K nu z₀ p j⟩ : TangentBundle (𝓡 3) (Complement K))))
  exact hf.comp hg

/-- The actual original sharp is the right inverse of the actual coordinate
Gram, proved by evaluating the same covector on the same coordinate frame. -/
theorem actualBoundaryRaisedGram_right_inverse (hnu : nu ≠ 0) (p : Complement K) :
    patchedConeCoordinateGram K nu z₀ p * actualBoundaryRaisedGram K nu z₀ p = 1 := by
  ext i j
  change (∑ k : Fin 3, patchedConeCoordinateGram K nu z₀ p i k *
    actualBoundaryRaisedGram K nu z₀ p k j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  calc
    _ = (actualBoundaryConeMetric K hnu).tensor p (actualBoundaryCoordinateField K z₀ i p)
        (∑ k : Fin 3, actualBoundaryRaisedGram K nu z₀ p k j • actualBoundaryCoordinateField K z₀ k p) := by
      simp only [map_sum,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    _ = patchedConeInner K nu p (actualBoundaryCoordinateField K z₀ i p)
        (nativeConeRaisedCoordinate K nu z₀ p j) := by
      rw [actualBoundaryRaisedCoordinate_expansion]
      rfl
    _ = nativeCoordinateCovector K z₀ p j (actualBoundaryCoordinateField K z₀ i p) := by
      rw [patchedConeInner_symmetric]
      exact patchedConeInner_sharp K hnu z₀ p _ _
    _ = _ := by
      change (mvfderiv (𝓡 3) (complementCoordinates K z₀) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1))) j = _
      rw [complementCoordinateFrame_velocity]
      simp only [Pi.single_apply,Matrix.one_apply]
      by_cases h : i = j <;> simp [h,eq_comm]

theorem actualBoundaryRaisedGram_eq_inverse (hnu : nu ≠ 0) (p : Complement K) :
    actualBoundaryRaisedGram K nu z₀ p = (patchedConeCoordinateGram K nu z₀ p)⁻¹ := by
  exact (Matrix.inv_eq_right_inv (actualBoundaryRaisedGram_right_inverse K nu z₀ hnu p)).symm

theorem actualBoundaryRaisedGram_symmetric (hnu : nu ≠ 0) (p : Complement K) (i j : Fin 3) :
    actualBoundaryRaisedGram K nu z₀ p i j = actualBoundaryRaisedGram K nu z₀ p j i := by
  have h1 := patchedConeInner_sharp K hnu z₀ p (nativeCoordinateCovector K z₀ p i)
    (nativeConeRaisedCoordinate K nu z₀ p j)
  have h2 := patchedConeInner_sharp K hnu z₀ p (nativeCoordinateCovector K z₀ p j)
    (nativeConeRaisedCoordinate K nu z₀ p i)
  exact h1.symm.trans ((patchedConeInner_symmetric K nu p _ _).trans h2)

#print axioms actualBoundaryRaisedGram_eq_inverse
#print axioms actualBoundaryRaisedGram_contMDiff
end KnotHolonomy.ContractRevision20261029.ActualBoundaryRaisedCoordinates
end
