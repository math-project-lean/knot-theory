import KnotHolonomy.ContractRevision20261029.ActualBoundaryInverseDerivative

/-! Exact derivatives of the original boundary density-weighted raised flux.
Every term uses the same original density, sharp, coordinate frame, and
covariant derivative. The LC correction is a proved derivative term. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundaryScalarFlux
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualBoundaryCoordinateConnection ActualBoundaryRaisedCoordinates
open ActualBoundaryCoordinateDensity ActualBoundaryInverseDerivative

variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)

def actualBoundaryDensityCorrection (p : Complement K) (i j : Fin 3) : ℝ :=
  (∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p k i k) *
      actualBoundaryRaisedGram K nu z₀ p i j -
    (∑ k : Fin 3, actualBoundaryCoordinateChristoffel K hnu z₀ p i i k *
      actualBoundaryRaisedGram K nu z₀ p k j) -
    ∑ k : Fin 3, actualBoundaryRaisedGram K nu z₀ p i k *
      actualBoundaryCoordinateChristoffel K hnu z₀ p j i k

theorem actualBoundaryRaisedFlux_derivative (p : Complement K) (i j : Fin 3) :
    mvfderiv (𝓡 3) (fun q => nativeConeCoordinateDensity K nu z₀ q *
      actualBoundaryRaisedGram K nu z₀ q i j) p (actualBoundaryCoordinateField K z₀ i p) =
    nativeConeCoordinateDensity K nu z₀ p * actualBoundaryDensityCorrection K hnu z₀ p i j := by
  have hr := (nativeConeCoordinateDensity_contMDiff K hnu z₀ p).mdifferentiableAt (by simp)
  have hh := (actualBoundaryRaisedGram_contMDiff K nu z₀ hnu i j p).mdifferentiableAt (by simp)
  have hd := congrArg (fun A : TangentSpace (𝓡 3) p →L[ℝ] ℝ =>
    A (actualBoundaryCoordinateField K z₀ i p)) (mvfderiv_mul hr hh)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at hd
  rw [actualBoundaryCoordinateDensity_derivative K hnu z₀ p i,
    actualBoundaryInverse_derivative K hnu z₀ p i i j] at hd
  exact hd.trans (by unfold actualBoundaryDensityCorrection; ring)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

include hnu in
theorem actualBoundaryRaisedFlux_expansion (α : ConeSmoothOneForm K V)
    (p : Complement K) (i : Fin 3) :
    nativeConeCoordinateDensity K nu z₀ p • α p (nativeConeRaisedCoordinate K nu z₀ p i) =
    ∑ j : Fin 3, (nativeConeCoordinateDensity K nu z₀ p * actualBoundaryRaisedGram K nu z₀ p i j) •
      α p (actualBoundaryCoordinateField K z₀ j p) := by
  rw [← actualBoundaryRaisedCoordinate_expansion K nu z₀ p i]
  simp only [map_sum,map_smul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [actualBoundaryRaisedGram_symmetric K nu z₀ hnu p j i]

/-- Actual smooth native section calculus expands the SAME density flux,
including all actual density and inverse-metric correction terms. -/
theorem actualBoundaryRaisedFlux_covariantDerivative
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (α : ConeSmoothOneForm K V) (p : Complement K) (i : Fin 3) :
    cov (fun q => nativeConeCoordinateDensity K nu z₀ q •
      α q (nativeConeRaisedCoordinate K nu z₀ q i)) p (actualBoundaryCoordinateField K z₀ i p) =
    nativeConeCoordinateDensity K nu z₀ p • ∑ j : Fin 3,
      (actualBoundaryRaisedGram K nu z₀ p i j •
        cov (fun q => α q (actualBoundaryCoordinateField K z₀ j q)) p
          (actualBoundaryCoordinateField K z₀ i p) +
      actualBoundaryDensityCorrection K hnu z₀ p i j •
        α p (actualBoundaryCoordinateField K z₀ j p)) := by
  let phi : Fin 3 → Complement K → ℝ :=
    fun j q => nativeConeCoordinateDensity K nu z₀ q * actualBoundaryRaisedGram K nu z₀ q i j
  let a : Fin 3 → Complement K → V :=
    fun j q => α q (actualBoundaryCoordinateField K z₀ j q)
  have hphi (j : Fin 3) : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (phi j) p :=
    (nativeConeCoordinateDensity_contMDiff K hnu z₀ p).mul
      (actualBoundaryRaisedGram_contMDiff K nu z₀ hnu i j p)
  have ha (j : Fin 3) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,V)) ∞
      (fun q => (⟨q,a j q⟩ : TotalSpace V (Bundle.Trivial (Complement K) V))) p :=
    coneOneFormApplied_contMDiffAt K α (actualBoundaryCoordinateField K z₀ j) p
      (complementCoordinateFrame_contMDiff K z₀ (Pi.single j 1) p)
  have he : (fun q => nativeConeCoordinateDensity K nu z₀ q •
      α q (nativeConeRaisedCoordinate K nu z₀ q i)) =
      (fun q => ∑ j : Fin 3, phi j q • a j q) :=
    funext (fun q => actualBoundaryRaisedFlux_expansion K hnu z₀ α q i)
  rw [he,coneCovariant_sum_three K cov (fun j q => phi j q • a j q) p
    (fun j => (hphi j).smul_section (ha j)) (actualBoundaryCoordinateField K z₀ i p)]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coneCovariant_smul_apply K cov (phi j) (a j) p
    ((hphi j).mdifferentiableAt (by simp)) ((ha j).mdifferentiableAt (by simp))
    (actualBoundaryCoordinateField K z₀ i p),actualBoundaryRaisedFlux_derivative K hnu z₀ p i j]
  simp only [smul_add,smul_smul]
  rfl

#print axioms actualBoundaryRaisedFlux_derivative
#print axioms actualBoundaryRaisedFlux_covariantDerivative
end KnotHolonomy.ContractRevision20261029.ActualBoundaryScalarFlux
end
