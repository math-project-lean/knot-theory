import KnotHolonomy.Dots.Development.SingularAnalysis.NativeSmoothScalarProduct
import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing

/-! Actual ordinary-volume divergence Leibniz identity with the true inverse
metric and density. No end-weight derivative is suppressed or inserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry SU2HilbertTrace

/-- Actual coordinate and raised-coordinate contraction equals genuine native Sharp. -/
theorem nativeRaised_contraction (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ)
    (b : NativeOneForm K p) :
    (∑ i : Fin 3, a (complementCoordinateFrame K z₀ p (Pi.single i 1)) •
      b (nativeConeRaisedCoordinate K nu z₀ p i)) = b (patchedConeSharp K nu z₀ p a) := by
  have ha (j : Fin 3) : a (patchedConeFrame K nu z₀ p j) =
      ∑ i : Fin 3, nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p j) *
        a (complementCoordinateFrame K z₀ p (Pi.single i 1)) := by
    have h := congrArg a (nativeCoordinateFrame_expansion K z₀ p (patchedConeFrame K nu z₀ p j))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h.symm
  rw [nativeOneForm_apply_sharp K hnu]
  simp only [nativeConeRaisedCoordinate_eq_frameSum K hnu,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul,ha j]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Genuine native divergence product rule for the actual cone volume and covariant connection. -/
theorem nativeDivergence_scalar_product (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    coneSmoothCoordinateDivergence K hnu z₀ cov hcov (smoothOneFormMultiply K f hf a) p =
      f p • coneSmoothCoordinateDivergence K hnu z₀ cov hcov a p +
        a p (patchedConeSharp K nu z₀ p (mvfderiv (𝓡 3) f p)) := by
  have hE (i : Fin 3) :
      cov (fun q => nativeConeCoordinateDensity K nu z₀ q •
        smoothOneFormMultiply K f hf a q (nativeConeRaisedCoordinate K nu z₀ q i)) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1)) =
      f p • cov (fun q => nativeConeCoordinateDensity K nu z₀ q •
        a q (nativeConeRaisedCoordinate K nu z₀ q i)) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1)) +
      nativeConeCoordinateDensity K nu z₀ p •
        (mvfderiv (𝓡 3) f p (complementCoordinateFrame K z₀ p (Pi.single i 1)) •
          a p (nativeConeRaisedCoordinate K nu z₀ p i)) := by
    let g := coneSmoothSectionMultiply K (nativeConeCoordinateDensity K nu z₀)
      (nativeConeCoordinateDensity_contMDiff K hnu z₀)
      (coneSmoothOneFormEvaluate K (fun q => nativeConeRaisedCoordinate K nu z₀ q i)
        (nativeConeRaisedCoordinate_contMDiff K hnu z₀ i) a)
    have he : (fun q => nativeConeCoordinateDensity K nu z₀ q •
        smoothOneFormMultiply K f hf a q (nativeConeRaisedCoordinate K nu z₀ q i)) =
        f • (g : Complement K → HilbertSU2) := by
      funext q
      change nativeConeCoordinateDensity K nu z₀ q •
        (f q • a q (nativeConeRaisedCoordinate K nu z₀ q i)) =
        f q • (nativeConeCoordinateDensity K nu z₀ q • a q (nativeConeRaisedCoordinate K nu z₀ q i))
      exact smul_comm _ _ _
    rw [he,cov.isCovariantDerivativeOnUniv.leibniz g.mdifferentiableAt
      ((hf.mdifferentiable (by simp)) p)]
    change f p • cov (g : Complement K → HilbertSU2) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1)) +
      mvfderiv (𝓡 3) f p (complementCoordinateFrame K z₀ p (Pi.single i 1)) •
        (nativeConeCoordinateDensity K nu z₀ p • a p (nativeConeRaisedCoordinate K nu z₀ p i)) = _
    congr 1
    exact smul_comm _ _ _
  rw [coneSmoothCoordinateDivergence_apply,coneSmoothCoordinateDivergence_apply]
  simp_rw [hE]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.smul_sum,smul_add]
  rw [smul_comm (nativeConeCoordinateDensity K nu z₀ p)⁻¹ (f p)]
  simp only [smul_smul]
  rw [inv_mul_cancel₀ (nativeConeCoordinateDensity_pos K hnu z₀ p).ne',one_smul,
    nativeRaised_contraction K hnu]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
