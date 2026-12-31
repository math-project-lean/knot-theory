import KnotHolonomy.Dots.Development.SphereIntegration.ConeInnerWedge
import KnotHolonomy.Dots.Development.SphereIntegration.ConeCurlFlux

/-! Genuine signed curl Green identity in the actual coordinate density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

/-- Finite cyclic metric algebra, applied below to actual native derivatives. -/
theorem coneCurlGreen_algebra (a b : Fin 3 → HilbertSU2)
    (da db : Fin 3 → Fin 3 → HilbertSU2) :
    (⟪a 0, db 1 2 - db 2 1⟫_ℝ + ⟪a 1, db 2 0 - db 0 2⟫_ℝ + ⟪a 2, db 0 1 - db 1 0⟫_ℝ) -
      (⟪b 0, da 1 2 - da 2 1⟫_ℝ + ⟪b 1, da 2 0 - da 0 2⟫_ℝ + ⟪b 2, da 0 1 - da 1 0⟫_ℝ) =
    -((⟪da 0 1, b 2⟫_ℝ + ⟪a 1, db 0 2⟫_ℝ - (⟪da 0 2, b 1⟫_ℝ + ⟪a 2, db 0 1⟫_ℝ)) +
      (⟪da 1 2, b 0⟫_ℝ + ⟪a 2, db 1 0⟫_ℝ - (⟪da 1 0, b 2⟫_ℝ + ⟪a 0, db 1 2⟫_ℝ)) +
      (⟪da 2 0, b 1⟫_ℝ + ⟪a 0, db 2 1⟫_ℝ - (⟪da 2 1, b 0⟫_ℝ + ⟪a 1, db 2 0⟫_ℝ))) := by
  simp only [inner_sub_right]
  rw [real_inner_comm (da 0 1) (b 2), real_inner_comm (da 0 2) (b 1),
    real_inner_comm (da 1 2) (b 0), real_inner_comm (da 1 0) (b 2),
    real_inner_comm (da 2 0) (b 1), real_inner_comm (da 2 1) (b 0)]
  ring

/-- The actual cyclic current has the exterior-derivative sign fixed by positive spatial orientation. -/
theorem nativeConeCurlGreen_pointwise (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α β : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    (nativeConeOneFormInner K nu z₀ p (α p) (nativeSmoothHodgeD1 K hnu z₀ cov hcov β p) -
      nativeConeOneFormInner K nu z₀ p (β p) (nativeSmoothHodgeD1 K hnu z₀ cov hcov α p)) *
      nativeConeCoordinateDensity K nu z₀ p =
      -(∑ i : Fin 3, complementDirectionalDerivative z₀
        (coneCurlFlux K z₀ α β (coneHodgeFirst i) (coneHodgeSecond i)) (Pi.single i 1) p) := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  have ha := nativeInnerWedge_coordinates K hnu z₀ p (α p) (nativeSmoothD1 cov β p)
    (nativeSmoothD1_self cov β p)
  have hb := nativeInnerWedge_coordinates K hnu z₀ p (β p) (nativeSmoothD1 cov α p)
    (nativeSmoothD1_self cov α p)
  simp only [nativeSmoothHodgeD1_apply, sub_mul]
  rw [← ha, ← hb]
  simp only [nativeInnerWedge_apply, nativeSmoothD1_coordinateFrame,
    Fin.sum_univ_three]
  simp only [coneHodgeFirst, coneHodgeSecond, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  simp_rw [coneCurlFlux_derivative K z₀ A hA]
  exact coneCurlGreen_algebra
    (fun i => α p (complementCoordinateFrame K z₀ p (Pi.single i 1)))
    (fun i => β p (complementCoordinateFrame K z₀ p (Pi.single i 1)))
    (fun i j => cov (fun q => α q (complementCoordinateFrame K z₀ q (Pi.single j 1))) p
      (complementCoordinateFrame K z₀ p (Pi.single i 1)))
    (fun i j => cov (fun q => β q (complementCoordinateFrame K z₀ q (Pi.single j 1))) p
      (complementCoordinateFrame K z₀ p (Pi.single i 1)))

end KnotHolonomy.Dots.Development.SphereIntegration
