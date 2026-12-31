import KnotHolonomy.Dots.Development.SphereIntegration.ConeGaugeGreenIdentity
import KnotHolonomy.Dots.Development.SphereIntegration.NativeD1CoordinateFrame

/-! Genuine native two-form current for the ordinary curl Green identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

def coneCurlFlux (K : Representative) (z₀ : Circle)
    (α β : ConeSmoothOneForm K HilbertSU2) (j k : Fin 3) (p : Complement K) : ℝ :=
  ⟪α p (complementCoordinateFrame K z₀ p (Pi.single j 1)),
    β p (complementCoordinateFrame K z₀ p (Pi.single k 1))⟫_ℝ -
  ⟪α p (complementCoordinateFrame K z₀ p (Pi.single k 1)),
    β p (complementCoordinateFrame K z₀ p (Pi.single j 1))⟫_ℝ

theorem coneCurlFlux_contMDiff (K : Representative) (z₀ : Circle)
    (α β : ConeSmoothOneForm K HilbertSU2) (j k : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (coneCurlFlux K z₀ α β j k) := by
  let αj := coneSmoothOneFormEvaluate K _ (complementCoordinateFrame_contMDiff K z₀ (Pi.single j 1)) α
  let αk := coneSmoothOneFormEvaluate K _ (complementCoordinateFrame_contMDiff K z₀ (Pi.single k 1)) α
  let βj := coneSmoothOneFormEvaluate K _ (complementCoordinateFrame_contMDiff K z₀ (Pi.single j 1)) β
  let βk := coneSmoothOneFormEvaluate K _ (complementCoordinateFrame_contMDiff K z₀ (Pi.single k 1)) β
  exact (αj.contMDiff.inner_bundle βk.contMDiff).sub (αk.contMDiff.inner_bundle βj.contMDiff)

/-- Actual pointwise metric compatibility removes the connection from the scalar current derivative. -/
theorem coneCurlFlux_derivative (K : Representative) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α β : ConeSmoothOneForm K HilbertSU2) (i j k : Fin 3) (p : Complement K) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let e := fun q l => complementCoordinateFrame K z₀ q (Pi.single l 1)
    complementDirectionalDerivative z₀ (coneCurlFlux K z₀ α β j k) (Pi.single i 1) p =
      ⟪cov (fun q => α q (e q j)) p (e p i), β p (e p k)⟫_ℝ +
      ⟪α p (e p j), cov (fun q => β q (e q k)) p (e p i)⟫_ℝ -
      (⟪cov (fun q => α q (e q k)) p (e p i), β p (e p j)⟫_ℝ +
      ⟪α p (e p k), cov (fun q => β q (e q j)) p (e p i)⟫_ℝ) := by
  dsimp only
  have hα (l : Fin 3) := coneSmoothOneFormEvaluate_contMDiff K α _
    (complementCoordinateFrame_contMDiff K z₀ (Pi.single l 1))
  have hβ (l : Fin 3) := coneSmoothOneFormEvaluate_contMDiff K β _
    (complementCoordinateFrame_contMDiff K z₀ (Pi.single l 1))
  have hab (a b : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun q => ⟪α q (complementCoordinateFrame K z₀ q (Pi.single a 1)),
        β q (complementCoordinateFrame K z₀ q (Pi.single b 1))⟫_ℝ) p := by
    exact ((coneSmoothOneFormEvaluate K _ (complementCoordinateFrame_contMDiff K z₀ (Pi.single a 1)) α).contMDiff.inner_bundle
      (coneSmoothOneFormEvaluate K _ (complementCoordinateFrame_contMDiff K z₀ (Pi.single b 1)) β).contMDiff).mdifferentiable (by simp) p
  change mvfderiv (𝓡 3) (fun q => _ - _) p _ = _
  rw [mvfderiv_fun_sub (hab j k) (hab k j), sub_apply]
  rw [hilbertNativeAdjointConnection_inner_derivative (𝓡 3) A hA _ _ p _
    ((hα j).mdifferentiable (by simp) p) ((hβ k).mdifferentiable (by simp) p),
    hilbertNativeAdjointConnection_inner_derivative (𝓡 3) A hA _ _ p _
    ((hα k).mdifferentiable (by simp) p) ((hβ j).mdifferentiable (by simp) p)]

end KnotHolonomy.Dots.Development.SphereIntegration
