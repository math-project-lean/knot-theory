import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CoordinateLieBracket

/-! Genuine native D1 evaluated on the proved commuting global coordinate frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem nativeSmoothD1_coordinateFrame (K : Representative) (z₀ : Circle)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (α : ConeSmoothOneForm K V) (p : Complement K) (i j : Fin 3) :
    nativeSmoothD1 cov α p
      (complementCoordinateFrame K z₀ p (Pi.single i 1))
      (complementCoordinateFrame K z₀ p (Pi.single j 1)) =
      cov (fun q => α q (complementCoordinateFrame K z₀ q (Pi.single j 1))) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1)) -
      cov (fun q => α q (complementCoordinateFrame K z₀ q (Pi.single i 1))) p
        (complementCoordinateFrame K z₀ p (Pi.single j 1)) := by
  have hv (k : Fin 3) := (complementCoordinateFrame_contMDiff K z₀ (Pi.single k 1)).mdifferentiable (by simp) p
  rw [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply _ _ _ (hv i) (hv j)]
  rw [complementCoordinateFrame_mlieBracket]
  simp only [map_zero, sub_zero]

end KnotHolonomy.Dots.Development.SphereIntegration
