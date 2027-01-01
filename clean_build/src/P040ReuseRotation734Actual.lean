import P040ReuseSphere731ActualReadback
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSigns
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Rotation734
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczSphereEquator IntegralHurewiczSphereSigns
abbrev E := EuclideanSpace ℝ (Fin 3)
def cyclicLinear : E →ₗ[ℝ] E where
  toFun x := !₂[x 1,x 2,x 0]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl

theorem cyclicLinear_three (x : E) : cyclicLinear (cyclicLinear (cyclicLinear x)) = x := by
  ext i; fin_cases i <;> rfl

def cyclicEquiv : E ≃ₗ[ℝ] E where
  toLinearMap := cyclicLinear
  invFun x := cyclicLinear (cyclicLinear x)
  left_inv := cyclicLinear_three
  right_inv := cyclicLinear_three

theorem cyclicLinear_norm (x : E) : ‖cyclicLinear x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  change ‖x 1‖^2 + ‖x 2‖^2 + ‖x 0‖^2 = ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2
  ring

def cyclicIsometry : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := cyclicEquiv
  norm_map' := cyclicLinear_norm

def cyclicSphere : C(TauCeti.Sphere2,TauCeti.Sphere2) := unitSphereMap cyclicIsometry

theorem cyclicSphere_north : cyclicSphere TauCeti.Sphere2.north = standardNorthPoleZ := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [cyclicSphere, unitSphereMap, cyclicIsometry, cyclicEquiv,
    cyclicLinear,TauCeti.Sphere2.north,standardNorthPoleZ,EuclideanSpace.basisFun_apply]

theorem cyclicSphere_south : cyclicSphere TauCeti.Sphere2.south = -standardNorthPoleZ := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [cyclicSphere, unitSphereMap, cyclicIsometry, cyclicEquiv,
    cyclicLinear,TauCeti.Sphere2.south,standardNorthPoleZ,EuclideanSpace.basisFun_apply]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Rotation734
