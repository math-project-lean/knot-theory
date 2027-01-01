import Registered985BothPositive
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry986

theorem rotation986_det (c:Circle) : (rotation c).toLinearEquiv.toLinearMap.det=1 := by
  have rc : ∀z:ℂ,(rotation c) z=(c:ℂ)*z := fun _=>rfl
  have hn : Complex.normSq (c:ℂ)=1 := by
    rw [Complex.normSq_eq_norm_sq,Circle.norm_coe]
    norm_num
  change (c:ℂ).re * (c:ℂ).re + (c:ℂ).im * (c:ℂ).im = 1 at hn
  rw [←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply]
  simp [rc]
  nlinarith
#print axioms rotation986_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry986
