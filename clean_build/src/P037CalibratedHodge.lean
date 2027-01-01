import P026HodgeTensorPort
import KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel

/-! The genuine inverse-Gram Hodge on calibrated native charts.  Negative raw
chart determinants are accounted for by the actual orientation signs. The
Hodge intertwining theorem is derived from the metric and calibrated Jacobian. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Set Function
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Hodge
open P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.FullContracts20261013.ASDGeometry
universe u v w
variable {X : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem calibrated_abs (si sj r : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hp : 0 < sj*r*si) : si*|r|=sj*r := by
  rcases sq_eq_one_iff.mp hi with rfl | rfl <;> rcases sq_eq_one_iff.mp hj with rfl | rfl
  · simpa only [one_mul,mul_one] using abs_of_pos (by simpa using hp)
  · simpa only [one_mul,neg_one_mul] using abs_of_neg (by linarith)
  · rw [neg_one_mul,one_mul,abs_of_neg (by linarith)]
    ring
  · rw [neg_one_mul,neg_one_mul,abs_of_pos (by nlinarith)]

def calibratedCoefficients (G : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) (c : Fin 6 → V) : Fin 6 → V :=
  fun k => (s * Real.sqrt G.det) • actualTwoFormCoefficientHodge
    (actualTwoFormCoefficientPullback G⁻¹ c) k

theorem calibratedCoefficients_pullback (R G H : Matrix (Fin 4) (Fin 4) ℝ)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hcal : 0 < sj * R.det * si) (hG : R.transpose * H * R = G) (c : Fin 6 → V) :
    actualTwoFormCoefficientPullback R (calibratedCoefficients H sj c) =
      calibratedCoefficients G si (actualTwoFormCoefficientPullback R c) := by
  have hdne : R.det ≠ 0 := by intro h;rw [h,mul_zero,zero_mul] at hcal;exact lt_irrefl _ hcal
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hdne
  have htunit : IsUnit R.transpose.det := by simpa only [Matrix.det_transpose] using hunit
  have hgi : R * G⁻¹ * R.transpose = H⁻¹ := by
    rw [←hG,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
    calc
      R * (R⁻¹ * (H⁻¹ * R.transpose⁻¹)) * R.transpose =
          (R * R⁻¹) * H⁻¹ * (R.transpose⁻¹ * R.transpose) := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ := by rw [R.mul_nonsing_inv hunit,R.transpose.nonsing_inv_mul htunit,Matrix.one_mul,Matrix.mul_one]
  have hvol : si*Real.sqrt G.det = sj*R.det*Real.sqrt H.det := by
    have hd : G.det = R.det^2 * H.det := by
      rw [←hG,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose];ring
    rw [hd,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,←mul_assoc,calibrated_abs si sj R.det hi hj hcal]
  have ht := actualTwoFormCoefficientPullback_hodge_transpose R
    (actualTwoFormCoefficientPullback (R * G⁻¹) c)
  rw [actualTwoFormCoefficientPullback_comp,hgi] at ht
  unfold calibratedCoefficients
  rw [actualTwoFormCoefficientPullback_smul,ht,actualTwoFormCoefficientPullback_comp]
  funext k
  rw [smul_smul,hvol]
  congr 1
  ring

theorem calibratedCoefficients_map (G : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ)
    (c : Fin 6 → V) (e : V →L[ℝ] W) :
    calibratedCoefficients G s (fun k => e (c k)) = fun k => e (calibratedCoefficients G s c k) := by
  unfold calibratedCoefficients
  rw [coefficientPullback_map]
  funext k
  simp only [actualTwoFormCoefficientHodge,map_smul]

/-- Actual alternating two-form, reconstructed with all tangent slots. -/
def calibratedHodge (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ) (s : ℝ) (A : X [⋀^Fin 2]→L[ℝ] V) : X [⋀^Fin 2]→L[ℝ] V :=
  formOfCoefficients b (calibratedCoefficients (metricGram b g) s (actualTwoFormFrameCoefficient A b))

theorem calibratedHodge_coefficients (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ) (s : ℝ) (A : X [⋀^Fin 2]→L[ℝ] V) :
    actualTwoFormFrameCoefficient (calibratedHodge b g s A) b =
      calibratedCoefficients (metricGram b g) s (actualTwoFormFrameCoefficient A b) :=
  formOfCoefficients_readback b _

theorem calibratedHodge_is_orientedHodge (b : Module.Basis (Fin 4) ℝ X)
    (g : X →L[ℝ] X →L[ℝ] ℝ) (o : X [⋀^Fin 4]→L[ℝ] ℝ)
    (s : ℝ) (hs : s = nativeScalarOrientationSign (o b)) (A : X [⋀^Fin 2]→L[ℝ] V) :
    calibratedHodge b g s A = orientedHodge b g.toBilinForm o A := by
  subst s
  rfl

theorem calibratedHodge_covariant_coefficients (b : Module.Basis (Fin 4) ℝ X)
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hcal : 0 < sj*f.toLinearMap.det*si)
    (hmetric : ∀ v w, h (f v) (f w)=g v w)
    (A : X [⋀^Fin 2]→L[ℝ] V) (A' : X [⋀^Fin 2]→L[ℝ] W)
    (hA : ∀ v w, A' ![f v,f w]=e (A ![v,w])) :
    actualTwoFormCoefficientPullback (baseMatrix b f)
      (actualTwoFormFrameCoefficient (calibratedHodge b h sj A') b) =
      fun k => e (actualTwoFormFrameCoefficient (calibratedHodge b g si A) b k) := by
  have hc : 0 < sj*(baseMatrix b f).det*si := by
    simpa only [baseMatrix,LinearMap.det_toMatrix] using hcal
  rw [calibratedHodge_coefficients,calibratedCoefficients_pullback _ _ _ si sj hi hj hc
    (metricGram_covariant b g h f hmetric),actualCoefficients_covariant b f e A A' hA,
    calibratedCoefficients_map,calibratedHodge_coefficients]

/-- Complete tensor covariance, not merely a coordinate coefficient assertion. -/
theorem calibratedHodge_covariant (b : Module.Basis (Fin 4) ℝ X)
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (si sj : ℝ) (hi : si^2=1) (hj : sj^2=1)
    (hcal : 0 < sj*f.toLinearMap.det*si)
    (hmetric : ∀ v w, h (f v) (f w)=g v w)
    (A : X [⋀^Fin 2]→L[ℝ] V) (A' : X [⋀^Fin 2]→L[ℝ] W)
    (hA : ∀ v w, A' ![f v,f w]=e (A ![v,w])) :
    (calibratedHodge b h sj A').compContinuousLinearMap f.toContinuousLinearMap =
      e.compContinuousAlternatingMap (calibratedHodge b g si A) := by
  have hc := calibratedHodge_covariant_coefficients b g h f e si sj hi hj hcal hmetric A A' hA
  apply actualTwoFormFrameCoefficient_injective b
  funext k
  have h := congrFun hc k
  rw [←actualTwoForm_matrix_frame_apply,baseMatrix_sum,baseMatrix_sum] at h
  exact h

#print axioms calibratedCoefficients_pullback
#print axioms calibratedHodge_is_orientedHodge
#print axioms calibratedHodge_covariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Hodge
