import AxisRotation036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open KnotHolonomy.ContractRevision20261109
open SourceNormalDeckAlgebra
open KnotHolonomy.FullContracts20261013
open ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02

namespace Knot036.Chart

open Gaussian

private theorem single_inner_read {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) v = v i := by
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]

private theorem normal_rotation_read (c : Circle) (w : EuclideanSpace ℝ (Fin 2)) :
    KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation c w 0 =
        (c : ℂ).re * w 0 - (c : ℂ).im * w 1 ∧
      KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation c w 1 =
        (c : ℂ).im * w 0 + (c : ℂ).re * w 1 := by
  let z : ℂ := Complex.orthonormalBasisOneI.repr.symm w
  have hRe : z.re = w 0 := by simp [z]
  have hIm : z.im = w 1 := by simp [z]
  change ((c : ℂ) * z).re = (c : ℂ).re * w 0 - (c : ℂ).im * w 1 ∧
    ((c : ℂ) * z).im = (c : ℂ).im * w 0 + (c : ℂ).re * w 1
  constructor <;> simp only [Complex.mul_re, Complex.mul_im, hRe, hIm] <;> ring

theorem retained_rotation (n : ℕ) (k : ℤ) :
    planeMatrix (actualDeckIsometry n k).toLinearIsometry.toContinuousLinearMap =
      rot (deckCircle n k : ℂ).re (deckCircle n k : ℂ).im := by
  apply rot_of_action (actualDeckIsometry n k).toLinearIsometry.toContinuousLinearMap
    (deckCircle n k : ℂ).re (deckCircle n k : ℂ).im
  intro v
  have h0 : ASDGeometry.normalProjection v 0 = v 2 := by
    norm_num [ASDGeometry.normalProjection, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.basisFun_apply, single_inner_read,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
  have h1 : ASDGeometry.normalProjection v 1 = v 3 := by
    norm_num [ASDGeometry.normalProjection, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.basisFun_apply, single_inner_read,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
  obtain ⟨hRe, hIm⟩ := normal_rotation_read (deckCircle n k) (ASDGeometry.normalProjection v)
  rw [h0, h1] at hRe hIm
  change deckCoordinates n k v 0 = v 0 ∧ deckCoordinates n k v 1 = v 1 ∧
    deckCoordinates n k v 2 = (deckCircle n k : ℂ).re * v 2 - (deckCircle n k : ℂ).im * v 3 ∧
    deckCoordinates n k v 3 = (deckCircle n k : ℂ).im * v 2 + (deckCircle n k : ℂ).re * v 3
  norm_num [deckCoordinates, ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.basisFun_apply, single_inner_read, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul, hRe, hIm]

theorem reframe_rotation (δ : TangentMat) (c s : ℝ) (h : planeMatrix δ = rot c s)
    (a : ℝ) (v : Plane) :
    (Reentry983.retained950NativeGauge a) (δ ((Reentry983.retained950NativeGauge a).symm v)) =
      δ v := by
  let G := Reentry983.retained950NativeGauge a
  have hGauge (w : Plane) (i : Fin 4) :
      G w i = if a < 0 ∧ i = 0 then -w i else w i := by
    by_cases ha : a < 0
    · simp only [G, Reentry983.retained950NativeGauge, ContinuousLinearEquiv.trans_apply,
        Reentry983.axis953Frame, ha, if_true, true_and] <;> rfl
    · simp only [G, Reentry983.retained950NativeGauge, ContinuousLinearEquiv.trans_apply,
        Reentry983.axis953Frame, ha, if_false, false_and, ContinuousLinearEquiv.refl_apply] <;> rfl
  have hCoords (w : Plane) :
      G w 0 = (if a < 0 then -w 0 else w 0) ∧ G w 1 = w 1 ∧ G w 2 = w 2 ∧ G w 3 = w 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hGauge w 0
    · simpa using hGauge w 1
    · simpa using hGauge w 2
    · simpa using hGauge w 3
  have hComm (w : Plane) : G (δ w) = δ (G w) := by
    obtain ⟨g0, g1, g2, g3⟩ := hCoords w
    obtain ⟨gd0, gd1, gd2, gd3⟩ := hCoords (δ w)
    obtain ⟨d0, d1, d2, d3⟩ := rot_action δ c s h w
    obtain ⟨dg0, dg1, dg2, dg3⟩ := rot_action δ c s h (G w)
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i
    · exact gd0.trans ((congrArg (fun t : ℝ => if a < 0 then -t else t) d0).trans
        (dg0.trans g0).symm)
    · exact gd1.trans (d1.trans (dg1.trans g1).symm)
    · change G (δ w) 2 = δ (G w) 2
      exact gd2.trans (d2.trans (by rw [dg2, g2, g3]))
    · change G (δ w) 3 = δ (G w) 3
      exact gd3.trans (d3.trans (by rw [dg3, g2, g3]))
  change G (δ (G.symm v)) = δ v
  rw [hComm, G.apply_symm_apply]

#print axioms retained_rotation
#print axioms reframe_rotation

end Knot036.Chart
