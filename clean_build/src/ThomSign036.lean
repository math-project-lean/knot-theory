import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import OrdinarySlots
import TwoLinear036
import ModelPairing036
import TwoLinearAction036
import BallAngles036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set CategoryTheory
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace Knot036.Two

open DG01 P040SigmaModel

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem thom_sign {P : TopPair.{0}}
    (c : P.singularCohomology coeff ℚ coeff 2) (j : planeModelPair ⟶ P)
    (h : (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) j 2).hom c =
      planeNormalizedClass)
    (f : C(E2, E2)) (L : E2 ≃L[ℝ] E2) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f L.toContinuousLinearMap 0)
    (hf : MapsTo f ({(0 : E2)}ᶜ) ({(0 : E2)}ᶜ)) :
    (P.singularKronecker (R := coeff) (M := coeff) ℚ 2 c)
      ((TopPair.singularHomologyMap ((TopPair.ofSubsetMap (TopCat.ofHom f) hf) ≫ j) coeff 2).hom
        modelTwoCubeClass) = ULift.up ((SignType.sign L.toLinearMap.det : ℤ) : ℚ) := by
  let F : planeModelPair ⟶ planeModelPair := TopPair.ofSubsetMap (TopCat.ofHom f) hf
  let K := planeModelPair.singularKronecker (R := coeff) (M := coeff) ℚ 2 planeNormalizedClass
  have hLin :
      TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) F 2 =
      TopPair.singularCohomologyMap L.complZeroPairIso.hom 2 :=
    rationalCohomologyMap_eq_derivative f L hf0 hd hf 2
  have hC :
      (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) (F ≫ j) 2).hom c =
      (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
        L.complZeroPairIso.hom 2).hom planeNormalizedClass := by
    rw [TopPair.singularCohomologyMap_comp]
    change (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) F 2).hom
      ((TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) j 2).hom c) = _
    rw [h, hLin]
    rfl
  have hF := ConcreteCategory.congr_hom
    (TopPair.singularKronecker_naturality (R := coeff) (M := coeff) (F ≫ j) ℚ 2 c)
    modelTwoCubeClass
  have hL := ConcreteCategory.congr_hom
    (TopPair.singularKronecker_naturality (R := coeff) (M := coeff)
      L.complZeroPairIso.hom ℚ 2 planeNormalizedClass) modelTwoCubeClass
  have hPair := congrArg
    (fun b : planeModelPair.singularCohomology coeff ℚ coeff 2 =>
      (planeModelPair.singularKronecker (R := coeff) (M := coeff) ℚ 2 b).hom modelTwoCubeClass) hC
  have hEval :
      (P.singularKronecker (R := coeff) (M := coeff) ℚ 2 c).hom
        ((TopPair.singularHomologyMap (F ≫ j) coeff 2).hom modelTwoCubeClass) =
      K.hom ((TopPair.singularHomologyMap L.complZeroPairIso.hom coeff 2).hom modelTwoCubeClass) :=
    hF.symm.trans (hPair.trans hL)
  change (P.singularKronecker (R := coeff) (M := coeff) ℚ 2 c).hom
    ((TopPair.singularHomologyMap (F ≫ j) coeff 2).hom modelTwoCubeClass) = _
  rw [hEval, two_linear_action L, map_zsmul, show K.hom modelTwoCubeClass = ULift.up (1 : ℚ)
    from model_pairing]
  apply ULift.ext
  change (SignType.sign L.toLinearMap.det : ℤ) • (1 : ℚ) = _
  simp [zsmul_eq_mul]

#print axioms thom_sign

end Knot036.Two
