import P040SigmaLocalCubeClasses
import P040RationalCubeCalibration

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
open DG01 DG01.RationalCap PD04 P040DG05 P040SigmaModel

/-- The unchanged rank-two public support union is the puncture. -/
def modelFullToPuncture4 : modelFullChain ⟶ punctureQ 4 :=
  eqToHom (congrArg (fun A : Set (V 4) => (qSubsetPair A).chainComplex coeff) model_offBlock_union)

theorem modelFullToPuncture4_π :
    modelFullPair.chainComplexπ coeff ≫ modelFullToPuncture4 =
      qSubsetπ ({(0:V 4)}ᶜ : Set (V 4)) := by
  have aux {A B : Set (V 4)} (h : A = B) :
      qSubsetπ A ≫ eqToHom (congrArg (fun U : Set (V 4) => (qSubsetPair U).chainComplex coeff) h) =
        qSubsetπ B := by subst B; simp
  exact aux model_offBlock_union

theorem literalFour_rational_square :
    (HomologicalComplex.homologyMap modelFullToPuncture4 4).hom modelPublicCubeClass4 =
      P040ProductCube.rationalLiteralFourClass := by
  rw [modelPublicCubeClass4_readback]
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  change _ = (integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom literalFourClass
  rw [literalFourClass,P040DG11.integerToRational_cycle_class]
  apply congrArg ((punctureQ 4).homologyπ 4).hom
  apply (punctureQ 4).moduleCat_iCycles_injective 4
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have h := ConcreteCategory.congr_hom (congrArg (fun f => f.f 4) modelFullToPuncture4_π) (cubeQ 4)
  exact h.trans (P040DG11.rationalizedLiteralCycle_chain ({(0:V 4)}ᶜ) 4 literalFourCycle
    (cubeChain 4 fourOriginal) literalFourCycle_chain).symm

theorem rational_four_evaluation_unique (F : (punctureQ 4).homology 4 →ₗ[ℚ] ℚ)
    (positive : F P040ProductCube.rationalLiteralFourClass = 1)
    (w : (punctureQ 4).homology 4) (value : F w = 1) :
    w = P040ProductCube.rationalLiteralFourClass := by
  obtain ⟨E,_,span⟩ := P040ProductCube.rational_literal_four_calibration
  have h : E w = 1 := by
    have hv := congrArg F (span w)
    simpa only [value,map_smul,positive,smul_eq_mul,mul_one] using hv.symm
  rw [span w,h,one_smul]

#print axioms literalFour_rational_square
#print axioms rational_four_evaluation_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
