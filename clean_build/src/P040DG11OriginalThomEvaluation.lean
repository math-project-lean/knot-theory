import P040DG11TubeExcision
import P040DG03OriginalThomNormalization

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 Coefficient DG01 DG01.RationalCap DG07 P040DG03 P040DG05 P040DG06
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : T2Space (doubleTop x d n hn) := actualAuxiliaryDouble_hausdorff x d n hn

abbrev originalAmbientDiagonalPair := PD05.supportPair (actualDiagonal (X:=doubleTop x d n hn))

def originalAmbientThomClass :
    (originalAmbientDiagonalPair x d n hn).singularCohomology coeff ℚ coeff 4 :=
  ambientThomClass (doubleTop x d n hn) (originalTube x d n hn raw)
    (originalTube_open x d n hn raw) (originalTube_diagonal x d n hn raw)
    (originalTubeThomClass x d n hn raw)

def originalAmbientThomCochain : (dualQ (originalAmbientDiagonalPair x d n hn)).X 4 :=
  Classical.choose (cocycle4_exists _ (originalAmbientThomClass x d n hn raw))

theorem originalAmbientThomCochain_closed :
    ((dualQ (originalAmbientDiagonalPair x d n hn)).d 4 5).hom
      (originalAmbientThomCochain x d n hn raw) = 0 :=
  Classical.choose (Classical.choose_spec (cocycle4_exists _ (originalAmbientThomClass x d n hn raw)))

theorem originalAmbientThomCochain_class :
    cohomologyClass4 _ (originalAmbientThomCochain x d n hn raw)
      (originalAmbientThomCochain_closed x d n hn raw) = originalAmbientThomClass x d n hn raw :=
  Classical.choose_spec (Classical.choose_spec (cocycle4_exists _ (originalAmbientThomClass x d n hn raw)))

def originalAmbientThomEvaluation :
    supportH coeff 4 (actualDiagonal (X:=doubleTop x d n hn)) →ₗ[ℚ] ℚ :=
  ambientThomEvaluation (doubleTop x d n hn) (originalTube x d n hn raw)
    (originalTube_open x d n hn raw) (originalTube_diagonal x d n hn raw)
    (originalTubeThomCochain x d n hn raw) (originalTubeThomCochain_closed x d n hn raw)

theorem originalAmbientThomEvaluation_kronecker :
    originalAmbientThomEvaluation x d n hn raw =
      rationalPairEvaluation _ (originalAmbientThomCochain x d n hn raw)
        (originalAmbientThomCochain_closed x d n hn raw) := by
  apply ambientThomEvaluation_kronecker
  rw [originalTubeThomCochain_class]
  exact originalAmbientThomCochain_class x d n hn raw

/-- This is the actual positive original normal fibre followed by the
actual tube inclusion. Its source remains the fixed punctured R4 pair. -/
def originalAmbientNormalFiber
    (G : OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw))
    (p : doubleTop x d n hn) :
    PD05.supportPair ({(0:PD04.V 4)} : Set (PD04.V 4)) ⟶ originalAmbientDiagonalPair x d n hn :=
  originalNormalFiberPair x d n hn G p ≫ tubeInclude (doubleTop x d n hn) (originalTube x d n hn raw)

theorem nativePositiveFour_rational :
    rationalizeSupport 4 _ nativePositiveFour =
      (integerToRationalRelativeH ({(0:PD04.V 4)}ᶜ) 4).hom PD04.literalFourClass :=
  congrArg (integerToRationalRelativeH ({(0:PD04.V 4)}ᶜ) 4).hom
    (ConcreteCategory.congr_hom (literalRelativeHIso 4 ({(0:PD04.V 4)}ᶜ)).inv_hom_id _)

/-- The actual fixed tube cocycle evaluates +1 on its actual positive
normal fibre. The value follows from the exact AD08 cube representative. -/
theorem originalTube_normal_value
    (G : OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw))
    (p : doubleTop x d n hn) :
    rationalPairEvaluation (tubeDiagonalPair (originalTube x d n hn raw))
      (originalTubeThomCochain x d n hn raw) (originalTubeThomCochain_closed x d n hn raw)
      ((TopPair.singularHomologyMap (originalNormalFiberPair x d n hn G p) coeff 4).hom
        (rationalizeSupport 4 _ nativePositiveFour)) = 1 := by
  refine (rationalPairEvaluation_natural (originalNormalFiberPair x d n hn G p)
    (originalTubeThomCochain x d n hn raw) (originalTubeThomCochain_closed x d n hn raw)
      (rationalizeSupport 4 _ nativePositiveFour)).trans ?_
  rw [nativePositiveFour_rational,literalFour_rational_model]
  unfold modelFourCubeClass
  rw [rationalPairEvaluation_cycle]
  change ((originalNormalThomPullback x d n hn G (originalTubeThomCochain x d n hn raw) p).hom
    (((qSubsetπ ({(0:PD04.V 4)}ᶜ : Set (PD04.V 4))).f 4).hom (cubeQ 4))).down = 1
  rw [←AD08_original_cube_literal,originalTubeThom_positive_cube]

/-- The ambient relative extension has the same proved +1 normal value.
No local evaluation or count is an input to this original receiving cut. -/
theorem originalAmbient_normal_value
    (G : OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw))
    (p : doubleTop x d n hn) :
    originalAmbientThomEvaluation x d n hn raw
      ((TopPair.singularHomologyMap (originalAmbientNormalFiber x d n hn raw G p) coeff 4).hom
        (rationalizeSupport 4 _ nativePositiveFour)) = 1 := by
  unfold originalAmbientNormalFiber
  rw [TopPair.singularHomologyMap_comp]
  change ambientThomEvaluation _ _ _ _ _ _
    ((TopPair.singularHomologyMap (tubeInclude _ _) coeff 4).hom
      ((TopPair.singularHomologyMap (originalNormalFiberPair x d n hn G p) coeff 4).hom _)) = 1
  rw [ambientThomEvaluation_tube]
  exact originalTube_normal_value x d n hn raw G p

#print axioms originalAmbientThomCochain_class
#print axioms originalAmbientThomEvaluation_kronecker
#print axioms originalAmbient_normal_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
