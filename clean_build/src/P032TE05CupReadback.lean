import P032TE05OriginalQuotient
import P032TE02CupPairing
import TE06OriginalRawCupGraded

/-! The original PD01 cap-then-evaluate cup and the actual TE06 raw AW cup
are the same cochain. Their normalized versions have the same value on
every actual cycle, including the retained positive surface class. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def originalCochainDown (Y : TopCat.{0}) (q : ℕ)
    (a : (DG01.RationalCap.awQChains Y).X q ⟶ DG01.coeff) :
    TE06.RationalFunctional Y q :=
  originalCoefficientEquiv.toLinearMap.comp a.hom

theorem coefficientEndomorphism_comp_value (f g : DG01.coeff ⟶ DG01.coeff) :
    ((f ≫ g).hom (ULift.up (1 : ℚ))).down =
      (f.hom (ULift.up (1 : ℚ))).down * (g.hom (ULift.up (1 : ℚ))).down := by
  have h (v : DG01.coeff) : v = v.down • (ULift.up (1 : ℚ) : DG01.coeff) := by
    apply ULift.ext
    change v.down = v.down * 1
    rw [mul_one]
  change (g.hom (f.hom (ULift.up (1 : ℚ)))).down = _
  have hh := congrArg (fun v : DG01.coeff => (g.hom v).down)
    (h (f.hom (ULift.up (1 : ℚ))))
  exact hh.trans (by rw [map_smul]; rfl)

/-- Equality on every original singular generator proves equality of the
whole unnormalized degree-two cochain, with the same front/back order. -/
theorem originalDegreeOneCup_rawFunctional (Y : TopCat.{0})
    (a b : (DG01.RationalCap.awQChains Y).X 1 ⟶ DG01.coeff) :
    originalCochainDown Y 2 (TE02.originalDegreeOneCup Y a b) =
      TE06.originalRawCupFunctional Y 1 1 (originalCochainDown Y 1 a)
        (originalCochainDown Y 1 b) := by
  have h : (ModuleCat.ofHom (originalCochainDown Y 2 (TE02.originalDegreeOneCup Y a b)) :
      (chainComplexQ Y).X 2 ⟶ ModuleCat.of ℚ ℚ) =
      ModuleCat.ofHom (TE06.originalRawCupFunctional Y 1 1
        (originalCochainDown Y 1 a) (originalCochainDown Y 1 b)) := by
    apply shuffleOriginalChainHom_ext_units Y 2
    intro s
    change ((TE02.originalDegreeOneCup Y a b).hom (originalUnit Y s)).down =
      TE06.originalRawCupFunctional Y 1 1 (originalCochainDown Y 1 a)
        (originalCochainDown Y 1 b) (originalUnit Y s)
    rw [TE06.originalRawCup_generator]
    have hg := congrArg (fun f : DG01.coeff ⟶ DG01.coeff =>
      (f.hom (ULift.up (1 : ℚ))).down) (TE02.originalDegreeOneCup_generator Y a b s)
    exact hg.trans (coefficientEndomorphism_comp_value
      ((TopCat.toSSet.obj Y).ιChainComplex (DG01.awFaces Y 1 1 s).1 ≫ a)
      ((TopCat.toSSet.obj Y).ιChainComplex (DG01.awFaces Y 1 1 s).2 ≫ b))
  exact congrArg (fun f : (chainComplexQ Y).X 2 ⟶ ModuleCat.of ℚ ℚ => f.hom) h

theorem originalDegreeOneCup_raw_eval (Y : TopCat.{0})
    (a b : (DG01.RationalCap.awQChains Y).X 1 ⟶ DG01.coeff)
    (z : (chainComplexQ Y).X 2) :
    ((TE02.originalDegreeOneCup Y a b).hom z).down =
      TE06.originalRawCupFunctional Y 1 1 (originalCochainDown Y 1 a)
        (originalCochainDown Y 1 b) z :=
  LinearMap.congr_fun (originalDegreeOneCup_rawFunctional Y a b) z

theorem originalCochainDown_cocycle (Y : TopCat.{0}) (q : ℕ)
    (a : (DG01.RationalCap.awQChains Y).X q ⟶ DG01.coeff)
    (ha : (DG01.RationalCap.awQChains Y).d (q+1) q ≫ a = 0) :
    TE06.OriginalRationalCocycle Y q (originalCochainDown Y q a) := by
  intro z
  exact congrArg ULift.down (ConcreteCategory.congr_hom ha z)

theorem normalizedDegreeOneCup_original_eval (Y : TopCat.{0})
    (a b : (DG01.RationalCap.awQChains Y).X 1 ⟶ DG01.coeff)
    (ha : (DG01.RationalCap.awQChains Y).d 2 1 ≫ a = 0)
    (hb : (DG01.RationalCap.awQChains Y).d 2 1 ≫ b = 0)
    (z : (chainComplexQ Y).X 2) (hz : (chainComplexQ Y).d 2 1 z = 0) :
    TE06.originalCupAt Y 2 ⟨(1,1),rfl⟩
      (originalCochainDown Y 1 a) (originalCochainDown Y 1 b) z =
      ((TE02.originalDegreeOneCup Y a b).hom z).down := by
  obtain ⟨c,hc⟩ := TE06.originalCupAt_cohomologous_raw Y 2 ⟨(1,1),rfl⟩
    (originalCochainDown Y 1 a) (originalCochainDown Y 1 b)
    (originalCochainDown_cocycle Y 1 a ha) (originalCochainDown_cocycle Y 1 b hb)
  have h := LinearMap.congr_fun hc z
  change TE06.originalCupAt Y 2 ⟨(1,1),rfl⟩
      (originalCochainDown Y 1 a) (originalCochainDown Y 1 b) z -
    TE06.originalRawCupFunctional Y 1 1 (originalCochainDown Y 1 a)
      (originalCochainDown Y 1 b) z = c ((chainComplexQ Y).d 2 1 z) at h
  rw [hz,map_zero] at h
  exact (sub_eq_zero.mp h).trans (originalDegreeOneCup_raw_eval Y a b z).symm

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 PD06 TE01
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Y" => TopCat.of (OriginalSigma x d S.completion)
local notation "C" => DG01.RationalCap.awQChains Y

theorem actualSurfaceCupPairing_rawCup_on_representatives
    (a b : ((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).cycles 1) (z : (C).cycles 2)
    (hz : ((C).homologyπ 2).hom z = surfaceFundamentalClass x d n S) :
    TE02.actualSurfaceCupPairing x d n S
      ((((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).homologyπ 1).hom a) ((((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).homologyπ 1).hom b) =
    TE06.originalRawCupFunctional Y 1 1
      (originalCochainDown Y 1 ((((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).iCycles 1).hom a))
      (originalCochainDown Y 1 ((((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).iCycles 1).hom b)) (((C).iCycles 2).hom z) := by
  rw [TE02.actualSurfaceCupPairing_on_representatives x d n S a b z hz]
  exact originalDegreeOneCup_raw_eval Y _ _ _

theorem actualSurfaceCupPairing_normalizedCup_on_representatives
    (a b : ((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).cycles 1) (z : (C).cycles 2)
    (hz : ((C).homologyπ 2).hom z = surfaceFundamentalClass x d n S) :
    TE02.actualSurfaceCupPairing x d n S
      ((((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).homologyπ 1).hom a) ((((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).homologyπ 1).hom b) =
    TE06.originalCupAt Y 2 ⟨(1,1),rfl⟩
      (originalCochainDown Y 1 ((((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).iCycles 1).hom a))
      (originalCochainDown Y 1 ((((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).iCycles 1).hom b)) (((C).iCycles 2).hom z) := by
  rw [TE02.actualSurfaceCupPairing_on_representatives x d n S a b z hz]
  exact (normalizedDegreeOneCup_original_eval Y _ _
    (ConcreteCategory.congr_hom (((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).iCycles_d 1 2) a)
    (ConcreteCategory.congr_hom (((DG01.RationalCap.awQChains Y).linearYonedaObj ℚ DG01.coeff).iCycles_d 1 2) b)
    (((C).iCycles 2).hom z) (ConcreteCategory.congr_hom ((C).iCycles_d 2 1) z)).symm

#print axioms originalDegreeOneCup_rawFunctional
#print axioms normalizedDegreeOneCup_original_eval
#print axioms actualSurfaceCupPairing_normalizedCup_on_representatives

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
