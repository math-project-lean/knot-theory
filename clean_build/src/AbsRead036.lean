import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PositiveChart036
import RationalAbs036
import TwoLog036
import ThomSign036
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open TE03.PureAW TE03.OriginalSurface TE05 TE06 TE08
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P040Sigma P040SigmaCup
open scoped TensorProduct
universe u
attribute [local implicit_reducible] OriginalRationalCocycle SigmaTop SurfaceProduct
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩
local instance (D : SSet.{0}) (r : ℕ) : Zero (SC20Actual.Cochain D r) :=
  ⟨(0 : (D.chainComplex SC20Actual.rationalCoeff).X r ⟶ ModuleCat.of ℚ ℂ)⟩



open PD05 PD06
theorem pair_pull (P : TopPair.{0}) (a : (dualQ P).X 2)
    (ha : ((dualQ P).d 2 3).hom a = 0) {C : ChainComplex (ModuleCat ℚ) ℕ}
    (F : C ⟶ relQ P) (z : C.cycles 2) :
    ((P.singularKronecker (R:=coeff) (M:=coeff) ℚ 2
      (cohomologyClass2 P a ha)).hom
        ((HomologicalComplex.homologyMap F 2).hom ((C.homologyπ 2).hom z))).down =
      (a.hom ((F.f 2).hom ((C.iCycles 2).hom z))).down := by
  have he : (HomologicalComplex.homologyMap F 2).hom ((C.homologyπ 2).hom z) =
      ((relQ P).homologyπ 2).hom ((HomologicalComplex.cyclesMap F 2).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F 2) z
  have hi : ((relQ P).iCycles 2).hom ((HomologicalComplex.cyclesMap F 2).hom z) =
      (F.f 2).hom ((C.iCycles 2).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F 2) z
  rw [he,pair_at_pi,hi]

theorem atTwo_cocycle (X W : TopCat.{0}) (f : C(X,W)) (K : Set W)
    (a : (dualQ (supportPair K)).X 2)
    (ha : ((dualQ (supportPair K)).d 2 3).hom a = 0) (z : (awQChains X).cycles 2) :
    atTwo f K (cohomologyClass2 _ a ha) (((awQChains X).homologyπ 2).hom z) =
      originalRationalPull (TopCat.ofHom f) 2 (rat_abs W K a)
        (((awQChains X).iCycles 2).hom z) := by
  let F : awQChains X ⟶ relQ (supportPair K) := qPush (TopCat.ofHom f) ≫ qSubsetπ Kᶜ
  unfold atTwo
  rw [absoluteRestriction_is_projection W]
  have he : HomologicalComplex.homologyMap F 2 =
      HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) 2 ≫
        HomologicalComplex.homologyMap (qSubsetπ Kᶜ) 2 :=
    HomologicalComplex.homologyMap_comp _ _ _
  have h := pair_pull (supportPair K) a ha F z
  rw [he] at h
  k036_done h
#print axioms pair_pull
#print axioms atTwo_cocycle
end Knot036.Two
end
