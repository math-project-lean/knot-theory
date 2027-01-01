import RelativePeriod036
import TargetDeckObservation
import OrdinarySymbol
import NumberedPole036
import PulledOperator036
import TangentRead036
import AngularPairing036
/-! Original slit–curtain vanishing, recovered from the four indicated P028 sources. -/

/- ER02P028H0Joined.lean · a9e526a058417da7b9f16a261690f24386973354ddd2a22bc4f5d8f769c42c93.lean -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
open DG01 DG01.RationalCap PD03Reentry1024 PD08Reentry1057

/-- Pointwise joined maps give the same actual rational relative H0 map.
The proof transports the original integer path-boundary identity and
clears denominators using the retained PD04 localization theorem. -/
theorem rational_relative_H0_eq_of_joined {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f g : C(X,Y)) (A : Set X) (B : Set Y)
    (hf : MapsTo f A B) (hg : MapsTo g A B)
    (joined : ∀ x, Joined (f x) (g x)) :
    HomologicalComplex.homologyMap (qSubsetMap f hf) 0 =
      HomologicalComplex.homologyMap (qSubsetMap g hg) 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨m,hm,b,hb⟩ := (PD04.actual_relative_integer_to_rational A 0).1 y
  have hi := integralRelativeHomologyMap_zero_eq_of_joined f g A B hf hg joined
  have nf := ConcreteCategory.congr_hom (integerToRationalRelativeH_natural f hf 0) b
  have ng := ConcreteCategory.congr_hom (integerToRationalRelativeH_natural g hg 0) b
  change (integerToRationalRelativeH B 0).hom (integralRelativeHomologyMap 0 f hf b) =
    (HomologicalComplex.homologyMap (qSubsetMap f hf) 0).hom
      ((integerToRationalRelativeH A 0).hom b) at nf
  change (integerToRationalRelativeH B 0).hom (integralRelativeHomologyMap 0 g hg b) =
    (HomologicalComplex.homologyMap (qSubsetMap g hg) 0).hom
      ((integerToRationalRelativeH A 0).hom b) at ng
  have he := nf.symm.trans ((congrArg (integerToRationalRelativeH B 0).hom
    (LinearMap.congr_fun hi b)).trans ng)
  rw [←hb,map_nsmul,map_nsmul] at he
  have hm0 : (m:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hs := congrArg (fun z : ((qSubsetPair B).chainComplex coeff).homology 0 =>
    (m:ℚ)⁻¹ • z) he
  simpa only [← Nat.cast_smul_eq_nsmul ℚ m,smul_smul,inv_mul_cancel₀ hm0,one_smul] using hs

/-- The same joined-map identity on the unchanged ordinary rational
singular chains, transported through the original empty-pair quotient. -/
theorem rational_H0_eq_of_joined {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f g : C(X,Y)) (joined : ∀ x, Joined (f x) (g x)) :
    HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) 0 =
      HomologicalComplex.homologyMap (qPush (TopCat.ofHom g)) 0 := by
  have hf : MapsTo f (∅ : Set X) (∅ : Set Y) := mapsTo_empty f _
  have hg : MapsTo g (∅ : Set X) (∅ : Set Y) := mapsTo_empty g _
  let eX := originalEmptyChainIso (TopCat.of X)
  let eY := originalEmptyChainIso (TopCat.of Y)
  have nat (h : C(X,Y)) (hh : MapsTo h (∅ : Set X) (∅ : Set Y)) :
      HomologicalComplex.homologyMap (qPush (TopCat.ofHom h)) 0 ≫
          HomologicalComplex.homologyMap eY.hom 0 =
        HomologicalComplex.homologyMap eX.hom 0 ≫
          HomologicalComplex.homologyMap (qSubsetMap h hh) 0 := by
    rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp]
    congr 1
    dsimp [eX,eY]
    rw [originalEmptyChainIso_hom,originalEmptyChainIso_hom]
    exact (original_rational_π_nat h hh).symm
  apply (cancel_mono (HomologicalComplex.homologyMap eY.hom 0)).mp
  rw [nat f hf,nat g hg,rational_relative_H0_eq_of_joined f g ∅ ∅ hf hg joined]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
end

/- ER02P028H0.lean · 5890ac059b8b7f63a0b7c3e452a84a9c389cd0d78c7a8fbcb946a8664534dcea.lean -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
open Set Function CategoryTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapFilledSlitHomology SourceCurtainFilledOpenCover
open SourceCurtainSlitBaseRetraction SourceCurtainOverlapSheets SourceCurtainOverlapEquiv
open SourceActualCapHomology CurrentCoefficients DG01 DG01.RationalCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

local instance originalSurfacePathConnected : PathConnectedSpace (CapSurface x) :=
  KnotHolonomy.Family.DoubleTwistSeifertGenusUpper.positiveCarrier_pathConnectedSpace
    x.m (sourceHomologyPositive x)

local instance originalSlitBasePathConnected : PathConnectedSpace (CurtainSlitBase x d) :=
  (curtainSlitBaseHomotopyEquivCap x d).symm.pathConnectedSpace

def originalH0Base : CurtainSlitBase x d :=
  curtainSlitSection x d (sourceSurfaceBase x)

/-- A geometric H0 retraction retains the actual sheet of each slit point.
Only the point inside its path-connected original curtain component is
moved to the retained surface section. -/
def originalOverlapH0Retraction : C(capFilledSlitSet x d n,CurtainOverlap x d n) where
  toFun u := curtainOverlapSheetsHomeomorph x d n
    (((filledSlitProductHomeomorph x d n).symm u).1,originalH0Base x d)
  continuous_toFun := (curtainOverlapSheetsHomeomorph x d n).continuous.comp
    ((filledSlitProductHomeomorph x d n).symm.continuous.fst.prodMk continuous_const)

def originalOverlapIntoSlit : C(CurtainOverlap x d n,capFilledSlitSet x d n) :=
  ContinuousMap.inclusion inter_subset_left

theorem originalOverlapH0Retraction_joined (z : CurtainOverlap x d n) :
    Joined (originalOverlapH0Retraction x d n (originalOverlapIntoSlit x d n z)) z := by
  let e := curtainOverlapSheetsHomeomorph x d n
  let w := e.symm z
  have hp : Joined (w.1,originalH0Base x d) (w.1,w.2) :=
    (Joined.refl w.1).prod (PathConnectedSpace.joined (originalH0Base x d) w.2)
  have he := hp.map e.continuous
  change Joined (e (w.1,originalH0Base x d)) (e w) at he
  rw [show e w = z from e.apply_symm_apply z] at he
  exact he

/-- The actual inclusion from the original slit/curtain overlap into the
entire slit open set is injective on rational singular H0. -/
theorem originalOverlapH0_injective :
    Function.Injective (HomologicalComplex.homologyMap
      (qPush (PD10.originalOpenInclusion (TopCat.of (CapFilledCarrier x d n))
        (show capFilledSlitSet x d n ∩ curtainFilledNeighborhood x d n ⊆
          capFilledSlitSet x d n from inter_subset_left))) 0).hom := by
  let H := rationalH 0
  let I : TopCat.of (CurtainOverlap x d n) ⟶ TopCat.of (capFilledSlitSet x d n) :=
    TopCat.ofHom (originalOverlapIntoSlit x d n)
  let R : TopCat.of (capFilledSlitSet x d n) ⟶ TopCat.of (CurtainOverlap x d n) :=
    TopCat.ofHom (originalOverlapH0Retraction x d n)
  have he : H.map I ≫ H.map R = 𝟙 _ := by
    rw [←Functor.map_comp]
    have hh := rational_H0_eq_of_joined
      ((originalOverlapH0Retraction x d n).comp (originalOverlapIntoSlit x d n))
      (ContinuousMap.id (CurtainOverlap x d n)) (originalOverlapH0Retraction_joined x d n)
    change H.map (I ≫ R) = H.map (𝟙 _) at hh
    exact hh.trans (H.map_id _)
  change Function.Injective (H.map I).hom
  intro a b hab
  have h := congrArg (H.map R).hom hab
  have ha := ConcreteCategory.congr_hom he a
  have hb := ConcreteCategory.congr_hom he b
  exact ha.symm.trans (h.trans hb)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
end

/- ER02P028H1.lean · 1f1ca5de0ff378a302be8929d6a678f70888c070214877d330fe3edf0e1306d5.lean -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledSlitHomology SourceCurtainFilledOpenCover
open SourceActualCapSlitSheets SourceActualCapNormalCharts SourceCurtainOverlapSheets
open SourceCurtainOverlapEquiv SourceCurtainFilledHomotopy
open SourceActualCurtainMembraneBoundary SourceActualCurtainMembraneCoordinates
open DG01 DG01.RationalCap PD10 PD08Reentry1057

/-- The original slit sheet section surjects onto the curtain H1, since
its original retraction is the same homotopy equivalence to the cap surface. -/
theorem original_overlap_H1_onto
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    Surjective (HomologicalComplex.homologyMap
      (qPush (originalOpenInclusion (TopCat.of (CapFilledCarrier x d n))
        (inter_subset_right : capFilledSlitSet x d n ∩ curtainFilledNeighborhood x d n ⊆
          curtainFilledNeighborhood x d n))) 1).hom := by
  have nonempty : Nonempty (CapSlitCoverFiber x d n) :=
    (Nat.card_pos_iff.mp (by rw [capSlitSheet_index_card x d n hn]; exact hn)).1
  let e : CapSlitCoverFiber x d n := Classical.choice nonempty
  let H := TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor _ _ 1
  let s := TopCat.ofHom (curtainOverlapSheetSection x d n e)
  let i := originalOpenInclusion (TopCat.of (CapFilledCarrier x d n))
    (inter_subset_right : capFilledSlitSet x d n ∩ curtainFilledNeighborhood x d n ⊆
      curtainFilledNeighborhood x d n)
  let r := TopCat.ofHom (curtainFilledRetraction x d n)
  haveI : IsIso (H.map r) := DG01.absoluteSupportEquiv (curtainFilledSurfaceEquiv x d n hn) 1
  have inj : Injective (H.map r).hom := (ModuleCat.mono_iff_injective (H.map r)).mp inferInstance
  have hs : s ≫ i ≫ r = 𝟙 (TopCat.of (CapSurface x)) := by
    ext p
    change curtainFilledRetraction x d n
      (curtainOverlapIntoV x d n (curtainOverlapSheetSection x d n e p)) = p
    rw [←curtainOverlap_retraction_readback,curtainOverlapRetraction_section]
  have hh : H.map s ≫ H.map i ≫ H.map r = 𝟙 _ := by
    rw [←H.map_comp,←H.map_comp,hs,H.map_id]
  intro v
  refine ⟨(H.map s).hom ((H.map r).hom v),?_⟩
  apply inj
  exact ConcreteCategory.congr_hom hh ((H.map r).hom v)

/-- Exact original sign convention: overlap maps to (inclusion,-inclusion).
The slit positive-degree homology vanishes, and the negative curtain arm is onto. -/
theorem original_signed_H1_onto
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    Surjective (ordinaryIntersectionMap (TopCat.of (CapFilledCarrier x d n))
      (capFilledSlitSet x d n) (curtainFilledNeighborhood x d n) 1) := by
  let Y := TopCat.of (CapFilledCarrier x d n)
  let U := capFilledSlitSet x d n
  let V := curtainFilledNeighborhood x d n
  have hz := capFilledSlitHomology_isZero x d coeff n 1 (by decide)
  have hsub : Subsingleton (ordinaryOpenH Y U 1) :=
    ⟨fun a b => (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) a).trans
      (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) b).symm⟩
  rintro ⟨u,v⟩
  obtain ⟨a,ha⟩ := original_overlap_H1_onto x d n hn (-v)
  refine ⟨a,?_⟩
  rw [ordinaryIntersectionMap_components]
  apply Prod.ext
  · exact hsub.elim _ _
  · change -(HomologicalComplex.homologyMap
      (qPush (originalOpenInclusion Y inter_subset_right)) 1).hom a = v
    rw [ha,neg_neg]

/-- Only the actual ordinary singular H1 of the open union is computed.
This proof does not mention compact H3 or complementary eta dimensions. -/
theorem ordinary_open_H1_zero (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V)
    (onto : Surjective (ordinaryIntersectionMap Y U V 1))
    (h0 : Injective (HomologicalComplex.homologyMap
      (qPush (originalOpenInclusion Y (inter_subset_left : U ∩ V ⊆ U))) 0).hom) :
    Subsingleton (ordinaryOpenH Y (U ∪ V) 1) := by
  have zero (z : ordinaryOpenH Y (U ∪ V) 1) : z = 0 := by
    let delta := (actualOpenOrdinaryBoundary Y U V hU hV 0).hom
    have hc : ordinaryIntersectionMap Y U V 0 (delta z) = 0 :=
      (ordinary_open_exact_intersection Y U V hU hV 0 (delta z)).mpr ⟨z,rfl⟩
    have hl := congrArg Prod.fst hc
    rw [ordinaryIntersectionMap_components] at hl
    have hd : delta z = 0 := h0 (hl.trans (map_zero _).symm)
    obtain ⟨y,hy⟩ := (ordinary_open_exact_union Y U V hU hV 0 z).mp hd
    obtain ⟨a,ha⟩ := onto y
    have hz : ordinaryUnionMap Y U V hU hV 1 y = 0 :=
      (ordinary_open_exact_middle Y U V hU hV 1 y).mpr ⟨a,ha⟩
    exact hy.symm.trans hz
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

/-- The accepted original small-chain comparison identifies the union
with the literal ambient space whenever the two native opens cover it. -/
theorem ordinary_full_cover_H1_zero (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U ∪ V = univ)
    (onto : Surjective (ordinaryIntersectionMap Y U V 1))
    (h0 : Injective (HomologicalComplex.homologyMap
      (qPush (originalOpenInclusion Y (inter_subset_left : U ∩ V ⊆ U))) 0).hom) :
    Subsingleton ((awQChains Y).homology 1) := by
  have hs := ordinary_open_H1_zero Y U V hU hV onto h0
  let E := (actualAmbientSmallUnionHomologyIso Y U V hU hV 1).symm ≪≫
    actualOrdinarySmallIso Y U V hU hV cover 1
  exact ⟨fun a b => E.toLinearEquiv.symm.injective (hs.elim _ _)⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
end

/- ER02P028FilledH1.lean · 8307dc61ebfd26fa9e586046051bf2c34295598215b1678b1d3f918b91a3511a.lean -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledSlitHomology SourceCurtainFilledOpenCover
open SC20Actual CurrentCoefficients SourceCapBranchedCarrier

/-- The literal filled cap has zero rational singular H1.  The proof is
the actual ordinary Mayer--Vietoris sequence for the original slit and
curtain opens: the overlap surjects in degree one and injects into the
slit in degree zero. -/
theorem originalFilledH1_subsingleton
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    Subsingleton ((rationalH 1).obj (TopCat.of (SourceCapBranchedCarrier.CapFilledCarrier x d n))) :=
  ordinary_full_cover_H1_zero (TopCat.of (SourceCapBranchedCarrier.CapFilledCarrier x d n))
    (capFilledSlitSet x d n) (curtainFilledNeighborhood x d n)
    (capFilledSlitSet_isOpen x d n) (curtainFilledNeighborhood_isOpen x d n)
    (curtainFilledNeighborhood_cover x d n)
    (original_signed_H1_onto x d n hn) (originalOverlapH0_injective x d n)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
end

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
#print axioms rational_H0_eq_of_joined
#print axioms originalOverlapH0Retraction_joined
#print axioms originalOverlapH0_injective
#print axioms ordinary_full_cover_H1_zero
#print axioms original_overlap_H1_onto
#print axioms original_signed_H1_onto
#print axioms ordinary_open_H1_zero
#print axioms originalFilledH1_subsingleton
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Filled
