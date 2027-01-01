import CT01OriginalRetainedSignedSuppliers
import CT01OriginalSignedCT08PositivePointedClass
import CT01OriginalActualIntegralAngularSplit
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSignedCT08CycleConstruction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01OriginalClockPrismLocalization CT01OriginalRetainedSignedSuppliers CT01OriginalIncomingExactSeamFill
open CT01OriginalRetainedCylinderRestriction CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusEnds
open CT01OriginalGivenAnnulusPositiveAngularEndpoint CT01OriginalSignedCT08PositivePointedClass
open CT01OriginalIntegralClockRectangle CT01OriginalOutgoingPointedProduct CT01ActualRetainedClockAngleSquare
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "M" => PuncturedSource d.disk
local notation "O" => outgoingParameterOpen x d
local notation "B" => unitInterval × Circle

private theorem push_comp {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    (f : C(U,V)) (g : C(V,W)) (n : ℕ) (z : (chains U).X n) :
    (push (g.comp f)).f n z = (push g).f n ((push f).f n z) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) z

private theorem bd_push {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U,V)) (z : (chains U).X 2) :
    (chains V).d 2 1 ((push f).f 2 z) = (push f).f 1 ((chains U).d 2 1 z) :=
  ConcreteCategory.congr_hom ((push f).comm 2 1) z

private theorem incomingZero (t : T) :
    (exactCT08IncomingClock x d G t).comp (prismEnd 0) =
    (exactCT08CoreLift x d G).comp (sourceAnnulusSlice d.disk 0) := by
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  change surfaceEnd d.disk (innerSourceBoundary d.disk θ,⟨0*(2+t.val),mul_nonneg (show (0:ℝ) ≤ 0 from le_rfl) (capAttachmentShift x d t).property.le⟩) =
    surfaceCore d.disk (sourceAnnulusSlice d.disk 0 θ)
  rw [original_integral_annulus_inner_actual]
  have h : (⟨0*(2+t.val),mul_nonneg (show (0:ℝ) ≤ 0 from le_rfl) (capAttachmentShift x d t).property.le⟩ : EndTime) =
      endTimeZero := Subtype.ext (zero_mul _)
  rw [h]
  exact (core_eq_end_zero (SourceBoundary d.disk) _).symm

private theorem outgoingZero (t : T) :
    (outgoingOriginalCylinder x d G t).comp (prismEnd 0) =
    (exactCT08CoreLift x d G).comp (sourceAnnulusSlice d.disk 1) := by
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  change surfaceEnd d.disk (outerSourceBoundary d.disk θ,⟨0*(2+t.val),mul_nonneg (show (0:ℝ) ≤ 0 from le_rfl) (capAttachmentShift x d t).property.le⟩) =
    surfaceCore d.disk (sourceAnnulusSlice d.disk 1 θ)
  rw [original_integral_annulus_outer_actual]
  have h : (⟨0*(2+t.val),mul_nonneg (show (0:ℝ) ≤ 0 from le_rfl) (capAttachmentShift x d t).property.le⟩ : EndTime) =
      endTimeZero := Subtype.ext (zero_mul _)
  rw [h]
  exact (core_eq_end_zero (SourceBoundary d.disk) _).symm

/-- The exact unknown outgoing filler reduces to the native positive
loop on the SAME physical outgoing seam. Every actual b supplied by
the given original normalized z inherits it by a literal integral chain. -/
theorem original_outgoing_actual_fill_of_positive_fill
    (t : T) (z : (chains M).X 2) (hz : SourceFundamentalCycle d.disk z)
    (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (a b : (chains Circle).X 1)
    (ha : (chains Circle).d 1 0 a = 0) (hb : (chains Circle).d 1 0 b = 0)
    (split : (chains M).d 2 1 z =
      (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b)
    (oPlus : (chains O).X 2)
    (hPlus : (chains O).d 2 1 oPlus = (push (outgoingSeam x d G t)).f 1 originalPositiveCircleChain) :
    ∃ o : (chains O).X 2, (chains O).d 2 1 o = (push (outgoingSeam x d G t)).f 1 b := by
  obtain ⟨W,hW⟩ := given_source_outgoing_angular_chain_is_positive_class d.disk z hz p hp a b ha hb split
  let j := outgoingSeam x d G t
  refine ⟨oPlus+(push j).f 2 W,?_⟩
  change ((chains O).d 2 1).hom _ = _
  rw [map_add]
  change (chains O).d 2 1 oPlus + (chains O).d 2 1 ((push j).f 2 W) = _
  rw [hPlus,bd_push,hW]
  change (push j).f 1 originalPositiveCircleChain + ((push j).f 1).hom (b-originalPositiveCircleChain) = _
  rw [map_sub]
  change (push j).f 1 originalPositiveCircleChain + ((push j).f 1 b-(push j).f 1 originalPositiveCircleChain) = _
  abel

/-- Constructs both retained product prisms, the actual negative incoming
fill, and the actual signed closed cycle, and consumes r350 on this same
constructed cycle. Only the original exact angular split and a positive
native generator fill on the actual outgoing Seifert trim are inputs. -/
theorem original_signed_cycle_constructs_from_one_outgoing_fill
    (t ti : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val)
    (z : (chains M).X 2) (hz : SourceFundamentalCycle d.disk z)
    (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (a b : (chains Circle).X 1)
    (ha : (chains Circle).d 1 0 a = 0) (hb : (chains Circle).d 1 0 b = 0)
    (split : (chains M).d 2 1 z =
      (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b)
    (oPlus : (chains O).X 2)
    (hPlus : (chains O).d 2 1 oPlus = (push (outgoingSeam x d G t)).f 1 originalPositiveCircleChain) :
    ∃ Pi Po : (chains B).X 2, ∃ i : (chains physicalIncomingDisk).X 2, ∃ o : (chains O).X 2,
      (chains B).d 2 1 Pi = (push (prismEnd 1)).f 1 a - (push (prismEnd 0)).f 1 a ∧
      (chains B).d 2 1 Po = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b ∧
      (chains physicalIncomingDisk).d 2 1 i = -(push (originalIncomingAngleSeam x d ti)).f 1 a ∧
      (chains O).d 2 1 o = (push (outgoingSeam x d G t)).f 1 b ∧
      let r := (push (exactCT08CoreLift x d G)).f 2 z +
        (push (exactCT08IncomingClock x d G ti)).f 2 Pi + (push (outgoingOriginalCylinder x d G t)).f 2 Po
      let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
        (push (physicalCapMap x d G)).f 2 o
      let q := outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint)
      let A : Set Y := ({q} : Set Y)ᶜ
      let F := (retainedMap x d G).comp (outgoingRetainedSquare x d G t η hη hlt)
      (chains Y).d 2 1 Z = 0 ∧
      ∃ U : (chains Y).X 3, ∃ V : (chains (↥A)).X 2,
        Z - rectangleZ F = (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V := by
  obtain ⟨Pi,hPi⟩ := original_product_integral_prism_exists a ha
  obtain ⟨Po,hPo⟩ := original_product_integral_prism_exists b hb
  obtain ⟨i,hi⟩ := original_incoming_exact_angular_fill x d ti a ha
  obtain ⟨o,ho⟩ := original_outgoing_actual_fill_of_positive_fill x d G t z hz p hp a b ha hb split oPlus hPlus
  refine ⟨Pi,Po,i,o,hPi,hPo,hi,ho,?_,?_⟩
  · dsimp only
    let j := exactCT08CoreLift x d G
    let I0 := exactCT08IncomingClock x d G ti
    let O0 := outgoingOriginalCylinder x d G t
    let F := retainedMap x d G
    let II := incomingMap x d G
    let OO := physicalCapMap x d G
    let r := (push j).f 2 z + (push I0).f 2 Pi + (push O0).f 2 Po
    have topI : F.comp (I0.comp (prismEnd 1)) = II.comp (originalIncomingAngleSeam x d ti) := by
      apply ContinuousMap.ext
      exact exactCT08IncomingClock_top_posts x d G ti
    have topO : F.comp (O0.comp (prismEnd 1)) = OO.comp (outgoingSeam x d G t) := by
      apply ContinuousMap.ext
      exact exactCT08OutgoingClock_top_posts x d G t
    have hr : (chains R).d 2 1 r =
      (push (I0.comp (prismEnd 1))).f 1 a + (push (O0.comp (prismEnd 1))).f 1 b := by
      change ((chains R).d 2 1).hom ((push j).f 2 z+(push I0).f 2 Pi+(push O0).f 2 Po) = _
      rw [map_add,map_add]
      change (chains R).d 2 1 ((push j).f 2 z) + (chains R).d 2 1 ((push I0).f 2 Pi) +
        (chains R).d 2 1 ((push O0).f 2 Po) = _
      rw [bd_push,bd_push,bd_push,split,hPi,hPo]
      change ((push j).f 1).hom (_+_) + ((push I0).f 1).hom (_-_) + ((push O0).f 1).hom (_-_) = _
      rw [map_add,map_sub,map_sub]
      change (push j).f 1 ((push (sourceAnnulusSlice d.disk 0)).f 1 a) +
        (push j).f 1 ((push (sourceAnnulusSlice d.disk 1)).f 1 b) +
        ((push I0).f 1 ((push (prismEnd 1)).f 1 a) - (push I0).f 1 ((push (prismEnd 0)).f 1 a)) +
        ((push O0).f 1 ((push (prismEnd 1)).f 1 b) - (push O0).f 1 ((push (prismEnd 0)).f 1 b)) = _
      rw [←push_comp,←push_comp,←push_comp,←push_comp,←push_comp,←push_comp]
      rw [show I0.comp (prismEnd 0) = j.comp (sourceAnnulusSlice d.disk 0) from incomingZero x d G ti,
        show O0.comp (prismEnd 0) = j.comp (sourceAnnulusSlice d.disk 1) from outgoingZero x d G t]
      abel
    change ((chains Y).d 2 1).hom ((push F).f 2 r + (push II).f 2 i - (push OO).f 2 o) = 0
    rw [map_sub,map_add]
    change (chains Y).d 2 1 ((push F).f 2 r) + (chains Y).d 2 1 ((push II).f 2 i) -
      (chains Y).d 2 1 ((push OO).f 2 o) = 0
    rw [bd_push,bd_push,bd_push,hr,hi,ho]
    change ((push F).f 1).hom (_+_) + ((push II).f 1).hom (-_) - _ = 0
    rw [map_add,map_neg]
    change (push F).f 1 ((push (I0.comp (prismEnd 1))).f 1 a) +
      (push F).f 1 ((push (O0.comp (prismEnd 1))).f 1 b) +
      -((push II).f 1 ((push (originalIncomingAngleSeam x d ti)).f 1 a)) -
      (push OO).f 1 ((push (outgoingSeam x d G t)).f 1 b) = 0
    rw [←push_comp,←push_comp,←push_comp,←push_comp,topI,topO]
    abel
  · exact original_given_signed_CT08_matches_positive_pointed_rectangle x d G t ti η hη hlt
      z hz p hp a b ha hb split (exactCT08CoreLift x d G) (fun _ => rfl)
      (exactCT08IncomingClock x d G ti) (fun _ => rfl) Pi Po hPo i o ho

open CT01OriginalActualIntegralAngularSplit

/-- The input is the actual arbitrary original normalized z and one native
positive outgoing cap fill. Both original angular cycles, both retained
product prisms, both cap fillers and signed closed pointed class are outputs. -/
theorem original_given_CT08_closed_cycle_of_actual_positive_outgoing
    (t ti : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val)
    (z : (chains M).X 2) (hz : SourceFundamentalCycle d.disk z)
    (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (oPlus : (chains O).X 2)
    (hPlus : (chains O).d 2 1 oPlus = (push (outgoingSeam x d G t)).f 1 originalPositiveCircleChain) :
    ∃ a b : (chains Circle).X 1,
      (chains Circle).d 1 0 a = 0 ∧ (chains Circle).d 1 0 b = 0 ∧
      (chains M).d 2 1 z =
        (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b ∧
      ∃ Pi Po : (chains B).X 2, ∃ i : (chains physicalIncomingDisk).X 2, ∃ o : (chains O).X 2,
        (chains B).d 2 1 Pi = (push (prismEnd 1)).f 1 a - (push (prismEnd 0)).f 1 a ∧
        (chains B).d 2 1 Po = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b ∧
        (chains physicalIncomingDisk).d 2 1 i = -(push (originalIncomingAngleSeam x d ti)).f 1 a ∧
        (chains O).d 2 1 o = (push (outgoingSeam x d G t)).f 1 b ∧
        let r := (push (exactCT08CoreLift x d G)).f 2 z +
          (push (exactCT08IncomingClock x d G ti)).f 2 Pi + (push (outgoingOriginalCylinder x d G t)).f 2 Po
        let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
          (push (physicalCapMap x d G)).f 2 o
        let q := outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint)
        let A : Set Y := ({q} : Set Y)ᶜ
        let F := (retainedMap x d G).comp (outgoingRetainedSquare x d G t η hη hlt)
        (chains Y).d 2 1 Z = 0 ∧
        ∃ U : (chains Y).X 3, ∃ V : (chains (↥A)).X 2,
          Z - rectangleZ F = (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V := by
  obtain ⟨a,b,ha,hb,h⟩ := original_actual_angular_cycle_split d.disk z hz
  exact ⟨a,b,ha,hb,h,
    original_signed_cycle_constructs_from_one_outgoing_fill x d G t ti η hη hlt z hz p hp
      a b ha hb h oPlus hPlus⟩

#print axioms original_given_CT08_closed_cycle_of_actual_positive_outgoing

#print axioms original_outgoing_actual_fill_of_positive_fill
#print axioms original_signed_cycle_constructs_from_one_outgoing_fill
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSignedCT08CycleConstruction
