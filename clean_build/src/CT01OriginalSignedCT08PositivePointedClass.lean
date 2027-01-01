import CT01OriginalClockOtherRetainedSupport
import CT01OriginalGivenFullPrismPositiveRectangle
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSignedCT08PositivePointedClass
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01OutgoingFixedClockCapAvoidance CT01OutgoingCutClamp CT01OutgoingSelectedChainComparison
open CT01OriginalOutgoingPointedProduct CT01OriginalFullClockRestriction CT01OriginalClockPrismLocalization
open CT01OriginalIntegralClockRectangle CT01OriginalGivenFullPrismPositiveRectangle
open CT01OriginalClockOtherRetainedSupport CT01OriginalRetainedCylinderRestriction
open CT01OriginalSourceIntegralAnnulusStrip CT01ActualRetainedClockAngleSquare
open CT01CurrentOutgoingPhysicalProductCollar
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "M" => PuncturedSource d.disk
local notation "O" => outgoingParameterOpen x d
local notation "B" => unitInterval × Circle

private theorem push_comp {S1 S2 S3 : Type} [TopologicalSpace S1] [TopologicalSpace S2] [TopologicalSpace S3]
    (f : C(S1,S2)) (g : C(S2,S3)) (n : ℕ) (v : (chains S1).X n) :
    (push (g.comp f)).f n v = (push g).f n ((push f).f n v) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) v

private theorem factors {X : Type} [TopologicalSpace X]
    (A : Set Y) (f : C(X,Y)) (h : ∀ u, f u ∈ A) (w : (chains X).X 2) :
    ∃ v : (chains (↥A)).X 2,
      (push (subtypeInclusion A)).f 2 v = (push f).f 2 w := by
  let g : C(X,↥A) := ⟨fun u => ⟨f u,h u⟩,f.continuous.subtype_mk h⟩
  exact ⟨(push g).f 2 w,(push_comp g (subtypeInclusion A) 2 w).symm⟩

/-- Exact original CT08 receiver on the literal signed three-carrier chain.
The core and incoming clock maps are specified by their source-only
historical pointwise formulas; both full prisms and the two fills are
the supplied original chains, not replaced silently. The temporary
outgoing fill retraction is accounted for by an explicit absolute
three-boundary, so the conclusion concerns the ORIGINAL signed chain. -/
theorem original_given_signed_CT08_matches_positive_pointed_rectangle
    (t ti : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val)
    (z : (chains M).X 2) (hz : SourceFundamentalCycle d.disk z)
    (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p)
    (a b : (chains Circle).X 1)
    (ha : (chains Circle).d 1 0 a = 0) (hb : (chains Circle).d 1 0 b = 0)
    (h : (chains M).d 2 1 z =
      (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b)
    (jCore : C(M,R))
    (coreRead : ∀ u : M, (jCore u).val = surfaceCore d.disk u)
    (jIn : C(B,R))
    (inRead : ∀ w : B, (jIn w).val =
      surfaceEnd d.disk (innerSourceBoundary d.disk w.2,
        ⟨w.1.val*(2+ti.val),mul_nonneg w.1.property.1 (capAttachmentShift x d ti).property.le⟩))
    (PIn POut : (chains B).X 2)
    (hOut : (chains B).d 2 1 POut =
      (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b)
    (i : (chains physicalIncomingDisk).X 2) (o : (chains O).X 2)
    (ho : (chains O).d 2 1 o = (push (outgoingSeam x d G t)).f 1 b) :
    let q := outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint)
    let A : Set Y := ({q} : Set Y)ᶜ
    let retained := (push jCore).f 2 z + (push jIn).f 2 PIn + (push (outgoingOriginalCylinder x d G t)).f 2 POut
    let Z := (push (retainedMap x d G)).f 2 retained + (push (incomingMap x d G)).f 2 i -
      (push (physicalCapMap x d G)).f 2 o
    let F := (retainedMap x d G).comp (outgoingRetainedSquare x d G t η hη hlt)
    ∃ U : (chains Y).X 3, ∃ V : (chains (↥A)).X 2,
      Z - rectangleZ F = (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V := by
  dsimp only
  let q := outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint)
  let A : Set Y := ({q} : Set Y)ᶜ
  let j := subtypeInclusion A
  let f := retainedMap x d G
  let F := f.comp (outgoingRetainedSquare x d G t η hη hlt)
  let H := outgoingOriginalCylinder x d G t
  let zR := (push jCore).f 2 z + (push jIn).f 2 PIn + (push H).f 2 POut
  let r := outgoingCutClamp x d G t
  let e := (physicalCapMap x d G).comp (subtypeInclusion (outgoingAtCutCapDomain x d G t))
  let oo := (push r).f 2 o
  let Z₀ := (push f).f 2 zR + (push (incomingMap x d G)).f 2 i - (push (physicalCapMap x d G)).f 2 o
  let Z₁ := (push f).f 2 zR + (push (incomingMap x d G)).f 2 i - (push e).f 2 oo
  obtain ⟨W,hW⟩ := selected_signed_chain_change_is_boundary x d G t b o zR i ho
  change (chains Y).d 3 2 W = Z₁-Z₀ at hW
  obtain ⟨u,v,hv⟩ := original_given_full_prism_matches_positive_retained_rectangle
    x d G t η hη hlt z hz p hp a b ha hb h POut hOut
  change (push (f.comp H)).f 2 POut - rectangleZ F =
    (chains Y).d 3 2 u + (push j).f 2 v at hv
  obtain ⟨vCore,hvCore⟩ := factors x d G A (f.comp jCore)
    (fun s => other_original_retained_terms_miss_outgoing_point x d G t η hη hlt
      (jCore s) (Or.inl ⟨s,coreRead s⟩)) z
  obtain ⟨vIn,hvIn⟩ := factors x d G A (f.comp jIn)
    (fun s => other_original_retained_terms_miss_outgoing_point x d G t η hη hlt
      (jIn s) (Or.inr ⟨s.2,_,inRead s⟩)) PIn
  let c := outgoingClock x d t η hη hlt bandMidClock
  have hc : c.val < t.val := by
    change t.val-η+η*(1/2:ℝ) < t.val
    linarith
  have hcaps := outgoingStrictLower_fullVsCutCap x d G bandAnglePoint c t hc
  obtain ⟨vPhysIn,hPhysIn⟩ := factors x d G A (incomingMap x d G) hcaps.2.2.1 i
  obtain ⟨vPhysOut,hPhysOut⟩ := factors x d G A e hcaps.2.2.2 oo
  have hR : (push f).f 2 zR = (push (f.comp jCore)).f 2 z +
      (push (f.comp jIn)).f 2 PIn + (push (f.comp H)).f 2 POut := by
    change ((push f).f 2).hom ((push jCore).f 2 z+(push jIn).f 2 PIn+(push H).f 2 POut) = _
    rw [map_add,map_add]
    change (push f).f 2 ((push jCore).f 2 z)+(push f).f 2 ((push jIn).f 2 PIn)+
      (push f).f 2 ((push H).f 2 POut) = _
    rw [←push_comp,←push_comp,←push_comp]
  let VV := v + vCore + vIn + vPhysIn - vPhysOut
  have hZ : Z₁ - rectangleZ F = (chains Y).d 3 2 u + (push j).f 2 VV := by
    change (push f).f 2 zR + (push (incomingMap x d G)).f 2 i -
      (push e).f 2 oo - rectangleZ F = (chains Y).d 3 2 u +
        ((push j).f 2).hom (v+vCore+vIn+vPhysIn-vPhysOut)
    rw [hR,map_sub,map_add,map_add,map_add]
    change _ = (chains Y).d 3 2 u + ((push j).f 2 v+(push j).f 2 vCore+
      (push j).f 2 vIn+(push j).f 2 vPhysIn-(push j).f 2 vPhysOut)
    rw [hvCore,hvIn,hPhysIn,hPhysOut]
    calc
      _ = ((push (f.comp H)).f 2 POut - rectangleZ F) +
          ((push (f.comp jCore)).f 2 z + (push (f.comp jIn)).f 2 PIn +
            (push (incomingMap x d G)).f 2 i - (push e).f 2 oo) := by abel
      _ = _ := by rw [hv]; abel
  refine ⟨u-W,VV,?_⟩
  change Z₀ - rectangleZ F = ((chains Y).d 3 2).hom (u-W) + (push j).f 2 VV
  rw [map_sub]
  change _ = (chains Y).d 3 2 u - (chains Y).d 3 2 W + (push j).f 2 VV
  rw [hW]
  calc
    _ = Z₁ - rectangleZ F - (Z₁-Z₀) := by abel
    _ = _ := by rw [hZ]; abel

#print axioms original_given_signed_CT08_matches_positive_pointed_rectangle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSignedCT08PositivePointedClass
