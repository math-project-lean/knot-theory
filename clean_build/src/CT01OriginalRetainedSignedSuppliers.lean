import CT01OriginalClockPrismLocalization
import CT01OriginalIncomingExactSeamFill
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory AlgebraicTopology Manifold
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalRetainedSignedSuppliers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01OriginalRetainedCylinderRestriction CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
attribute [local instance] quotientTopology
local notation "B" => unitInterval × Circle

/-- Explicit independent integral full product prism with literal ordered
endpoints. It need not be the historical formal sum; pointed comparison is
universal in a prism with this differential on the same product. -/
theorem original_product_integral_prism_exists (a : (chains Circle).X 1)
    (ha : (chains Circle).d 1 0 a = 0) :
    ∃ P : (chains B).X 2, (chains B).d 2 1 P =
      (push (prismEnd 1)).f 1 a - (push (prismEnd 0)).f 1 a := by
  let H : TopCat.Homotopy (TopCat.ofHom (prismEnd 0)) (TopCat.ofHom (prismEnd 1)) :=
    { toContinuousMap := ContinuousMap.id B
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let L := H.singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have h := L.comm 1
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at h
  have e := ConcreteCategory.congr_hom h a
  change (push (prismEnd 0)).f 1 a =
    (L.hom 0 1).hom ((chains Circle).d 1 0 a) +
      (chains B).d 2 1 ((L.hom 1 2) a) + (push (prismEnd 1)).f 1 a at e
  rw [ha,map_zero,zero_add] at e
  refine ⟨-((L.hom 1 2) a),?_⟩
  change ((chains B).d 2 1).hom (-((L.hom 1 2) a)) = _
  rw [map_neg,e]
  abel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "R" => originalSurfacePortion x d G
local notation "M" => PuncturedSource d.disk

def exactCT08CoreLift : C(M,R) := by
  have inside (p : M) : surfaceCore d.disk p ∈ R := by
    change (0:ℝ) < (1 + capAttachmentWidth x d) + 1
    linarith [capAttachmentWidth_pos x d]
  have c : Continuous (surfaceCore d.disk) := by
    change Continuous (fun p : M => (⟦Sum.inl p⟧ : Completion.Surface d.disk))
    exact continuous_quot_mk.comp continuous_inl
  exact ⟨fun p => ⟨surfaceCore d.disk p,inside p⟩,c.subtype_mk inside⟩

def exactCT08IncomingClock (t : T) : C(B,R) := by
  let B₀ : C(Circle,SourceBoundary d.disk) :=
    ⟨innerSourceBoundary d.disk,(innerSourceCircle_smooth d.disk).continuous.subtype_mk _⟩
  let C : C(unitInterval,EndTime) :=
    ⟨fun u => ⟨u.val*(2+t.val),mul_nonneg u.property.1 (capAttachmentShift x d t).property.le⟩,
      (continuous_subtype_val.mul continuous_const).subtype_mk _⟩
  have ce : Continuous (surfaceEnd d.disk) := by
    change Continuous (endMap (SourceBoundary d.disk))
    exact continuous_quot_mk.comp continuous_inr
  let H : C(B,Completion.Surface d.disk) :=
    ⟨fun p => surfaceEnd d.disk (B₀ p.2,C p.1),
      ce.comp ((B₀.continuous.comp continuous_snd).prodMk (C.continuous.comp continuous_fst))⟩
  have inside (p : B) : H p ∈ R := by
    change p.1.val*(2+t.val) < (1+capAttachmentWidth x d)+1
    refine (mul_le_of_le_one_left (capAttachmentShift x d t).property.le p.1.property.2).trans_lt ?_
    linarith [t.property.2]
  exact ⟨fun p => ⟨H p,inside p⟩,H.continuous.subtype_mk inside⟩

theorem exactCT08IncomingClock_top_posts (t : T) (θ : Circle) :
    retainedMap x d G (exactCT08IncomingClock x d G t (1,θ)) =
      incomingMap x d G (originalIncomingAngleSeam x d t θ) := by
  apply original_incoming_exact_seam_posts x d G t θ
  change surfaceEnd d.disk _ = surfaceEnd d.disk _
  congr 1
  exact Prod.ext rfl (Subtype.ext (one_mul _))

theorem exactCT08OutgoingClock_top_posts (t : T) (θ : Circle) :
    retainedMap x d G (outgoingOriginalCylinder x d G t (1,θ)) =
      physicalCapMap x d G (outgoingSeam x d G t θ) := by
  have hf : cylinderFraction x d t t le_rfl = 1 := by
    apply Subtype.ext
    change (2+t.val)/(2+t.val) = 1
    exact div_self (by linarith [t.property.1])
  have h := outgoingOriginalCylinder_native_readback x d G t t le_rfl θ
  rw [hf] at h
  rw [h]
  exact toRetainedOuter_eq x d G _

#print axioms original_product_integral_prism_exists
#print axioms exactCT08CoreLift
#print axioms exactCT08IncomingClock
#print axioms exactCT08IncomingClock_top_posts
#print axioms exactCT08OutgoingClock_top_posts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalRetainedSignedSuppliers
