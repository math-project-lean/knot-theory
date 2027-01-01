import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01LiteralPhysicalMeridianClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open GG20
theorem trueTubeSpatialPosting (b : UnitS3 × capAttachmentTimeOpen x d) (z v : Model 2)
    (hz : 0<z 1) (eq : originalCollarAmbient x d S.completion true b=originalEndTube (d:=d.disk) true z v) :
    b.1=tubeMap d.representative (Circle.exp (z 0),v) := by
  have ht : Completion.positiveTimeToEndTime (⟨z 1,hz⟩ : Completion.PositiveTime)=
      (⟨max (z 1) 0,by change (0:ℝ)≤max (z 1) 0; exact le_max_right _ _⟩ : Completion.EndTime) :=
    Subtype.ext (max_eq_left hz.le).symm
  have ee : openEndMap (d:=d.disk) true (b.1,capAttachmentShift x d b.2)=
      openEndMap (d:=d.disk) true (tubeMap d.representative (Circle.exp (z 0),v),⟨z 1,hz⟩) := by
    change _=originalEndTube (d:=d.disk) true z v at eq
    refine eq.trans ?_
    simp only[openEndMap,endKnot,originalEndTube,ite_true,Completion.outerOpenEnd,ht]
  exact congrArg Prod.fst ((actualOpenEnd_isOpenEmbedding S.completion true).injective ee)
theorem nativeActualCircle_coordinates (r : ℝ) (v : Circle) :
    nativeCircleVector r v=r • circleCoordinates v := by
  apply congrArg (fun w : Model 2=>r • w)
  ext i
  rw [complexToNative_coord]; fin_cases i <;> rfl
include hS hPositive in
theorem actualSpatialNativeMeridian_class (z : Model 2) (hz : 0<z 1) (a : axisPlane) (ha : a.val∈(C).chart.source)
    (e : originalEndTube (d:=d.disk) true z 0=(C).chart a.val) (R : ℝ) (hR : 0<R)
    (k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d))
    (Q : C(punctBox (a:=a) (R:=R),Complement d.representative))
    (hk : ∀ q,(Q q).val=(k (incDiskBox q)).1 ∧ originalCollarAmbient x d S.completion true (k (incDiskBox q))=(C).chart (origPunctPos q)) :
    ∃ ε>0,∀ r (hr : 0<r),r<ε → ∃ hrR : r<R,
      integralSingularHomologyMap 1 (Q.comp (((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR))) positiveCircleClass =
      originalExteriorPositiveMeridianClass d.representative (Circle.exp (z 0)) := by
  obtain ⟨ε,hε,hall⟩ := actualPhysicalMeridian_punctBoxClass x d n S hS hPositive p z hz a ha e R hR
  refine ⟨min ε (tubeRadius d.representative),lt_min hε (tubeRadius_pos _),?_⟩
  intro r hr he
  obtain ⟨hrR,W,hW,eq⟩ := hall r hr (he.trans_le (min_le_left _ _))
  have hrK := he.trans_le (min_le_right ε (tubeRadius d.representative))
  have spatial : Q.comp W=originalRadiusMeridian d.representative (Circle.exp (z 0)) r hr hrK := by
    apply ContinuousMap.ext; intro v; apply Subtype.ext
    apply Eq.trans _ (originalRadiusMeridian_readback d.representative (Circle.exp (z 0)) r hr hrK v).symm
    change (Q (W v)).val=_
    rw [(hk _).1,←nativeActualCircle_coordinates]
    exact trueTubeSpatialPosting x d n S _ z _ hz ((hk _).2.trans (hW v))
  refine ⟨hrR,?_⟩
  rw [integralSingularHomologyMap_comp,LinearMap.comp_apply,←eq,←LinearMap.comp_apply,←integralSingularHomologyMap_comp,spatial]
  exact originalRadiusMeridian_homology_positive _ _ _ _ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualSpatialNativeMeridian_class
