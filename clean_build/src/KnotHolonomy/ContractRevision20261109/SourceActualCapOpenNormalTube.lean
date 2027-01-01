import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryRelativeTube

/-!
The SAME relative map gives an actual open normal neighborhood of the whole
cap in the original closed ball. The source is an open neighborhood of the
zero section, not an assumed full product cylinder. The positive normal
frame is applied by preimage, with the same target W and same cap divisor.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapOpenNormalTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapUniformInjectivity SourceActualCapRelativeNormalMap SourceActualCapBallTube
open SourceActualCapInteriorLocalDiffeomorph SourceActualCapBoundaryRelativeTube
open SourceActualCapPositiveNormalCoordinates

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capOpenNormalDomain : Set (CapNormalSource x) :=
  (capInteriorTubeDomain x d ∪ capBoundaryTubeDomain x d) ∩
    {q | ‖q.2‖<capBallNormalRadius x d}

theorem capOpenNormalDomain_isOpen : IsOpen (capOpenNormalDomain x d) :=
  ((capInteriorTubeDomain_isOpen x d).union (capBoundaryTubeDomain_isOpen x d)).inter
    (isOpen_Iio.preimage (continuous_norm.comp continuous_snd))

theorem capOpenNormalDomain_zero (p : CapSurface x) : (p,0)∈capOpenNormalDomain x d := by
  constructor
  · rcases boundaryModel.isInteriorPoint_or_isBoundaryPoint p with hp|hp
    · exact Or.inl (capInteriorTubeDomain_zero x d p hp)
    · exact Or.inr (capBoundaryTubeDomain_zero x d p hp)
  · change ‖(0 : ℝ × ℝ)‖<capBallNormalRadius x d
    simpa only [norm_zero] using capBallNormalRadius_pos x d

theorem capOpenNormalDomain_closed (q : CapNormalSource x)
    (hq : q∈capOpenNormalDomain x d) :
    q∈capClosedNormalDomain x (capBallNormalRadius x d) := by
  change ‖q.2‖≤capBallNormalRadius x d
  exact hq.2.le

def capOpenNormalTube (q : capOpenNormalDomain x d) : ClosedBall4 :=
  ⟨capRelativeNormalFunction x d q.val,
    capBallNormalRadius_ball x d q.val (capOpenNormalDomain_closed x d q.val q.property)⟩

theorem capOpenNormalTube_continuous : Continuous (capOpenNormalTube x d) :=
  ((capRelativeNormalMap_smooth x d).continuous.comp continuous_subtype_val).subtype_mk _

theorem capOpenNormalTube_injective : Injective (capOpenNormalTube x d) := by
  intro q r h
  apply Subtype.ext
  exact capBallNormalRadius_injOn x d (capOpenNormalDomain_closed x d q.val q.property)
    (capOpenNormalDomain_closed x d r.val r.property) (congrArg Subtype.val h)

def capInteriorTubeForward (q : capInteriorTubeDomain x d) : ClosedBall4 :=
  ⟨capRelativeNormalFunction x d q.val,Metric.ball_subset_closedBall q.property.2⟩

theorem capInteriorTubeForward_isOpenMap : IsOpenMap (capInteriorTubeForward x d) := by
  intro V hV
  have hO := (capInteriorTubeDomain_isOpenMap x d) V hV
  have he : capInteriorTubeForward x d '' V =
      (Subtype.val : ClosedBall4 → E4) ⁻¹'
        ((capInteriorTubeDomain x d).domRestrict (capRelativeNormalFunction x d) '' V) := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q,hq,rfl⟩
    · rintro ⟨q,hq,hqy⟩
      exact ⟨q,hq,Subtype.ext hqy⟩
  rw [he]
  exact hO.preimage continuous_subtype_val

theorem capOpenNormalTube_isOpenMap : IsOpenMap (capOpenNormalTube x d) := by
  intro V hV
  let A : Set (CapNormalSource x) := Subtype.val '' V
  have hA : IsOpen A :=
    (capOpenNormalDomain_isOpen x d).isOpenEmbedding_subtypeVal.isOpenMap V hV
  let Vi : Set (capInteriorTubeDomain x d) := Subtype.val ⁻¹' A
  let Vb : Set (capBoundaryTubeDomain x d) := Subtype.val ⁻¹' A
  have hVi : IsOpen Vi := hA.preimage continuous_subtype_val
  have hVb : IsOpen Vb := hA.preimage continuous_subtype_val
  have he : capOpenNormalTube x d '' V=
      capInteriorTubeForward x d '' Vi ∪ capBoundaryTubeForward x d '' Vb := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      rcases q.property.1 with hi|hb
      · exact Or.inl ⟨⟨q.val,hi⟩,⟨q,hq,rfl⟩,rfl⟩
      · exact Or.inr ⟨⟨q.val,hb⟩,⟨q,hq,rfl⟩,rfl⟩
    · rintro (⟨q,hq,hqy⟩|⟨q,hq,hqy⟩)
      · rcases hq with ⟨r,hr,he⟩
        refine ⟨r,hr,?_⟩
        apply Subtype.ext
        change capRelativeNormalFunction x d r.val=y.val
        rw [he]
        exact congrArg Subtype.val hqy
      · rcases hq with ⟨r,hr,he⟩
        refine ⟨r,hr,?_⟩
        apply Subtype.ext
        change capRelativeNormalFunction x d r.val=y.val
        rw [he]
        exact congrArg Subtype.val hqy
  rw [he]
  exact ((capInteriorTubeForward_isOpenMap x d) Vi hVi).union
    ((capBoundaryTubeForward_isOpenMap x d) Vb hVb)

theorem capOpenNormalTube_isOpenEmbedding : IsOpenEmbedding (capOpenNormalTube x d) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (capOpenNormalTube_continuous x d)
    (capOpenNormalTube_injective x d) (capOpenNormalTube_isOpenMap x d)

def capOpenNormalImage : Set ClosedBall4 := range (capOpenNormalTube x d)

theorem capOpenNormalImage_isOpen : IsOpen (capOpenNormalImage x d) :=
  (capOpenNormalTube_isOpenEmbedding x d).isOpen_range

def capOpenNormalHomeomorph : capOpenNormalDomain x d ≃ₜ capOpenNormalImage x d :=
  (capOpenNormalTube_isOpenEmbedding x d).isEmbedding.toHomeomorph

theorem capOpenNormalHomeomorph_value (q : capOpenNormalDomain x d) :
    ((capOpenNormalHomeomorph x d q).val : E4)=capRelativeNormalFunction x d q.val := rfl

theorem capOpenNormalImage_contains_cap (y : ClosedBall4) (hy : y.val∈sourceCapDivisor x d) :
    y∈capOpenNormalImage x d := by
  rcases hy with ⟨p,hp⟩
  refine ⟨⟨(p,0),capOpenNormalDomain_zero x d p⟩,?_⟩
  apply Subtype.ext
  change capRelativeNormalMap x d p 0=y.val
  rw [capRelativeNormalMap_axis]
  exact hp

theorem capOpenNormalTube_divisor_iff (q : capOpenNormalDomain x d) :
    (capOpenNormalTube x d q).val∈sourceCapDivisor x d ↔ q.val.2=0 :=
  capBallNormalRadius_divisor_iff x d q.val (capOpenNormalDomain_closed x d q.val q.property)

def capPositiveOpenNormalDomain : Set (CapNormalSource x) :=
  (capPositiveNormalDiffeomorph x d) ⁻¹' capOpenNormalDomain x d

theorem capPositiveOpenNormalDomain_isOpen : IsOpen (capPositiveOpenNormalDomain x d) :=
  (capOpenNormalDomain_isOpen x d).preimage (capPositiveNormalDiffeomorph x d).toHomeomorph.continuous

theorem capPositiveOpenNormalDomain_zero (p : CapSurface x) :
    (p,0)∈capPositiveOpenNormalDomain x d := by
  change (p,capPositiveNormalFrame x d p 0)∈capOpenNormalDomain x d
  rw [map_zero]
  exact capOpenNormalDomain_zero x d p

def capPositiveOpenDomainHomeomorph : capPositiveOpenNormalDomain x d ≃ₜ capOpenNormalDomain x d :=
  (capPositiveNormalDiffeomorph x d).toHomeomorph.subtype (fun _ => Iff.rfl)

def capPositiveOpenNormalHomeomorph : capPositiveOpenNormalDomain x d ≃ₜ capOpenNormalImage x d :=
  (capPositiveOpenDomainHomeomorph x d).trans (capOpenNormalHomeomorph x d)

def capPositiveOpenNormalTube (q : capPositiveOpenNormalDomain x d) : ClosedBall4 :=
  (capPositiveOpenNormalHomeomorph x d q).val

theorem capPositiveOpenNormalTube_value (q : capPositiveOpenNormalDomain x d) :
    (capPositiveOpenNormalTube x d q).val=
      capRelativeNormalMap x d q.val.1 (capPositiveNormalFrame x d q.val.1 q.val.2) := rfl

theorem capPositiveOpenNormalTube_axis (p : CapSurface x) :
    (capPositiveOpenNormalTube x d ⟨(p,0),capPositiveOpenNormalDomain_zero x d p⟩).val=
      (sourceCap x d).map p := by
  rw [capPositiveOpenNormalTube_value,map_zero,capRelativeNormalMap_axis]

theorem capPositiveOpenNormalTube_divisor_iff (q : capPositiveOpenNormalDomain x d) :
    (capPositiveOpenNormalTube x d q).val∈sourceCapDivisor x d ↔ q.val.2=0 := by
  have h := capOpenNormalTube_divisor_iff x d (capPositiveOpenDomainHomeomorph x d q)
  change (capPositiveOpenNormalTube x d q).val∈sourceCapDivisor x d ↔
    capPositiveNormalFrame x d q.val.1 q.val.2=0 at h
  rw [h]
  constructor
  · intro hz
    apply (capPositiveNormalFrame_bijective x d q.val.1).1
    simpa only [map_zero] using hz
  · intro hz
    rw [hz,map_zero]

#print axioms capOpenNormalTube_isOpenEmbedding
#print axioms capPositiveOpenNormalHomeomorph
#print axioms capPositiveOpenNormalTube_divisor_iff
end KnotHolonomy.ContractRevision20261109.SourceActualCapOpenNormalTube
