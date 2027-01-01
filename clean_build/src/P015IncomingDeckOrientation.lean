import P015IncomingOrdinaryMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open SourceOriginalAxisAmbientOrientation
open GG01 GP01

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩

/-- The original linear native normal rotation, restricted to the upstairs sphere. -/
def incomingNativeSphereRotation (c : Circle) : UnitS3 ≃ₜ UnitS3 where
  toFun y := ⟨incomingMetricRotationIsometry c y.val,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp y.property⟩
  invFun y := ⟨(incomingMetricRotationIsometry c).symm y.val,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp y.property⟩
  left_inv y := Subtype.ext ((incomingMetricRotationIsometry c).symm_apply_apply y.val)
  right_inv y := Subtype.ext ((incomingMetricRotationIsometry c).apply_symm_apply y.val)
  continuous_toFun := ((incomingMetricRotationIsometry c).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((incomingMetricRotationIsometry c).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem incomingNativeSphereRotation_smooth (c : Circle) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (incomingNativeSphereRotation c) := by
  have h : ContMDiff (𝓡 3) (𝓡 4) ∞
      (fun y : UnitS3 => incomingMetricRotationIsometry c y.val) :=
    (incomingMetricRotationIsometry c).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere
  exact h.codRestrict_sphere (fun y => (incomingNativeSphereRotation c y).property)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def incomingNativeProductRotation (c : Circle) (p : IncomingNativeProduct x d) : IncomingNativeProduct x d :=
  (incomingNativeSphereRotation c p.1,p.2)

theorem incomingNativeProductRotation_smooth (c : Circle) :
    ContMDiff SphereTimeModel SphereTimeModel ∞ (incomingNativeProductRotation x d c) :=
  (incomingNativeSphereRotation_smooth c).prodMap contMDiff_id

theorem incomingNativeProductRotation_sameClock (c : Circle) (p : IncomingNativeProduct x d) :
    (incomingNativeProductRotation x d c p).2 = p.2 := rfl

theorem incomingNativeProductRotation_cap (c : Circle) (p : IncomingNativeProduct x d) :
    incomingAttachmentCapPoint x d (incomingNativeProductRotation x d c p) =
      incomingMetricBallRotation c (incomingAttachmentCapPoint x d p) := by
  apply Subtype.ext
  rw [incomingProductCap_value]
  change incomingProductRadius x d p.2 • incomingMetricRotationIsometry c p.1.val =
    incomingMetricRotationIsometry c (incomingAttachmentCapPoint x d p).val
  rw [incomingProductCap_value,map_smul]

theorem incomingProductToSeam_positiveDeck_lift (n : ℕ) (p : IncomingNativeProduct x d) :
    incoming773LiftPoint x d n
      (incomingProductToSeam x d n (incomingNativeProductRotation x d (deckCircle n 1) p)) =
      incomingMetricDeck n 1 (incoming773LiftPoint x d n (incomingProductToSeam x d n p)) := by
  rw [incomingProductToSeam_lift,incomingProductToSeam_lift]
  exact incomingNativeProductRotation_cap x d (deckCircle n 1) p

theorem incomingNativeProductRotation_projection (n : ℕ) (hn : 0<n)
    (p : IncomingNativeProduct x d) :
    (incomingNativeSphereMap n (incomingNativeProductRotation x d (deckCircle n 1) p).1,
      (incomingNativeProductRotation x d (deckCircle n 1) p).2) =
      (incomingNativeSphereMap n p.1,p.2) := by
  apply (incomingAttachmentCapPoint_isOpenEmbedding x d).injective
  have h := incomingMetricDeck_cover n hn 1 (incomingAttachmentCapPoint x d p)
  change incomingNativeBallMap n (incomingMetricBallRotation (deckCircle n 1)
    (incomingAttachmentCapPoint x d p)) = incomingNativeBallMap n (incomingAttachmentCapPoint x d p) at h
  rw [←incomingNativeProductRotation_cap x d (deckCircle n 1) p] at h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  change incomingNativeCover n
    (incomingAttachmentCapPoint x d (incomingNativeProductRotation x d (deckCircle n 1) p)).val =
      incomingNativeCover n (incomingAttachmentCapPoint x d p).val at hh
  rw [incomingProductCap_projection,incomingProductCap_projection] at hh
  exact hh

/-- Raw retained time is exactly 2+s under the original attachment shift. -/
theorem incomingNativeProduct_rawClock (p : IncomingNativeProduct x d) :
    (capAttachmentShift x d p.2).val = 2+p.2.val := rfl

theorem incomingNativeProduct_rawClock_derivative (s : capAttachmentTimeOpen x d) (v : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (capAttachmentShift x d) s v = v :=
  actualAttachmentShift_mfderiv x d s v

/-- The exact incoming time-first orientation sign of the original radial map, including the axis. -/
theorem incomingNativeProduct_cap_orientation (p : IncomingNativeProduct x d)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hv : 0 < physicalFourVolume (Fin.cons p.1.val (fun i => sphereAmbientTangent p.1 (v i)))) :
    physicalFourVolume (fun i => mvfderiv SphereTimeModel
      (fun z : IncomingNativeProduct x d => (incomingAttachmentCapPoint x d z).val)
      p (originalSphereTimeFrame v i)) < 0 :=
  actualIncomingOrdinary_radial_frame_negative (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p v hv

#print axioms incomingProductToSeam_positiveDeck_lift
#print axioms incomingNativeProductRotation_projection
#print axioms incomingNativeProduct_cap_orientation

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
