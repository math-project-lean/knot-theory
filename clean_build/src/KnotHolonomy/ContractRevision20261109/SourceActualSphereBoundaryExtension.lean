import KnotHolonomy.ContractRevision20261109.SourceActualCapIntrinsicCollar
import KnotHolonomy.ContractRevision20261109.SourceActualCapRadialCurtain

/-!
The SAME source sphere surface has an actual smooth two-sided extension of
its boundary collar: normalize the already constructed full ambient cap
flow. Positive time is exactly the existing intrinsic collar of the same
surface. Negative time is a generated extension, not an assumed exterior
collar. An embedding/open neighborhood of this extension is still proved
separately; smoothness alone is not used as that supplier.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualSphereBoundaryExtension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapSphereCoordinates
open SourceActualCapBoundaryTube SourceActualCapBoundaryNormal
open SourceActualCapIntrinsicCollar SourceActualCapRadialCurtain

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev SphereBoundaryTimeModel := (𝓡 1).prod 𝓘(ℝ,ℝ)

def sphereBoundaryExtensionWidth : ℝ := min (capCollarWidth x d) (1/4)

theorem sphereBoundaryExtensionWidth_pos : 0<sphereBoundaryExtensionWidth x d :=
  lt_min (capCollarWidth_pos x d) (by norm_num)

theorem sphereBoundaryExtensionWidth_le :
    sphereBoundaryExtensionWidth x d≤capCollarWidth x d := min_le_left _ _

def sphereBoundaryExtensionDomain : Set (Circle × ℝ) :=
  {q | q.2∈Ioo (-sphereBoundaryExtensionWidth x d) (sphereBoundaryExtensionWidth x d)}

theorem sphereBoundaryExtensionDomain_isOpen : IsOpen (sphereBoundaryExtensionDomain x d) :=
  isOpen_Ioo.preimage continuous_snd

theorem sphereBoundaryExtensionDomain_zero (k : Circle) :
    (k,0)∈sphereBoundaryExtensionDomain x d := by
  exact ⟨neg_neg_of_pos (sphereBoundaryExtensionWidth_pos x d),
    sphereBoundaryExtensionWidth_pos x d⟩

def sphereBoundaryAmbientExtension (q : Circle × ℝ) : E4 :=
  capBoundaryTube x d ((q.1,0),q.2)

theorem sphereBoundaryAmbientExtension_smooth :
    ContMDiff SphereBoundaryTimeModel 𝓘(ℝ,E4) ∞ (sphereBoundaryAmbientExtension x d) :=
  (capBoundaryTube_global_smooth x d).comp
    ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)

theorem sphereBoundaryAmbientExtension_flow (q : Circle × ℝ) :
    sphereBoundaryAmbientExtension x d q=capFlow x d (d.representative q.1).val q.2 :=
  capBoundaryTube_axis_value x d q.1 q.2

theorem sphereBoundaryAmbientExtension_norm_sq (q : Circle × ℝ)
    (hq : q∈sphereBoundaryExtensionDomain x d) :
    ‖sphereBoundaryAmbientExtension x d q‖^2=1-q.2 := by
  have hw : sphereBoundaryExtensionWidth x d<capFlowWidth x d :=
    lt_of_le_of_lt (sphereBoundaryExtensionWidth_le x d) (capCollarWidth_lt_flowWidth x d)
  have ht : q.2∈Ioo (-capFlowWidth x d) (capFlowWidth x d) :=
    ⟨lt_trans (neg_lt_neg hw) hq.1,lt_trans hq.2 hw⟩
  simpa only [sphereBoundaryAmbientExtension_flow,capSphereTimeMap] using
    capSphereTimeMap_norm_sq x d (d.representative q.1,q.2) ht

theorem sphereBoundaryAmbientExtension_ne_zero (q : Circle × ℝ)
    (hq : q∈sphereBoundaryExtensionDomain x d) : sphereBoundaryAmbientExtension x d q≠0 := by
  have ht : q.2<1/4 := lt_of_lt_of_le hq.2 (min_le_right _ _)
  intro hz
  have hs := sphereBoundaryAmbientExtension_norm_sq x d q hq
  rw [hz,norm_zero,zero_pow (by decide : (2 : ℕ)≠0)] at hs
  linarith

def sphereBoundaryExtension (q : Circle × ℝ) : S3 :=
  SeifertRadialPushIn.unitDirection (sphereBoundaryAmbientExtension x d q)

theorem sphereBoundaryExtension_smooth :
    ContMDiffOn SphereBoundaryTimeModel (𝓡 3) ∞ (sphereBoundaryExtension x d)
      (sphereBoundaryExtensionDomain x d) := by
  intro q hq
  exact ((SeifertRadialPushIn.unitDirection_contMDiffAt
    (sphereBoundaryAmbientExtension_ne_zero x d q hq)).comp q
      (sphereBoundaryAmbientExtension_smooth x d).contMDiffAt).contMDiffWithinAt

theorem sphereBoundaryExtension_smoothAt (k : Circle) :
    ContMDiffAt SphereBoundaryTimeModel (𝓡 3) ∞ (sphereBoundaryExtension x d) (k,0) :=
  (sphereBoundaryExtension_smooth x d).contMDiffAt
    ((sphereBoundaryExtensionDomain_isOpen x d).mem_nhds
      (sphereBoundaryExtensionDomain_zero x d k))

@[simp] theorem sphereBoundaryExtension_zero (k : Circle) :
    sphereBoundaryExtension x d (k,0)=d.representative k := by
  unfold sphereBoundaryExtension sphereBoundaryAmbientExtension
  rw [capBoundaryTube_time_zero,KnotTubeMap.tubeMap_zero]
  simpa only [one_smul] using
    SeifertRadialPushIn.unitDirection_smul_sphere 1 (by norm_num) (d.representative k)

theorem unitDirection_sourceCap (p : CapSurface x) :
    SeifertRadialPushIn.unitDirection ((sourceCap x d).map p)=sourceCapSphereEmbedding x d p := by
  rw [(sourceCap x d).formula]
  exact SeifertRadialPushIn.unitDirection_smul_sphere (capRadialScale x d p)
    (capRadialScale_pos x d p) (sourceCapSphereEmbedding x d p)

/-- Exact readback on the whole old positive intrinsic collar, not merely a germ. -/
theorem sphereBoundaryExtension_positive (q : CapCollarSource x d) :
    sphereBoundaryExtension x d (q.1,q.2.val)=
      sourceCapSphereEmbedding x d (capCollarParameter x d q) := by
  change SeifertRadialPushIn.unitDirection (capCollarAmbient x d q)=_
  rw [←capCollarParameter_value,unitDirection_sourceCap]

theorem sphereBoundaryExtension_positive_injective :
    Injective (fun q : CapCollarSource x d=>sphereBoundaryExtension x d (q.1,q.2.val)) := by
  intro q r h
  apply capCollarParameter_injective x d
  apply (sourceCapSphereEmbedding x d).isEmbedding.injective
  simpa only [sphereBoundaryExtension_positive] using h

/-- The exterior extension uses the same actual flow and retains its exact radius. -/
theorem sphereBoundaryExtension_radius_readback (q : Circle × ℝ)
    (hq : q∈sphereBoundaryExtensionDomain x d) :
    ‖sphereBoundaryAmbientExtension x d q‖•(sphereBoundaryExtension x d q : E4)=
      capFlow x d (d.representative q.1).val q.2 := by
  rw [←sphereBoundaryAmbientExtension_flow]
  exact SeifertRadialPushIn.norm_smul_unitDirection
    (sphereBoundaryAmbientExtension_ne_zero x d q hq)

#print axioms sphereBoundaryExtension_smooth
#print axioms sphereBoundaryExtension_positive
#print axioms sphereBoundaryExtension_positive_injective
end KnotHolonomy.ContractRevision20261109.SourceActualSphereBoundaryExtension
