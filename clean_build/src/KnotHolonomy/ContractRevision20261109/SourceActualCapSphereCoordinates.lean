import KnotHolonomy.ContractRevision20261109.SourceActualCapSphereFlow

/-!
Actual injective sphere/time coordinates and their explicit smooth ambient
return map, all generated from the same SOURCE cap.  The construction does
not assert an open image or cap-flow invariance before proving them.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSphereCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapSphereFlow

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by
  simp [E4,KnotHolonomy.Unknotting.SphereChart.E4]⟩

structure CapSphereFlowData (x : TargetSpectralPoint) (d : SourceWorkingDisk x) where
  field : E4 → E4
  flow : E4 → ℝ → E4
  width : ℝ
  field_smooth : ContDiff ℝ ∞ field
  field_compact : HasCompactSupport field
  width_pos : 0 < width
  smooth : ContDiff ℝ ∞ (fun p : E4 × ℝ => flow p.1 p.2)
  zero : ∀ y, flow y 0=y
  add : ∀ y t r, flow y (t+r)=flow (flow y t) r
  inverse : ∀ y t, flow (flow y t) (-t)=y
  ode : ∀ y t, HasDerivAt (flow y) (field (flow y t)) t
  time : ∀ y ∈ sphere (0 : E4) 1, ∀ t ∈ Ioo (-width) width,
    ballDefiner (flow y t)=t
  tangent : ∀ p : CapSurface x,
    field ((sourceCap x d).map p) ∈ (mvfderiv boundaryModel (sourceCap x d).map p).range

def actualCapSphereFlowData (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    CapSphereFlowData x d := by
  apply Classical.choice
  obtain ⟨X,Phi,e,hX,hcX,he,hs,hzero,hadd,hback,hode,htime,hTangent⟩ :=
    exists_actualCapUniformSphereFlow x d
  exact ⟨⟨X,Phi,e,hX,hcX,he,hs,hzero,hadd,hback,hode,htime,hTangent⟩⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev capFlow := (actualCapSphereFlowData x d).flow
abbrev capFlowWidth := (actualCapSphereFlowData x d).width

def capSphereTimeMap (p : S3 × ℝ) : E4 := capFlow x d p.1.val p.2
def capSphereTimeDomain : Set (S3 × ℝ) := {p | p.2 ∈ Ioo (-capFlowWidth x d) (capFlowWidth x d)}

theorem capSphereTimeDomain_isOpen : IsOpen (capSphereTimeDomain x d) :=
  isOpen_Ioo.preimage continuous_snd

theorem capSphereTimeMap_contMDiff :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4) ∞ (capSphereTimeMap x d) := by
  have hinc : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4 × ℝ) ∞
      (fun p : S3 × ℝ => ((p.1 : E4),p.2)) := by
    have hc : ContMDiff (𝓡 3) 𝓘(ℝ,E4) ∞ (Subtype.val : S3 → E4) :=
      fun z => contMDiff_coe_sphere z
    exact (hc.comp contMDiff_fst).prodMk_space contMDiff_snd
  exact (actualCapSphereFlowData x d).smooth.contMDiff.comp hinc

def capSphereReturn (y : E4) : E4 × ℝ :=
  (capFlow x d y (-ballDefiner y),ballDefiner y)

theorem capSphereReturn_contDiff : ContDiff ℝ ∞ (capSphereReturn x d) :=
  ((actualCapSphereFlowData x d).smooth.comp
    (contDiff_id.prodMk ballDefiner_contDiff.neg)).prodMk ballDefiner_contDiff

theorem capSphereTimeMap_time (p : S3 × ℝ) (hp : p ∈ capSphereTimeDomain x d) :
    ballDefiner (capSphereTimeMap x d p)=p.2 :=
  (actualCapSphereFlowData x d).time p.1.val p.1.property p.2 hp

theorem capSphereReturn_after_time (p : S3 × ℝ) (hp : p ∈ capSphereTimeDomain x d) :
    capSphereReturn x d (capSphereTimeMap x d p)=((p.1 : E4),p.2) := by
  apply Prod.ext
  · change capFlow x d (capSphereTimeMap x d p) (-ballDefiner (capSphereTimeMap x d p))=p.1.val
    rw [capSphereTimeMap_time x d p hp]
    exact (actualCapSphereFlowData x d).inverse p.1.val p.2
  · exact capSphereTimeMap_time x d p hp

theorem capSphereTimeMap_injOn : InjOn (capSphereTimeMap x d) (capSphereTimeDomain x d) := by
  intro p hp q hq he
  have hret := congrArg (capSphereReturn x d) he
  rw [capSphereReturn_after_time x d p hp,capSphereReturn_after_time x d q hq] at hret
  have hf : p.1=q.1 := Subtype.ext (congrArg (fun z : E4 × ℝ => z.1) hret)
  have ht : p.2=q.2 := congrArg (fun z : E4 × ℝ => z.2) hret
  exact Prod.ext hf ht

theorem capSphereTimeMap_isEmbedding :
    IsEmbedding (fun p : capSphereTimeDomain x d => capSphereTimeMap x d p.val) := by
  have hJ : IsEmbedding (fun p : capSphereTimeDomain x d => ((p.val.1 : E4),p.val.2)) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  apply IsEmbedding.of_comp ((capSphereTimeMap_contMDiff x d).continuous.comp continuous_subtype_val)
    (capSphereReturn_contDiff x d).continuous
  convert hJ using 1
  funext p
  exact capSphereReturn_after_time x d p.val p.property

/-- The same actual flow has the correct inside/outside direction of the original ball. -/
theorem capSphereTimeMap_norm_sq (p : S3 × ℝ) (hp : p ∈ capSphereTimeDomain x d) :
    ‖capSphereTimeMap x d p‖^2=1-p.2 := by
  have ht := capSphereTimeMap_time x d p hp
  rw [ballDefiner,real_inner_self_eq_norm_sq] at ht
  linarith

theorem capSphereTimeMap_closedBall_iff (p : S3 × ℝ) (hp : p ∈ capSphereTimeDomain x d) :
    capSphereTimeMap x d p ∈ closedBall (0 : E4) 1 ↔ 0≤p.2 := by
  rw [mem_closedBall_zero_iff]
  have hsq := capSphereTimeMap_norm_sq x d p hp
  have hn := norm_nonneg (capSphereTimeMap x d p)
  constructor <;> intro h <;> nlinarith

theorem capSphereTimeMap_boundary_iff (p : S3 × ℝ) (hp : p ∈ capSphereTimeDomain x d) :
    capSphereTimeMap x d p ∈ sphere (0 : E4) 1 ↔ p.2=0 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq := capSphereTimeMap_norm_sq x d p hp
  have hn := norm_nonneg (capSphereTimeMap x d p)
  constructor <;> intro h <;> nlinarith

#print axioms actualCapSphereFlowData
#print axioms capSphereTimeMap_isEmbedding
#print axioms capSphereTimeMap_closedBall_iff
end KnotHolonomy.ContractRevision20261109.SourceActualCapSphereCoordinates
