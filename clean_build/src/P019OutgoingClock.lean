import GP041075ActualQuotientChartV2
import P019ClockCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClock
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer

open SourceCapNativeTubeDiffeomorph SourceActualCapLocalNativeTube
open P019Clock
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- The actual original cap branched projection, regarded in its ordinary physical tube. -/
def projectionInTube (p : CapSurface x) (a : CapFullChartDomain x d p) :
    capSmoothLocalTubeImage x d p :=
  ⟨capBranchedProjection x d n (capFullChartMap x d n p a), by
    change _ ∈ Set.range (capLocalNativeTube x d p)
    exact ⟨capFullLocalProductCover x d n p a, (capBranchedProjection_chart x d n p a).symm⟩⟩

/-- The original ordinary tube inverse supplies the physical normal coordinate. -/
def physicalClock (p : CapSurface x) (y : capSmoothLocalTubeImage x d p) : ℂ :=
  normalComplexCLM ((capSmoothLocalTubeHomeomorph x d p).symm y).2.val

theorem projectionInTube_eq (p : CapSurface x) (a : CapFullChartDomain x d p) :
    projectionInTube x d n p a =
      capSmoothLocalTubeHomeomorph x d p (capFullLocalProductCover x d n p a) := by
  apply Subtype.ext
  exact capBranchedProjection_chart x d n p a

theorem original_cap_projection_clock (p : CapSurface x) (a : CapFullChartDomain x d p) :
    physicalClock x d p (projectionInTube x d n p a) =
      nativeComplexCover n (normalComplexCLM a.2.val) := by
  rw [projectionInTube_eq]
  simp only [physicalClock, Homeomorph.symm_apply_apply]
  change normalComplexCLM (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n a.2.val) = _
  change normalComplexCLM (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n a.2.val) = normalComplexCLM (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm a.2.val)))
  rw [LinearIsometryEquiv.apply_symm_apply]

set_option maxHeartbeats 1200000 in
/-- Local ordinary cap readouts agree because they use the same original global tube inverse. -/
theorem physicalClock_same (p q : CapSurface x)
    (y : capSmoothLocalTubeImage x d p) (y' : capSmoothLocalTubeImage x d q)
    (hy : y.val = y'.val) :
    physicalClock x d p y = physicalClock x d q y' := by
  have he : capLocalTubeToGlobalImage x d p y = capLocalTubeToGlobalImage x d q y' :=
    Subtype.ext hy
  have hp := capSmoothLocalTube_inverse_value x d p y
  have hq := capSmoothLocalTube_inverse_value x d q y'
  rw [he] at hp
  have hv : ((capSmoothLocalTubeHomeomorph x d p).symm y).2.val =
      ((capSmoothLocalTubeHomeomorph x d q).symm y').2.val :=
    congrArg Prod.snd (hp.trans hq.symm)
  unfold physicalClock
  exact congrArg normalComplexCLM hv

/-- A literal positive-radius circle inside the original full cap chart. -/
def circleParameter (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) (z : Circle) :
    CapFullChartDomain x d p :=
  (b, ⟨Complex.orthonormalBasisOneI.repr (r • (z : ℂ)), by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map,
      norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    exact hR⟩)

theorem circleParameter_normal (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) (z : Circle) :
    normalComplexCLM (circleParameter x d p b r hr hR z).2.val = r • (z : ℂ) := by
  change Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr _) = _
  exact LinearIsometryEquiv.symm_apply_apply _ _

/-- The physical cap clock of the original projection keeps the positive radius
and makes exactly n positive native turns. -/
theorem original_cap_projection_circle (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) (z : Circle) :
    physicalClock x d p (projectionInTube x d n p (circleParameter x d p b r hr hR z)) =
      r • (nativeCircleMap n z : ℂ) := by
  rw [original_cap_projection_clock, circleParameter_normal]
  exact native_positive_radius_circle n r hr z

theorem original_cap_projection_radius (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) (z : Circle) :
    ‖physicalClock x d p (projectionInTube x d n p (circleParameter x d p b r hr hR z))‖ = r := by
  rw [original_cap_projection_circle, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, abs_of_pos hr]

theorem original_cap_projection_angle (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) (theta : ℝ) :
    physicalClock x d p
      (projectionInTube x d n p (circleParameter x d p b r hr hR (Circle.exp theta))) =
      r • (Circle.exp ((n : ℝ) * theta) : ℂ) := by
  rw [original_cap_projection_clock, circleParameter_normal]
  exact native_angle n r hr theta

/-- The circle map read from the actual cap projection, normalized only by the
same strictly positive radius. -/
def originalCapCircleMap (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) : C(Circle, Circle) where
  toFun z := ⟨r⁻¹ • physicalClock x d p
    (projectionInTube x d n p (circleParameter x d p b r hr hR z)), by
      rw [original_cap_projection_circle, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      exact (nativeCircleMap n z).property⟩
  continuous_toFun := by
    have he : (fun z : Circle => (⟨r⁻¹ • physicalClock x d p
      (projectionInTube x d n p (circleParameter x d p b r hr hR z)), by
        rw [original_cap_projection_circle, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        exact (nativeCircleMap n z).property⟩ : Circle)) = nativeCircleMap n := by
      funext z
      apply Subtype.ext
      change r⁻¹ • physicalClock x d p
        (projectionInTube x d n p (circleParameter x d p b r hr hR z)) = _
      rw [original_cap_projection_circle, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [he]
    exact (nativeCircleMap n).continuous

theorem originalCapCircleMap_eq (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) :
    originalCapCircleMap x d n p b r hr hR = nativeCircleMap n := by
  ext z
  change r⁻¹ • physicalClock x d p
    (projectionInTube x d n p (circleParameter x d p b r hr hR z)) = _
  rw [original_cap_projection_circle, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem originalCapCircleMap_one (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) :
    originalCapCircleMap x d n p b r hr hR 1 = 1 := by
  rw [originalCapCircleMap_eq]
  exact nativeCircleMap_one n

def originalCapCirclePi1 (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) :
    FundamentalGroup Circle 1 →* FundamentalGroup Circle 1 :=
  FundamentalGroup.mapOfEq (originalCapCircleMap x d n p b r hr hR)
    (originalCapCircleMap_one x d n p b r hr hR)

/-- Degree of the actual, positive-radius outgoing cap projection. -/
theorem original_cap_circle_degree (p : CapSurface x) (b : capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) :
    KnotHolonomy.Topology.CircleFundamentalGroup.circlePi1EquivInt
      (originalCapCirclePi1 x d n p b r hr hR
        KnotHolonomy.Topology.CircleFundamentalGroup.positiveClass) =
      Multiplicative.ofAdd (n : ℤ) := by
  have he : originalCapCirclePi1 x d n p b r hr hR = nativeCirclePi1 n := by
    unfold originalCapCirclePi1 nativeCirclePi1
    congr 1
    exact originalCapCircleMap_eq x d n p b r hr hR
  rw [he]
  exact nativeCircle_degree n

#print axioms original_cap_projection_clock
#print axioms original_cap_projection_radius
#print axioms original_cap_projection_angle
#print axioms original_cap_circle_degree
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClock
