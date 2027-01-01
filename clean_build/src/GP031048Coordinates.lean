import GP031047Audit
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "I4" => 𝓘(ℝ,V4)
local notation "I2" => 𝓡 2

local notation "V2" => EuclideanSpace ℝ (Fin 2)
def physicalPlaneIn : V2 →L[ℝ] V4 := LinearMap.toContinuousLinearMap
  { toFun := fun z => WithLp.toLp 2 ![z 0,z 1,0,0]
    map_add' := fun u v => by ext i; fin_cases i <;> simp
    map_smul' := fun c u => by ext i; fin_cases i <;> simp }
def physicalPlaneOut : V4 →L[ℝ] V2 := LinearMap.toContinuousLinearMap
  { toFun := fun z => WithLp.toLp 2 ![z 0,z 1]
    map_add' := fun u v => by ext i; fin_cases i <;> simp
    map_smul' := fun c u => by ext i; fin_cases i <;> simp }
theorem physicalPlaneOut_in (z : V2) : physicalPlaneOut (physicalPlaneIn z) = z := by
  ext i; fin_cases i <;> rfl
theorem physicalPlaneIn_out (z : V4) (h2 : z 2 = 0) (h3 : z 3 = 0) :
    physicalPlaneIn (physicalPlaneOut z) = z := by
  ext i; fin_cases i
  · rfl
  · rfl
  · exact h2.symm
  · exact h3.symm
theorem physicalPlaneIn_norm (z : V2) : ‖physicalPlaneIn z‖ = ‖z‖ := by
  have sq : ‖physicalPlaneIn z‖^2 = ‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp [physicalPlaneIn,Fin.sum_univ_succ]
  nlinarith [norm_nonneg (physicalPlaneIn z),norm_nonneg z]
def physicalIncomingDisk : TopologicalSpace.Opens V2 := ⟨Metric.ball (0 : V2) 1,Metric.isOpen_ball⟩
def incomingPlaneDiskHomeomorph : physicalIncomingDisk ≃ₜ incomingCapDivisor where
  toFun v := ⟨⟨physicalPlaneIn v.val,by
    change dist (physicalPlaneIn v.val) 0 < 1
    simpa [dist_zero_right,physicalPlaneIn_norm] using (show dist v.val 0 < 1 from v.property)⟩,rfl,rfl⟩
  invFun q := ⟨physicalPlaneOut q.val.val,by
    change dist (physicalPlaneOut q.val.val) 0 < 1
    rw [dist_zero_right,←physicalPlaneIn_norm,physicalPlaneIn_out _ q.property.1 q.property.2]
    simpa [dist_zero_right] using (show dist q.val.val 0 < 1 from q.val.property)⟩
  left_inv v := Subtype.ext (physicalPlaneOut_in v.val)
  right_inv q := Subtype.ext (Subtype.ext (physicalPlaneIn_out _ q.property.1 q.property.2))
  continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact physicalPlaneIn.continuous.comp continuous_subtype_val
  continuous_invFun := by apply Continuous.subtype_mk; exact physicalPlaneOut.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
#print axioms physicalPlaneIn_norm
#print axioms incomingPlaneDiskHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
