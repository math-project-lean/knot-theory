import P053IncomingOrdinaryConnectionChange
import P053SmoothLocalInverse

/-! Actual regular product coordinate inverses. The original metric pullback
forces the actual derivative to be injective. The fixed inverse function
theorem constructs a smooth inverse whose target is the original ordinary
native chart domain. No analytic inverse hypothesis is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace P053.IncomingOrdinaryLocalInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02 Geometry.GG41Original Geometry.GG41Product
open P037OriginalProduct P037ActualNative
open P053.IncomingOrdinaryConnectionChange
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

include hn hS in
theorem derivative_injective (ia : IncomingChartIndex × ℝ)
    (b : Complement S.completion) (z : NativeE 4)
    (hz : z ∈ localDomain x d n S ia b) :
    Function.Injective (fderiv ℝ (coordinateChange x d n S ia b) z) := by
  intro v w he
  apply sub_eq_zero.mp
  by_contra hne
  have hzero : fderiv ℝ (coordinateChange x d n S ia b) z (v-w) = 0 := by
    rw [map_sub,he,sub_self]
  have hp := (P037CylinderMetric.incomingCylinder x d n hn S hS).positive ia z hz.1.1 (v-w) hne
  have hm := metric x d n hn S hS ia b z hz (v-w) (v-w)
  simp only [hzero,map_zero] at hm
  linarith

def localInverse (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b) :
    PartialDiffeomorph 𝓘(ℝ,NativeE 4) 𝓘(ℝ,NativeE 4) (NativeE 4) (NativeE 4) ∞ :=
  SmoothLocalInverse.diffeomorph (localDomain x d n S ia b)
    (localDomain_open x d n S ia b) (coordinateChange x d n S ia b)
    (coordinateChange_smooth x d n S ia b)
    (derivative_injective x d n hn S hS ia b) z hz

theorem localInverse_apply (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b) (y : NativeE 4) :
    localInverse x d n hn S hS ia b z hz y = coordinateChange x d n S ia b y := rfl

theorem localInverse_center (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b) :
    z ∈ (localInverse x d n hn S hS ia b z hz).source :=
  SmoothLocalInverse.diffeomorph_center (localDomain x d n S ia b)
    (localDomain_open x d n S ia b) (coordinateChange x d n S ia b)
    (coordinateChange_smooth x d n S ia b)
    (derivative_injective x d n hn S hS ia b) z hz

theorem localInverse_source (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b) :
    (localInverse x d n hn S hS ia b z hz).source ⊆ localDomain x d n S ia b :=
  SmoothLocalInverse.diffeomorph_source (localDomain x d n S ia b)
    (localDomain_open x d n S ia b) (coordinateChange x d n S ia b)
    (coordinateChange_smooth x d n S ia b)
    (derivative_injective x d n hn S hS ia b) z hz

theorem localInverse_target (ia : IncomingChartIndex × ℝ) (b : Complement S.completion)
    (z : NativeE 4) (hz : z ∈ localDomain x d n S ia b) :
    (localInverse x d n hn S hS ia b z hz).target ⊆ originalRegularDomain S b :=
  SmoothLocalInverse.diffeomorph_target (localDomain x d n S ia b)
    (localDomain_open x d n S ia b) (coordinateChange x d n S ia b)
    (coordinateChange_smooth x d n S ia b)
    (derivative_injective x d n hn S hS ia b) z hz (originalRegularDomain S b)
    (fun y hy => coordinateChange_mem x d n S ia b y hy)

#print axioms derivative_injective
#print axioms localInverse
#print axioms localInverse_center
#print axioms localInverse_target
end P053.IncomingOrdinaryLocalInverse
