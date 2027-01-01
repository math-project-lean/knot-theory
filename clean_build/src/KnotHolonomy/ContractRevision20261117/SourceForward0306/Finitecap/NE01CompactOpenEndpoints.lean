import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01CompactOpenResidence
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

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

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance : CompactSpace X := (actualGP02 x d n S).compact
local instance : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)











open GC03 GC04 Filter
open scoped Topology

private theorem ne01_trimmedTime_scaled {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Ioo (-(3/2:ℝ)) (3/2:ℝ)) : (T/2)*t ∈ Icc (-T) T := by
  have h0 : 0 ≤ T/2 := (half_pos hT).le
  have h1 : (-2:ℝ) ≤ t := by linarith [ht.1]
  have h2 : t ≤ (2:ℝ) := by linarith [ht.2]
  constructor
  · calc
      -T = (T/2)*(-2) := by ring
      _ ≤ (T/2)*t := mul_le_mul_of_nonneg_left h1 h0
  · calc
      (T/2)*t ≤ (T/2)*2 := mul_le_mul_of_nonneg_left h2 h0
      _ = T := by ring


/-- The original normalized endpoints are equal throughout one actual open
Sigma neighborhood, for one fixed compact pair of native local flows and
one common positive radius in the raw first physical frame. -/
theorem actualNormalExpPositiveFrameCompactOpenEndpoints
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y₀ : Sigma)
    (hi₀ : y₀ ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj₀ : y₀ ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    let C := positiveFrameCover x d n S hn D7 P
    let e := actualNormalExpChartEncoding
    let a : X := i.1.val
    let b : X := j.1.val
    let p (k : C.Index) (y : Sigma) := actualNormalExpChartBase x d n S hn D7 P k y
    let L (k : C.Index) (y : Sigma) := actualNormalExpChartVelocity x d n S hn D7 P g D5 k y
    let U := actualNormalExpNativeChartTarget x d n S a
    let U' := actualNormalExpNativeChartTarget x d n S b
    let F := actualNormalExpOverlapChange x d n S a b
    ∃ E : ActualNormalExpCompactOverlap x d n S a b (p i y₀),
      let K := Metric.closedBall (p i y₀) E.width
      let K' := F '' K
      let A := actualNormalExpChosenDataOn x d n S g a K (isCompact_closedBall (p i y₀) E.width)
        (fun _q hq => (E.sourceOverlap hq).1)
      let B := actualNormalExpChosenDataOn x d n S g b K' E.compactTarget
        (fun _q hq => (E.targetOverlap hq).1)
      ∃ (N : Set Sigma) (ε : ℝ), IsOpen N ∧ y₀ ∈ N ∧ 0 < ε ∧
        N ⊆ C.source i ∩ C.source j ∩ (p i) ⁻¹' Metric.ball (p i y₀) E.width ∧
        ∀ y ∈ N, ∀ w : V2, ‖w‖ < ε →
          (extChartAt (M := X) I4 a).symm (e (normalizedExp A (p i y) (A.time/2) (L i y w))) =
            (extChartAt (M := X) I4 b).symm
              (e (normalizedExp B (p j y) (B.time/2) (L j y (C.frame j y ((C.frame i y).symm w))))) := by
  intro C e a b p L U U' F
  obtain ⟨E,N,ε,hN,hy₀,hε,hsub,stay⟩ := actualNormalExpPositiveFrameCompactOpenResidence
    x d n S hn D7 P g D5 i j y₀ hi₀ hj₀
  let K := Metric.closedBall (p i y₀) E.width
  let K' := F '' K
  let A := actualNormalExpChosenDataOn x d n S g a K (isCompact_closedBall (p i y₀) E.width)
    (fun _q hq => (E.sourceOverlap hq).1)
  let B := actualNormalExpChosenDataOn x d n S g b K' E.compactTarget
    (fun _q hq => (E.targetOverlap hq).1)
  refine ⟨E,N,ε,hN,hy₀,hε,hsub,?_⟩
  intro y hy w hw
  have hi : y ∈ C.source i := (hsub hy).1.1
  have hj : y ∈ C.source j := (hsub hy).1.2
  let pa := p i y
  let pb := p j y
  let La := L i y
  let Lb := L j y
  let v := (C.frame i y).symm w
  let wa := La w
  let wb := Lb (C.frame j y v)
  let za := (pa,(A.time/2)⁻¹ • wa)
  let zb := (pb,(B.time/2)⁻¹ • wb)
  let YA := reparam (A.time/2) (A.flow za)
  let YB := reparam (B.time/2) (B.flow zb)
  obtain ⟨hz,hwz,hstay,_⟩ := stay y hy w hw
  have hza : za ∈ Metric.thickening A.radius (phaseZero K) := hz
  have hzb : zb ∈ Metric.thickening B.radius (phaseZero K') := hwz
  have hA : YA 0 = (pa,wa) := by
    have hT : A.time/2 ≠ 0 := (half_pos A.time_pos).ne'
    unfold YA reparam
    rw [mul_zero,A.initial za hza]
    change (pa,(A.time/2) • ((A.time/2)⁻¹ • wa)) = (pa,wa)
    rw [smul_smul,mul_inv_cancel₀ hT,one_smul]
  have hB : YB 0 = (pb,wb) := by
    have hT : B.time/2 ≠ 0 := (half_pos B.time_pos).ne'
    unfold YB reparam
    rw [mul_zero,B.initial zb hzb]
    change (pb,(B.time/2) • ((B.time/2)⁻¹ • wb)) = (pb,wb)
    rw [smul_smul,mul_inv_cancel₀ hT,one_smul]
  have h0 : tangentChange F (YA 0) = YB 0 := by
    rw [hA,hB]
    have hp := actualNormalExpOverlapInitialPhase x d n S hn D7 P g D5 i j y hi hj v
    change tangentChange F (pa,La (C.frame i y v)) = (pb,wb) at hp
    have eqw : C.frame i y v = w := (C.frame i y).apply_symm_apply w
    rw [eqw] at hp
    exact hp
  let J := Ioo (-(3/2:ℝ)) (3/2:ℝ)
  have hJ : J ⊆ actualNormalExpResidenceTimes := fun t ht => ⟨ht.1.le,ht.2.le⟩
  have t0 : (0:ℝ) ∈ J := by norm_num [J]
  have t1 : (1:ℝ) ∈ J := by norm_num [J]
  have stayA (t : ℝ) (ht : t ∈ J) :
      (YA t).1 ∈ actualNormalExpResidenceDomain x d n S a b U' :=
    hstay t (hJ ht)
  have same : EqOn (fun t => tangentChange F (YA t)) YB J :=
    B.unique_in_chart t0 _ _ h0
      (fun t ht => (stayA t ht).2)
      (fun t ht => tangent_change_ode
        (actualNormalExpMetricOverlap x d n S g a b (YA t).1 (stayA t ht).1)
        (reparam_equation _ _ _ _ (A.equation za hza _ (ne01_trimmedTime_scaled A.time_pos ht))))
      (fun t ht => reparam_equation _ _ _ _ (B.equation zb hzb _ (ne01_trimmedTime_scaled B.time_pos ht)))
  have hEq := congrArg Prod.fst (same t1)
  have hEA : (YA 1).1 = normalizedExp A pa (A.time/2) wa := by
    simp [YA,reparam,normalizedExp,za]
  have hEB : (YB 1).1 = normalizedExp B pb (B.time/2) wb := by
    simp [YB,reparam,normalizedExp,zb]
  change F (YA 1).1 = (YB 1).1 at hEq
  change (extChartAt (M := X) I4 a).symm (e (normalizedExp A pa (A.time/2) wa)) =
    (extChartAt (M := X) I4 b).symm (e (normalizedExp B pb (B.time/2) wb))
  rw [←hEA,←hEB]
  let α := extChartAt (M := X) I4 a
  let β := extChartAt (M := X) I4 b
  have hb : α.symm (e (YA 1).1) ∈ β.source := (stayA 1 t1).1.2
  calc
    α.symm (e (YA 1).1) = β.symm (β (α.symm (e (YA 1).1))) := (β.left_inv hb).symm
    _ = β.symm (e (F (YA 1).1)) := by
      change β.symm (β (α.symm (e (YA 1).1))) =
        β.symm (e (e.symm (β (α.symm (e (YA 1).1)))))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    _ = β.symm (e (YB 1).1) := by rw [hEq]


#print axioms actualNormalExpPositiveFrameCompactOpenEndpoints
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
