import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01MetricOverlapCert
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

/-- A closed signed interval strictly inside the validity interval of the
half-time parametrization, containing both time zero and unit endpoint. -/
def actualNormalExpResidenceTimes : Set ℝ := Icc (-(3/2 : ℝ)) (3/2 : ℝ)

private theorem ne01_signedTimeInside {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ actualNormalExpResidenceTimes) : (T/2)*t ∈ Ioo (-T) T := by
  have h0 : 0 < T/2 := half_pos hT
  have ht1 : (-2:ℝ) < t := by linarith [ht.1]
  have ht2 : t < (2:ℝ) := by linarith [ht.2]
  constructor
  · calc
      -T = (T/2)*(-2) := by ring
      _ < (T/2)*t := mul_lt_mul_of_pos_left ht1 h0
  · calc
      (T/2)*t < (T/2)*2 := mul_lt_mul_of_pos_left ht2 h0
      _ = T := by ring

/-- This is the actual chosen GC03 flow, not merely its endpoint. -/
private theorem ne01_actualFlow_stationary {h : MetricCoeff 4} {K I O : Set (Coord 4)}
    (D : GC03Data h K I O) (p : Coord 4) (hp : p ∈ K) (hpO : p ∈ O)
    (t : ℝ) (ht : t ∈ Ioo (-D.time) D.time) : D.flow (p,0) t = (p,0) := by
  have hphase : (p, (0 : Coord 4)) ∈ phaseZero K := ⟨p,hp,rfl⟩
  have hz : (p, (0 : Coord 4)) ∈ Metric.thickening D.radius (phaseZero K) :=
    Metric.self_subset_thickening D.radius_pos _ hphase
  have ht0 : (0:ℝ) ∈ Ioo (-D.time) D.time := ⟨neg_lt_zero.mpr D.time_pos,D.time_pos⟩
  have heq : EqOn (fun _ : ℝ => (p, (0 : Coord 4))) (D.flow (p,0)) (Ioo (-D.time) D.time) :=
    D.unique_in_chart ht0 _ _
      (D.initial _ hz).symm
      (fun _ _ => hpO)
      (fun s _ => by
        have h0 : HasDerivAt (fun _ : ℝ => (p, (0 : Coord 4))) (0 : Phase 4) s :=
          hasDerivAt_const s (p, (0 : Coord 4))
        have hs : spray h (p, (0 : Coord 4)) = (0 : Phase 4) := spray_zero h p
        exact hs.symm ▸ h0)
      (fun s hs => D.equation _ hz s ⟨hs.1.le,hs.2.le⟩)
  exact (heq ht).symm

private theorem ne01_smallChosenTrajectory
    {h : MetricCoeff 4} {K I O : Set (Coord 4)}
    (D : GC03Data h K I O) (A : GC04Data D)
    (p : Coord 4) (hp : p ∈ K) (hpO : p ∈ O)
    (L : V2 →L[ℝ] Coord 4) (U : Set (Coord 4)) (hU : IsOpen U) (hpU : p ∈ U) :
    let z := fun w : V2 => (p,(D.time/2)⁻¹ • L w)
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : V2, ‖w‖ < δ →
      z w ∈ Metric.thickening D.radius (phaseZero K) ∧
        ∀ t ∈ actualNormalExpResidenceTimes, (reparam (D.time/2) (D.flow (z w)) t).1 ∈ U := by
  let T := D.time/2
  let Z : V2 → Phase 4 := fun w => (p,T⁻¹ • L w)
  let C : V2 × ℝ → Phase 4 × ℝ := fun w => (Z w.1,T*w.2)
  let P : Set (Phase 4 × ℝ) := Metric.thickening D.radius (phaseZero K) ×ˢ Ioo (-D.time) D.time
  let W := C ⁻¹' P
  let H : V2 × ℝ → Coord 4 := fun w => (D.flow (C w).1 (C w).2).1
  let V : Set (V2 × ℝ) := W ∩ H ⁻¹' U
  have cC : Continuous C := by
    unfold C Z
    fun_prop
  have oW : IsOpen W := (Metric.isOpen_thickening.prod isOpen_Ioo).preimage cC
  have cH : ContinuousOn H W :=
    (A.joint_smooth.continuousOn.fst).comp cC.continuousOn (fun _ hw => hw)
  have oV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hz' : z ∈ W ∧ H z ∈ U := hz
    have hWz : ∀ᶠ z' : V2 × ℝ in 𝓝 z, z' ∈ W := oW.mem_nhds hz'.1
    exact hWz.and (((cH z hz'.1).continuousAt hWz).eventually (hU.mem_nhds hz'.2))
  let compactSeed : Set (V2 × ℝ) := {0} ×ˢ actualNormalExpResidenceTimes
  have hc : IsCompact compactSeed := isCompact_singleton.prod isCompact_Icc
  have hz0 : (p, (0 : Coord 4)) ∈ Metric.thickening D.radius (phaseZero K) :=
    Metric.self_subset_thickening D.radius_pos _ ⟨p,hp,rfl⟩
  have hz : Z 0 = (p, (0 : Coord 4)) := by simp [Z]
  have hi : compactSeed ⊆ V := by
    rintro ⟨w,t⟩ hwt
    have hw : w = 0 := hwt.1
    subst w
    have ht : t ∈ actualNormalExpResidenceTimes := hwt.2
    have hT : T*t ∈ Ioo (-D.time) D.time := ne01_signedTimeInside D.time_pos ht
    have hflow := ne01_actualFlow_stationary D p hp hpO (T*t) hT
    change (Z 0 ∈ Metric.thickening D.radius (phaseZero K) ∧ T*t ∈ Ioo (-D.time) D.time) ∧
      (D.flow (Z 0) (T*t)).1 ∈ U
    rw [hz, hflow]
    exact ⟨⟨hz0,hT⟩,hpU⟩
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open oV hi
  have hv (w : V2) (hw : ‖w‖ < δ) (t : ℝ) (ht : t ∈ actualNormalExpResidenceTimes) :
      (w,t) ∈ V := by
    apply hsub
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(0,t),⟨rfl,ht⟩,?_⟩
    simpa only [Prod.dist_eq,dist_self,dist_zero_right,max_eq_left (norm_nonneg w)] using hw
  refine ⟨δ,hδ,?_⟩
  intro w hw
  have ht0 : (0:ℝ) ∈ actualNormalExpResidenceTimes := by norm_num [actualNormalExpResidenceTimes]
  have h01 := hv w hw 0 ht0
  change Z w ∈ Metric.thickening D.radius (phaseZero K) ∧
    ∀ t ∈ actualNormalExpResidenceTimes, (reparam T (D.flow (Z w)) t).1 ∈ U
  refine ⟨h01.1.1,?_⟩
  intro t ht
  exact (hv w hw t ht).2

/-- The two literal conditions needed to transport the chosen normalized
trajectory: it lies in the exact same-X overlap and maps to the target outer
ODE set. No extra coordinate overlap is invented. -/
def actualNormalExpResidenceDomain (a b : X) (O : Set (Coord 4)) : Set (Coord 4) :=
  actualNormalExpMetricOverlapDomain x d n S a b ∩
    (actualNormalExpOverlapChange x d n S a b) ⁻¹' O

include g in
private theorem actualNormalExpResidenceDomain_open
    (a b : X) (O : Set (Coord 4)) (hO : IsOpen O) :
    IsOpen (actualNormalExpResidenceDomain x d n S a b O) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hq' : q ∈ actualNormalExpMetricOverlapDomain x d n S a b ∧
      actualNormalExpOverlapChange x d n S a b q ∈ O := hq
  have h1 : ∀ᶠ r : Coord 4 in 𝓝 q, r ∈ actualNormalExpMetricOverlapDomain x d n S a b :=
    (actualNormalExpMetricOverlapDomain_open x d n S a b).mem_nhds hq'.1
  have hcont := (actualNormalExpMetricOverlap x d n S g a b q hq'.1).smooth.continuousAt
  exact h1.and (hcont.eventually (hO.mem_nhds hq'.2))

/-- A simultaneous actual two-chart radius at one fixed original point y.
w is one original positive GP04 frame coordinate; the other chart uses the
same physical quotient vector, expressed in its own actual frame. -/
theorem actualNormalExpTwoChartSmallTrajectoryResidence
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j)
    (K I O K' I' O' : Set (Coord 4))
    (A : GC03Data (actualNormalExpMetricCoeff x d n S g i.1.val) K I O)
    (B : GC03Data (actualNormalExpMetricCoeff x d n S g j.1.val) K' I' O')
    (A4 : GC04Data A) (B4 : GC04Data B)
    (ho : IsOpen O) (ho' : IsOpen O')
    (hka : actualNormalExpChartBase x d n S hn D7 P i y ∈ K)
    (hkb : actualNormalExpChartBase x d n S hn D7 P j y ∈ K')
    (hoa : actualNormalExpChartBase x d n S hn D7 P i y ∈ O)
    (hob : actualNormalExpChartBase x d n S hn D7 P j y ∈ O') :
    let C := positiveFrameCover x d n S hn D7 P
    let a : X := i.1.val
    let b : X := j.1.val
    let pa := actualNormalExpChartBase x d n S hn D7 P i y
    let pb := actualNormalExpChartBase x d n S hn D7 P j y
    let La := actualNormalExpChartVelocity x d n S hn D7 P g D5 i y
    let Lb := actualNormalExpChartVelocity x d n S hn D7 P g D5 j y
    let za := fun w : V2 => (pa,(A.time/2)⁻¹ • La w)
    let zb := fun w : V2 => (pb,(B.time/2)⁻¹ • Lb (C.frame j y ((C.frame i y).symm w)))
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : V2, ‖w‖ < δ →
      za w ∈ Metric.thickening A.radius (phaseZero K) ∧
      zb w ∈ Metric.thickening B.radius (phaseZero K') ∧
      (∀ t ∈ actualNormalExpResidenceTimes,
        (reparam (A.time/2) (A.flow (za w)) t).1 ∈ actualNormalExpResidenceDomain x d n S a b O') ∧
      (∀ t ∈ actualNormalExpResidenceTimes,
        (reparam (B.time/2) (B.flow (zb w)) t).1 ∈ actualNormalExpResidenceDomain x d n S b a O) := by
  intro C a b pa pb La Lb za zb
  let e := actualNormalExpChartEncoding
  let α := extChartAt (M := X) I4 a
  let β := extChartAt (M := X) I4 b
  let Fa := actualNormalExpOverlapChange x d n S a b
  let Fb := actualNormalExpOverlapChange x d n S b a
  have sourceAt (k : C.Index) (hk : y ∈ C.source k) :
      y.val ∈ (extChartAt (M := X) I4 k.1.val).source := by
    have hz := (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) k.1 k.2 hk
    rw [extChartAt_source]
    change y.val ∈ (chartAt V4 k.1.val).source
    have h := hz.1.2
    change y.val ∈ (chartAt V4 k.1.val).source at h
    exact h
  have ha : y.val ∈ α.source := sourceAt i hi
  have hb : y.val ∈ β.source := sourceAt j hj
  have epa : e pa = α y.val := e.apply_symm_apply _
  have epb : e pb = β y.val := e.apply_symm_apply _
  have ha0 : pa ∈ actualNormalExpMetricOverlapDomain x d n S a b := by
    change e pa ∈ α.target ∧ α.symm (e pa) ∈ β.source
    rw [epa, α.left_inv ha]
    exact ⟨α.map_source ha,hb⟩
  have hab : Fa pa = pb := by
    exact congrArg Prod.fst (actualNormalExpOverlapInitialPhase
      x d n S hn D7 P g D5 i j y hi hj (0 : physicalNormalFiber x d n S y))
  obtain ⟨hb0,hba⟩ := actualNormalExpMetricOverlapChange_inverse x d n S a b pa ha0
  change Fa pa ∈ actualNormalExpMetricOverlapDomain x d n S b a at hb0
  change Fb (Fa pa) = pa at hba
  rw [hab] at hb0 hba
  have hra : pa ∈ actualNormalExpResidenceDomain x d n S a b O' := by
    refine ⟨ha0,?_⟩
    change Fa pa ∈ O'
    rw [hab]
    exact hob
  have hrb : pb ∈ actualNormalExpResidenceDomain x d n S b a O := by
    refine ⟨hb0,?_⟩
    change Fb pb ∈ O
    rw [hba]
    exact hoa
  let changeFrame : V2 →ₗ[ℝ] V2 :=
    (C.frame j y).toLinearMap.comp ((C.frame i y).symm.toLinearMap)
  let Lb' : V2 →L[ℝ] Coord 4 := Lb.comp changeFrame.toContinuousLinearMap
  obtain ⟨ra,hra0,hraAll⟩ := ne01_smallChosenTrajectory A A4 pa hka hoa La _
    (actualNormalExpResidenceDomain_open x d n S g a b O' ho') hra
  obtain ⟨rb,hrb0,hrbAll⟩ := ne01_smallChosenTrajectory B B4 pb hkb hob Lb' _
    (actualNormalExpResidenceDomain_open x d n S g b a O ho) hrb
  refine ⟨min ra rb,lt_min hra0 hrb0,?_⟩
  intro w hw
  have hl := hraAll w (hw.trans_le (min_le_left ra rb))
  have hr := hrbAll w (hw.trans_le (min_le_right ra rb))
  exact ⟨hl.1,hr.1,hl.2,hr.2⟩

#print axioms actualNormalExpTwoChartSmallTrajectoryResidence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
