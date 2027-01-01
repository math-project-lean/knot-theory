import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01OverlapChosenEndpoint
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

private theorem cp18_signedTime {T t : ℝ} (hT : 0 < T)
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

private theorem cp18_stationary {h : MetricCoeff 4} {K I O : Set (Coord 4)}
    (A : GC03Data h K I O) (p : Coord 4) (hp : p ∈ K) (hpO : p ∈ O)
    (t : ℝ) (ht : t ∈ Ioo (-A.time) A.time) : A.flow (p,0) t = (p,0) := by
  have hz : (p, (0 : Coord 4)) ∈ Metric.thickening A.radius (phaseZero K) :=
    Metric.self_subset_thickening A.radius_pos _ ⟨p,hp,rfl⟩
  have ht0 : (0:ℝ) ∈ Ioo (-A.time) A.time := ⟨neg_lt_zero.mpr A.time_pos,A.time_pos⟩
  have h : EqOn (fun _ : ℝ => (p, (0 : Coord 4))) (A.flow (p,0)) (Ioo (-A.time) A.time) :=
    A.unique_in_chart ht0 _ _
      (A.initial _ hz).symm (fun _ _ => hpO)
      (fun s _ => by
        rw [spray_zero]
        change HasDerivAt (fun _ : ℝ => ((p,0) : Phase 4)) (0 : Phase 4) s
        exact hasDerivAt_const s ((p,0) : Phase 4))
      (fun s hs => A.equation _ hz s ⟨hs.1.le,hs.2.le⟩)
  exact (h ht).symm

/-- The same chosen native flow for every base point of one compact set.
The positive constant is independent of both the base and signed time. -/
theorem compactNormalizedFlowResidence {h : MetricCoeff 4} {K I O U : Set (Coord 4)}
    (A : GC03Data h K I O) (A4 : GC04Data A)
    (hK : IsCompact K) (hKO : K ⊆ O) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ v : Coord 4, ‖v‖ < δ →
      let z : Phase 4 := (p,(A.time/2)⁻¹ • v)
      z ∈ Metric.thickening A.radius (phaseZero K) ∧
        ∀ t ∈ actualNormalExpResidenceTimes, (reparam (A.time/2) (A.flow z) t).1 ∈ U := by
  let T := A.time/2
  let Z : Coord 4 × Coord 4 × ℝ → Phase 4 × ℝ :=
    fun q => ((q.1,T⁻¹ • q.2.1),T*q.2.2)
  let Ω : Set (Phase 4 × ℝ) :=
    Metric.thickening A.radius (phaseZero K) ×ˢ Ioo (-A.time) A.time
  let W := Z ⁻¹' Ω
  let H : Coord 4 × Coord 4 × ℝ → Coord 4 := fun q => (A.flow (Z q).1 (Z q).2).1
  let V := W ∩ H ⁻¹' U
  have cZ : Continuous Z := by unfold Z; fun_prop
  have oW : IsOpen W := (Metric.isOpen_thickening.prod isOpen_Ioo).preimage cZ
  have cH : ContinuousOn H W :=
    (A4.joint_smooth.continuousOn.fst).comp cZ.continuousOn (fun _ hw => hw)
  have oV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hz : q ∈ W ∧ H q ∈ U := hq
    have hn := oW.mem_nhds hz.1
    have hpre : H ⁻¹' U ∈ 𝓝 q := ((cH q hz.1).continuousAt hn).eventually (hU.mem_nhds hz.2)
    exact Filter.inter_mem hn hpre
  let C : Set (Coord 4 × Coord 4 × ℝ) :=
    K ×ˢ (({0} : Set (Coord 4)) ×ˢ actualNormalExpResidenceTimes)
  have hC : IsCompact C := hK.prod (isCompact_singleton.prod isCompact_Icc)
  have hCV : C ⊆ V := by
    rintro ⟨p,v,t⟩ hyp
    have hp : p ∈ K := hyp.1
    have hv : v = 0 := hyp.2.1
    have ht : t ∈ actualNormalExpResidenceTimes := hyp.2.2
    subst v
    have tz : T*t ∈ Ioo (-A.time) A.time := cp18_signedTime A.time_pos ht
    have hphase : (p,(0 : Coord 4)) ∈ Metric.thickening A.radius (phaseZero K) :=
      Metric.self_subset_thickening A.radius_pos _ ⟨p,hp,rfl⟩
    have hstat := cp18_stationary A p hp (hKO hp) (T*t) tz
    change (((p,T⁻¹ • (0 : Coord 4)) ∈ Metric.thickening A.radius (phaseZero K)) ∧
      T*t ∈ Ioo (-A.time) A.time) ∧ (A.flow (p,T⁻¹ • (0 : Coord 4)) (T*t)).1 ∈ U
    rw [smul_zero,hstat]
    exact ⟨⟨hphase,tz⟩,hKU hp⟩
  obtain ⟨δ,hδ,hsub⟩ := hC.exists_thickening_subset_open oV hCV
  have hpoint (p : Coord 4) (hp : p ∈ K) (v : Coord 4) (hv : ‖v‖ < δ)
      (t : ℝ) (ht : t ∈ actualNormalExpResidenceTimes) : (p,v,t) ∈ V := by
    apply hsub
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(p,0,t),⟨hp,rfl,ht⟩,?_⟩
    simpa only [Prod.dist_eq,dist_self,dist_zero_right,
      max_eq_left (norm_nonneg v),max_eq_right (norm_nonneg v)] using hv
  refine ⟨δ,hδ,?_⟩
  intro p hp v hv
  have ht0 : (0:ℝ) ∈ actualNormalExpResidenceTimes := by norm_num [actualNormalExpResidenceTimes]
  exact ⟨(hpoint p hp v hv 0 ht0).1.1,fun t ht => (hpoint p hp v hv t ht).2⟩

/-- Existing native ODE construction on an honest compact set contained in
the complete target of one actual chart of the chosen same-X GC02 metric. -/
def actualNormalExpChosenDataOn (a : X) (K : Set (Coord 4)) (hK : IsCompact K)
    (hKU : K ⊆ actualNormalExpNativeChartTarget x d n S a) :
    let U := actualNormalExpNativeChartTarget x d n S a
    GC03Data (actualNormalExpMetricCoeff x d n S g a) K U U := by
  intro U
  have hU : IsOpen U := actualNormalExpNativeChartTarget_open x d n S a
  exact buildGC03 _ _ _ _ hK hKU hU (subset_refl _) hU
    (fun i j q hq => (actualNormalExpMetricCoeff_contDiffAt x d n S g a q hq i j).contDiffWithinAt)
    (fun q hq => actualNormalExpMetricCoeff_posDef x d n S g a q hq)

theorem actualNormalExpChosenGC04On (a : X) (K : Set (Coord 4)) (hK : IsCompact K)
    (hKU : K ⊆ actualNormalExpNativeChartTarget x d n S a) :
    GC04Data (actualNormalExpChosenDataOn x d n S g a K hK hKU) :=
  GC04.buildGC04 _ hKU (actualNormalExpNativeChartTarget_open x d n S a) (subset_refl _)
    (fun q hq i j => actualNormalExpMetricCoeff_contDiffAt x d n S g a q hq i j)
    (fun q hq => (actualNormalExpMetricCoeff_posDef x d n S g a q hq).det_pos.ne')

include g in
private theorem cp18_residenceDomain_open (a b : X) (O : Set (Coord 4)) (hO : IsOpen O) :
    IsOpen (actualNormalExpResidenceDomain x d n S a b O) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hq' : q ∈ actualNormalExpMetricOverlapDomain x d n S a b ∧
      actualNormalExpOverlapChange x d n S a b q ∈ O := hq
  have h1 := (actualNormalExpMetricOverlapDomain_open x d n S a b).mem_nhds hq'.1
  have hcont := (actualNormalExpMetricOverlap x d n S g a b q hq'.1).smooth.continuousAt
  have hpre : (actualNormalExpOverlapChange x d n S a b) ⁻¹' O ∈ 𝓝 q :=
    hcont.eventually (hO.mem_nhds hq'.2)
  exact Filter.inter_mem h1 hpre

/-- One compact ball from one actual chart, with nonempty open interior in
the same encoded true overlap. In the second chart its actual image, not a
different or arbitrarily fixed ball, is the compact starting set. -/
structure ActualNormalExpCompactOverlap (a b : X) (p₀ : Coord 4) where
  width : ℝ
  width_pos : 0 < width
  sourceOverlap : Metric.closedBall p₀ width ⊆ actualNormalExpMetricOverlapDomain x d n S a b
  compactTarget : IsCompact (actualNormalExpOverlapChange x d n S a b '' Metric.closedBall p₀ width)
  targetOverlap : actualNormalExpOverlapChange x d n S a b '' Metric.closedBall p₀ width ⊆
    actualNormalExpMetricOverlapDomain x d n S b a

/-- In both original charts use one fixed actual native flow throughout
the closed starting ball (and its genuine chart-transition image). -/
theorem actualNormalExpCompactOverlapBall (a b : X) (p₀ : Coord 4)
    (hp₀ : p₀ ∈ actualNormalExpMetricOverlapDomain x d n S a b) :
    let U := actualNormalExpNativeChartTarget x d n S a
    let U' := actualNormalExpNativeChartTarget x d n S b
    let F := actualNormalExpOverlapChange x d n S a b
    ∃ C : ActualNormalExpCompactOverlap x d n S a b p₀,
      let K := Metric.closedBall p₀ C.width
      let K' := F '' K
      let A := actualNormalExpChosenDataOn x d n S g a K (isCompact_closedBall p₀ C.width)
        (fun p hp => (C.sourceOverlap hp).1)
      let B := actualNormalExpChosenDataOn x d n S g b K' C.compactTarget
        (fun p hp => (C.targetOverlap hp).1)
      ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ v v' : Coord 4, ‖v‖ < δ → ‖v'‖ < δ →
        let z : Phase 4 := (p,(A.time/2)⁻¹ • v)
        let z' : Phase 4 := (F p,(B.time/2)⁻¹ • v')
        z ∈ Metric.thickening A.radius (phaseZero K) ∧
        z' ∈ Metric.thickening B.radius (phaseZero K') ∧
        (∀ t ∈ actualNormalExpResidenceTimes,
          (reparam (A.time/2) (A.flow z) t).1 ∈ actualNormalExpResidenceDomain x d n S a b U') ∧
        (∀ t ∈ actualNormalExpResidenceTimes,
          (reparam (B.time/2) (B.flow z') t).1 ∈ actualNormalExpResidenceDomain x d n S b a U) := by
  intro U U' F
  let Ω := actualNormalExpMetricOverlapDomain x d n S a b
  have hΩ : IsOpen Ω := actualNormalExpMetricOverlapDomain_open x d n S a b
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
  let K := Metric.closedBall p₀ (r/2)
  have hK : IsCompact K := isCompact_closedBall p₀ (r/2)
  have hKΩ : K ⊆ Ω := by
    intro q hq
    apply hball
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt (by linarith))
  have hF : ContinuousOn F K := fun q hq =>
    (actualNormalExpMetricOverlap x d n S g a b q (hKΩ hq)).smooth.continuousAt.continuousWithinAt
  let K' := F '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn hF
  have hΩ' : K' ⊆ actualNormalExpMetricOverlapDomain x d n S b a := by
    rintro _ ⟨q,hq,rfl⟩
    exact (actualNormalExpMetricOverlapChange_inverse x d n S a b q (hKΩ hq)).1
  let C : ActualNormalExpCompactOverlap x d n S a b p₀ :=
    ⟨r/2,half_pos hr,hKΩ,hK',hΩ'⟩
  have ha : K ⊆ U := fun q hq => (hKΩ hq).1
  have hb : K' ⊆ U' := fun q hq => (hΩ' hq).1
  let A := actualNormalExpChosenDataOn x d n S g a K hK ha
  let B := actualNormalExpChosenDataOn x d n S g b K' hK' hb
  let R := actualNormalExpResidenceDomain x d n S a b U'
  let R' := actualNormalExpResidenceDomain x d n S b a U
  have hKR : K ⊆ R := fun q hq => ⟨hKΩ hq,hb ⟨q,hq,rfl⟩⟩
  have hK'R' : K' ⊆ R' := by
    rintro q' ⟨q,hq,rfl⟩
    refine ⟨hΩ' ⟨q,hq,rfl⟩,?_⟩
    change actualNormalExpOverlapChange x d n S b a (F q) ∈ U
    rw [(actualNormalExpMetricOverlapChange_inverse x d n S a b q (hKΩ hq)).2]
    exact ha hq
  obtain ⟨δa,hδa,hA⟩ := compactNormalizedFlowResidence A
    (actualNormalExpChosenGC04On x d n S g a K hK ha) hK ha
    (cp18_residenceDomain_open x d n S g a b U' (actualNormalExpNativeChartTarget_open x d n S b)) hKR
  obtain ⟨δb,hδb,hB⟩ := compactNormalizedFlowResidence B
    (actualNormalExpChosenGC04On x d n S g b K' hK' hb) hK' hb
    (cp18_residenceDomain_open x d n S g b a U (actualNormalExpNativeChartTarget_open x d n S a)) hK'R'
  refine ⟨C,min δa δb,lt_min hδa hδb,?_⟩
  intro p hp v v' hv hv'
  have hx := hA p hp v (hv.trans_le (min_le_left _ _))
  have hy := hB (F p) ⟨p,hp,rfl⟩ v' (hv'.trans_le (min_le_right _ _))
  exact ⟨hx.1,hy.1,hx.2,hy.2⟩

/-- The center in the actual original positive frame double source gives
genuine overlap membership, with exactly the original ambient chart and
coordinate encoding throughout. -/
theorem actualNormalExpPositiveFrameBaseInOverlap
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    actualNormalExpChartBase x d n S hn D7 P i y ∈
      actualNormalExpMetricOverlapDomain x d n S i.1.val j.1.val := by
  let C := positiveFrameCover x d n S hn D7 P
  let e := actualNormalExpChartEncoding
  have hs (k : C.Index) (hk : y ∈ C.source k) : y.val ∈ (extChartAt (M := X) I4 k.1.val).source := by
    have h := (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) k.1 k.2 hk
    rw [extChartAt_source]
    exact h.1.2
  let α := extChartAt (M := X) I4 i.1.val
  let β := extChartAt (M := X) I4 j.1.val
  change e (e.symm (α y.val)) ∈ α.target ∧ α.symm (e (e.symm (α y.val))) ∈ β.source
  rw [e.apply_symm_apply,α.left_inv (hs i hi)]
  exact ⟨α.map_source (hs i hi),hs j hj⟩

include g in
/-- Original positive-GP04 caller. Both index choices and the base are the
actual ones; proof normalization and the target compact set are inferred. -/
theorem actualNormalExpPositiveFrameCompactStartingBall
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    ∃ C : ActualNormalExpCompactOverlap x d n S i.1.val j.1.val
        (actualNormalExpChartBase x d n S hn D7 P i y),
      IsOpen (Metric.ball (actualNormalExpChartBase x d n S hn D7 P i y) C.width) ∧
      actualNormalExpChartBase x d n S hn D7 P i y ∈
        Metric.ball (actualNormalExpChartBase x d n S hn D7 P i y) C.width ∧
      Metric.ball (actualNormalExpChartBase x d n S hn D7 P i y) C.width ⊆
        actualNormalExpMetricOverlapDomain x d n S i.1.val j.1.val := by
  obtain ⟨C,_⟩ := actualNormalExpCompactOverlapBall x d n S g i.1.val j.1.val
    (actualNormalExpChartBase x d n S hn D7 P i y)
    (actualNormalExpPositiveFrameBaseInOverlap x d n S hn D7 P i j y hi hj)
  exact ⟨C,Metric.isOpen_ball,Metric.mem_ball_self C.width_pos,Metric.ball_subset_closedBall.trans C.sourceOverlap⟩


/-- Actual same-original-quotient input on the compact patch. Its small
velocity condition is the max of the two literal encoded chart velocities,
not an unproved fixed bound in a raw moving frame. -/
theorem actualNormalExpPositiveFrameCompactPhysical
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y₀ : Sigma)
    (hi₀ : y₀ ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj₀ : y₀ ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    let C := positiveFrameCover x d n S hn D7 P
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
        (fun q hq => (E.sourceOverlap hq).1)
      let B := actualNormalExpChosenDataOn x d n S g b K' E.compactTarget
        (fun q hq => (E.targetOverlap hq).1)
      ∃ δ : ℝ, 0 < δ ∧
        IsOpen (Metric.ball (p i y₀) E.width) ∧ p i y₀ ∈ Metric.ball (p i y₀) E.width ∧
        ∀ y : Sigma, y ∈ C.source i → y ∈ C.source j → p i y ∈ K →
          ∀ w : V2,
            let v := L i y w
            let v' := L j y (C.frame j y ((C.frame i y).symm w))
            max ‖v‖ ‖v'‖ < δ →
              let z : Phase 4 := (p i y,(A.time/2)⁻¹ • v)
              let z' : Phase 4 := (p j y,(B.time/2)⁻¹ • v')
              z ∈ Metric.thickening A.radius (phaseZero K) ∧
              z' ∈ Metric.thickening B.radius (phaseZero K') ∧
              (∀ t ∈ actualNormalExpResidenceTimes,
                (reparam (A.time/2) (A.flow z) t).1 ∈ actualNormalExpResidenceDomain x d n S a b U') ∧
              (∀ t ∈ actualNormalExpResidenceTimes,
                (reparam (B.time/2) (B.flow z') t).1 ∈ actualNormalExpResidenceDomain x d n S b a U) := by
  intro C a b p L U U' F
  obtain ⟨E,δ,hδ,h⟩ := actualNormalExpCompactOverlapBall x d n S g a b (p i y₀)
    (actualNormalExpPositiveFrameBaseInOverlap x d n S hn D7 P i j y₀ hi₀ hj₀)
  refine ⟨E,δ,hδ,Metric.isOpen_ball,Metric.mem_ball_self E.width_pos,?_⟩
  intro y hi hj hp w v v' hv
  have hq : F (p i y) = p j y := congrArg Prod.fst
    (actualNormalExpOverlapInitialPhase x d n S hn D7 P g D5 i j y hi hj ((C.frame i y).symm w))
  have hx := h (p i y) hp v v' ((le_max_left _ _).trans_lt hv) ((le_max_right _ _).trans_lt hv)
  rw [← hq]
  exact hx

#print axioms actualNormalExpPositiveFrameCompactPhysical
#print axioms compactNormalizedFlowResidence
#print axioms actualNormalExpChosenGC04On
#print axioms actualNormalExpCompactOverlapBall
#print axioms actualNormalExpPositiveFrameBaseInOverlap
#print axioms actualNormalExpPositiveFrameCompactStartingBall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
