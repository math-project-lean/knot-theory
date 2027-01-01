import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01CompactUniformInverseSource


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

private theorem cp27_signedTime {T t : ℝ} (hT : 0 < T)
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

private theorem cp27_stationary {h : MetricCoeff 4} {K I O : Set (Coord 4)}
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

/-- Keep the original native flow on its full provider K, but permit any compact subset K0 of its base K.
The positive constant is independent of both the base and signed time. -/
theorem compactSubsetNormalizedFlowResidence {h : MetricCoeff 4} {K K0 I O U : Set (Coord 4)}
    (A : GC03Data h K I O) (A4 : GC04Data A)
    (hK : IsCompact K0) (h0K : K0 ⊆ K) (hKO : K0 ⊆ O) (hU : IsOpen U) (hKU : K0 ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K0, ∀ v : Coord 4, ‖v‖ < δ →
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
    K0 ×ˢ (({0} : Set (Coord 4)) ×ˢ actualNormalExpResidenceTimes)
  have hC : IsCompact C := hK.prod (isCompact_singleton.prod isCompact_Icc)
  have hCV : C ⊆ V := by
    rintro ⟨p,v,t⟩ hyp
    have hp : p ∈ K0 := hyp.1
    have hv : v = 0 := hyp.2.1
    have ht : t ∈ actualNormalExpResidenceTimes := hyp.2.2
    subst v
    have tz : T*t ∈ Ioo (-A.time) A.time := cp27_signedTime A.time_pos ht
    have hphase : (p,(0 : Coord 4)) ∈ Metric.thickening A.radius (phaseZero K) :=
      Metric.self_subset_thickening A.radius_pos _ ⟨p,h0K hp,rfl⟩
    have hstat := cp27_stationary A p (h0K hp) (hKO hp) (T*t) tz
    change (((p,T⁻¹ • (0 : Coord 4)) ∈ Metric.thickening A.radius (phaseZero K)) ∧
      T*t ∈ Ioo (-A.time) A.time) ∧ (A.flow (p,T⁻¹ • (0 : Coord 4)) (T*t)).1 ∈ U
    rw [smul_zero,hstat]
    exact ⟨⟨hphase,tz⟩,hKU hp⟩
  obtain ⟨δ,hδ,hsub⟩ := hC.exists_thickening_subset_open oV hCV
  have hpoint (p : Coord 4) (hp : p ∈ K0) (v : Coord 4) (hv : ‖v‖ < δ)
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

include g in
private theorem cp27_residenceDomain_open (a b : X) (O : Set (Coord 4)) (hO : IsOpen O) :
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

private theorem cp27_base_continuousAt
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    ContinuousAt (actualNormalExpChartBase x d n S hn D7 P i) y := by
  let C := positiveFrameCover x d n S hn D7 P
  let a : X := i.1.val
  let e := actualNormalExpChartEncoding
  have h : MapsTo (fun y : Sigma => (y.val : X)) (C.source i)
      (extChartAt (M := X) I4 a).source := by
    intro q hq
    have hs := (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hq
    rw [extChartAt_source]
    exact hs.1.2
  have hchart : ContinuousOn (fun q : X => extChartAt (M := X) I4 a q)
      (extChartAt (M := X) I4 a).source := by
    rw [extChartAt_source]
    exact (contMDiffOn_extChartAt (I := I4) (n := ∞) (x := a)).continuousOn
  have h₁ := hchart.comp continuous_subtype_val.continuousOn h
  have h₂ : ContinuousOn (actualNormalExpChartBase x d n S hn D7 P i) (C.source i) :=
    e.symm.continuous.comp_continuousOn h₁
  exact (h₂ _ hi).continuousAt ((C.source_open i).mem_nhds hi)

private theorem cp27_trimmedTime_scaled {T t : ℝ} (hT : 0 < T)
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


/-- Uniform raw size for the two exact velocities over an actual compact
subset of the double frame source. The frame change is literal GP04. -/
theorem actualNormalCompactOverlapRawVelocity
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (Q : Set Sigma) (hQ : IsCompact Q)
    (hi : Q ⊆ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : Q ⊆ (positiveFrameCover x d n S hn D7 P).source j)
    (δ : ℝ) (hδ : 0 < δ) :
    let C := positiveFrameCover x d n S hn D7 P
    let L (k : C.Index) (y : Sigma) := actualNormalExpChartVelocity x d n S hn D7 P g D5 k y
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Q, ∀ w : V2, ‖w‖ < ε →
      max ‖L i y w‖ ‖L j y (C.frame j y ((C.frame i y).symm w))‖ < δ := by
  intro C L
  let Good : V2 → Sigma → Prop := fun w y =>
    max ‖L i y w‖ ‖L j y (C.frame j y ((C.frame i y).symm w))‖ < δ
  have around : ∀ y ∈ Q, ∀ᶠ (q : V2 × Sigma) in 𝓝 ((0 : V2),y), Good q.1 q.2 := by
    intro y hy
    obtain ⟨N,r,hN,hyN,hr,_,h⟩ := actualNormalExpPositiveFrameRawVelocityNeighborhood
      x d n S hn D7 P g D5 i j y (hi hy) (hj hy) 1 δ zero_lt_one hδ
    have nb : Metric.ball (0 : V2) r ×ˢ N ∈ 𝓝 ((0 : V2),y) :=
      (Metric.isOpen_ball.prod hN).mem_nhds ⟨Metric.mem_ball_self hr,hyN⟩
    filter_upwards [nb] with q hq
    exact h q.2 hq.2 q.1 (by simpa only [Metric.mem_ball,dist_zero_right] using hq.1)
  have halle : ∀ᶠ (w : V2) in 𝓝 0, ∀ y ∈ Q, Good w y :=
    hQ.eventually_forall_of_forall_eventually around
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp halle
  refine ⟨ε,hε,?_⟩
  intro y hy w hw
  exact hball (show w ∈ Metric.ball (0 : V2) ε by
    simpa only [Metric.mem_ball,dist_zero_right] using hw) y hy

/-- The two fixed compact data providers are allowed to have completely
different compact sets and native clocks. On every base of a compact
surface overlap, the same original quotient normal yields the same
actual ambient endpoint, uniformly for small raw first-frame input. -/
theorem actualNormalIndependentlyChosenCompactOverlapEndpoints
    (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (K K' : Set (Coord 4)) (hK : IsCompact K) (hK' : IsCompact K')
    (hKU : K ⊆ actualNormalExpNativeChartTarget x d n S i.1.val)
    (hK'U' : K' ⊆ actualNormalExpNativeChartTarget x d n S j.1.val)
    (Q : Set Sigma) (hQ : IsCompact Q)
    (hiQ : Q ⊆ (positiveFrameCover x d n S hn D7 P).source i)
    (hjQ : Q ⊆ (positiveFrameCover x d n S hn D7 P).source j)
    (hpQ : MapsTo (actualNormalExpChartBase x d n S hn D7 P i) Q K)
    (hpQ' : MapsTo (actualNormalExpChartBase x d n S hn D7 P j) Q K') :
    let C := positiveFrameCover x d n S hn D7 P
    let e := actualNormalExpChartEncoding
    let a : X := i.1.val
    let b : X := j.1.val
    let p (k : C.Index) (y : Sigma) := actualNormalExpChartBase x d n S hn D7 P k y
    let L (k : C.Index) (y : Sigma) := actualNormalExpChartVelocity x d n S hn D7 P g D5 k y
    let A := actualNormalExpChosenDataOn x d n S g a K hK hKU
    let B := actualNormalExpChosenDataOn x d n S g b K' hK' hK'U'
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Q, ∀ w : V2, ‖w‖ < ε →
      (extChartAt (M := X) I4 a).symm (e (normalizedExp A (p i y) (A.time/2) (L i y w))) =
        (extChartAt (M := X) I4 b).symm
          (e (normalizedExp B (p j y) (B.time/2) (L j y (C.frame j y ((C.frame i y).symm w))))) := by
  intro C e a b p L A B
  let U := actualNormalExpNativeChartTarget x d n S a
  let U' := actualNormalExpNativeChartTarget x d n S b
  let F := actualNormalExpOverlapChange x d n S a b
  let Qₐ := p i '' Q
  let Qᵦ := p j '' Q
  let R := actualNormalExpResidenceDomain x d n S a b U'
  have hQa : IsCompact Qₐ := hQ.image_of_continuousOn
    (fun y hy => (cp27_base_continuousAt x d n S hn D7 P i y (hiQ hy)).continuousWithinAt)
  have hQb : IsCompact Qᵦ := hQ.image_of_continuousOn
    (fun y hy => (cp27_base_continuousAt x d n S hn D7 P j y (hjQ hy)).continuousWithinAt)
  have hQaK : Qₐ ⊆ K := by rintro _ ⟨y,hy,rfl⟩; exact hpQ hy
  have hQbK : Qᵦ ⊆ K' := by rintro _ ⟨y,hy,rfl⟩; exact hpQ' hy
  have hQaR : Qₐ ⊆ R := by
    rintro _ ⟨y,hy,rfl⟩
    have hF : F (p i y) = p j y := congrArg Prod.fst
      (actualNormalExpOverlapInitialPhase x d n S hn D7 P g D5 i j y (hiQ hy) (hjQ hy) 0)
    refine ⟨actualNormalExpPositiveFrameBaseInOverlap x d n S hn D7 P i j y (hiQ hy) (hjQ hy),?_⟩
    change F (p i y) ∈ U'
    rw [hF]
    exact hK'U' (hpQ' hy)
  have hQaU : Qₐ ⊆ U := hQaK.trans hKU
  have hQbU : Qᵦ ⊆ U' := hQbK.trans hK'U'
  obtain ⟨δa,hδa,stayDataA⟩ := compactSubsetNormalizedFlowResidence A
    (actualNormalExpChosenGC04On x d n S g a K hK hKU) hQa hQaK hQaU
    (cp27_residenceDomain_open x d n S g a b U' (actualNormalExpNativeChartTarget_open x d n S b)) hQaR
  obtain ⟨δb,hδb,stayB⟩ := compactSubsetNormalizedFlowResidence B
    (actualNormalExpChosenGC04On x d n S g b K' hK' hK'U') hQb hQbK hQbU
    (actualNormalExpNativeChartTarget_open x d n S b) hQbU
  obtain ⟨ε,hε,hvelocity⟩ := actualNormalCompactOverlapRawVelocity x d n S hn D7 P g D5 i j Q hQ hiQ hjQ
    (min δa δb) (lt_min hδa hδb)
  refine ⟨ε,hε,?_⟩
  intro y hy w hw
  have hi := hiQ hy
  have hj := hjQ hy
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
  have hraw := hvelocity y hy w hw
  have hwa : ‖wa‖ < δa := (lt_of_le_of_lt (le_max_left _ _) hraw).trans_le (min_le_left _ _)
  have hwb : ‖wb‖ < δb := (lt_of_le_of_lt (le_max_right _ _) hraw).trans_le (min_le_right _ _)
  have hstayA := stayDataA _ ⟨y,hy,rfl⟩ wa hwa
  have hstayB := stayB _ ⟨y,hy,rfl⟩ wb hwb
  have hza : za ∈ Metric.thickening A.radius (phaseZero K) := hstayA.1
  have hzb : zb ∈ Metric.thickening B.radius (phaseZero K') := hstayB.1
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
    hstayA.2 t (hJ ht)
  have same : EqOn (fun t => tangentChange F (YA t)) YB J :=
    B.unique_in_chart t0 _ _ h0
      (fun t ht => (stayA t ht).2)
      (fun t ht => tangent_change_ode
        (actualNormalExpMetricOverlap x d n S g a b (YA t).1 (stayA t ht).1)
        (reparam_equation _ _ _ _ (A.equation za hza _ (cp27_trimmedTime_scaled A.time_pos ht))))
      (fun t ht => reparam_equation _ _ _ _ (B.equation zb hzb _ (cp27_trimmedTime_scaled B.time_pos ht)))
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


#print axioms compactSubsetNormalizedFlowResidence
#print axioms actualNormalCompactOverlapRawVelocity
#print axioms actualNormalIndependentlyChosenCompactOverlapEndpoints
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
