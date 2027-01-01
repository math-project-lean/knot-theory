import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01ChosenSurfaceInverse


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

/-- First original compact-patch consumer of the genuine local normal
inverse. The compact ball, positive radius, and the two actual normalized
flows are the same ones in the verified CP020 original overlap endpoint. -/
theorem actualNormalExpPositiveFrameCompactMatchedLocalInverse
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
    let F := actualNormalExpOverlapChange x d n S a b
    let α := extChartAt (M := Sigma) I2 i.1
    let c := α y₀
    ∃ E : ActualNormalExpCompactOverlap x d n S a b (p i y₀),
      let K := Metric.closedBall (p i y₀) E.width
      let K' := F '' K
      let A := actualNormalExpChosenDataOn x d n S g a K (isCompact_closedBall (p i y₀) E.width)
        (fun _q hq => (E.sourceOverlap hq).1)
      let B := actualNormalExpChosenDataOn x d n S g b K' E.compactTarget
        (fun _q hq => (E.targetOverlap hq).1)
      let f := actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 i K
        (isCompact_closedBall (p i y₀) E.width) (fun _q hq => (E.sourceOverlap hq).1)
      ∃ (N : Set Sigma) (ε : ℝ) (H : OpenPartialHomeomorph (V2 × V2) (Coord 4)),
        IsOpen N ∧ y₀ ∈ N ∧ 0 < ε ∧
        N ⊆ C.source i ∩ C.source j ∩ (p i) ⁻¹' Metric.ball (p i y₀) E.width ∧
        (c,0) ∈ H.source ∧ p i y₀ ∈ H.target ∧ (⇑H = f) ∧
        ContDiffAt ℝ ∞ (⇑H) (c,0) ∧ ContDiffAt ℝ ∞ (⇑H.symm) (p i y₀) ∧
        H.symm (p i y₀) = (c,0) ∧ H.target ⊆ U ∧
        ∀ z ∈ H.source, z.1 ∈ α.target ∧ α.symm z.1 ∈ N ∧ ‖z.2‖ < ε ∧
          let y := α.symm z.1
          (extChartAt (M := X) I4 a).symm (e (H z)) =
            (extChartAt (M := X) I4 b).symm
              (e (normalizedExp B (p j y) (B.time/2) (L j y (C.frame j y ((C.frame i y).symm z.2))))) := by
  intro C e a b p L U F α c
  obtain ⟨E,N,ε,hN,hy₀,hε,hsub,hmatch⟩ := actualNormalExpPositiveFrameCompactOpenEndpoints
    x d n S hn D7 P g D5 i j y₀ hi₀ hj₀
  let K := Metric.closedBall (p i y₀) E.width
  let hK : IsCompact K := isCompact_closedBall (p i y₀) E.width
  let hU : K ⊆ U := fun _q hq => (E.sourceOverlap hq).1
  have hp0 : p i y₀ ∈ interior K := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ E.width_pos) Metric.ball_subset_closedBall
  obtain ⟨H,hHs,hHt,hH,hHsm,hI,hI0⟩ := actualNormalExpChosenSurfaceLocalInverse
    x d n S hn D7 P g D5 i y₀ hi₀ K hK hU hp0
  let aσ : Sigma := i.1
  have hyα : y₀ ∈ α.source := by
    change y₀ ∈ (extChartAt (M := Sigma) I2 aσ).source
    rw [extChartAt_source]
    exact ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hi₀).1.1
  have hc : c ∈ α.target := α.map_source hyα
  have hα : IsOpen α.target := isOpen_extChartAt_target (I := I2) (M := Sigma) aσ
  let T : Set V2 := α.target ∩ α.symm ⁻¹' N
  have hT : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hv : u ∈ α.target ∧ α.symm u ∈ N := hu
    have htu := hα.mem_nhds hv.1
    have ha : ContinuousAt (fun v : V2 => α.symm v) u :=
      ((contMDiffOn_extChartAt_symm (I := I2) (M := Sigma) (n := ∞) aσ).continuousOn u hv.1).continuousAt htu
    exact Filter.inter_mem htu (ha.eventually (hN.mem_nhds hv.2))
  have hcT : c ∈ T := by
    refine ⟨hc,?_⟩
    change α.symm (α y₀) ∈ N
    rw [α.left_inv hyα]
    exact hy₀
  let Q : Set (V2 × V2) := (H.source ∩ (T ×ˢ Metric.ball (0 : V2) ε)) ∩ (⇑H) ⁻¹' U
  have hQ : IsOpen Q := by
    have hUp : IsOpen U := actualNormalExpNativeChartTarget_open x d n S a
    have hor : IsOpen (H.source ∩ (T ×ˢ Metric.ball (0 : V2) ε)) :=
      H.open_source.inter (hT.prod Metric.isOpen_ball)
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hz' : (z ∈ H.source ∧ z ∈ T ×ˢ Metric.ball (0 : V2) ε) ∧ H z ∈ U := hz
    have hcn : ContinuousAt (⇑H) z := (H.continuousOn z hz'.1.1).continuousAt
      (H.open_source.mem_nhds hz'.1.1)
    exact Filter.inter_mem (hor.mem_nhds hz'.1) (hcn.eventually (hUp.mem_nhds hz'.2))
  have hH0 : H (c,0) = p i y₀ := by
    have h := H.right_inv hHt
    rw [hI0] at h
    exact h
  have hcQ : (c,0) ∈ Q := by
    refine ⟨⟨hHs,⟨hcT,Metric.mem_ball_self hε⟩⟩,?_⟩
    change H (c,0) ∈ U
    rw [hH0]
    exact hU (interior_subset hp0)
  let Hr := H.restrOpen Q hQ
  have hsrcR : Hr.source = H.source ∩ Q := H.restrOpen_source Q hQ
  have hfR : ⇑Hr = ⇑H := H.coe_restrOpen hQ
  have hiR : ⇑Hr.symm = ⇑H.symm := H.coe_restrOpen_symm hQ
  have hcR : (c,0) ∈ Hr.source := by rw [hsrcR]; exact ⟨hHs,hcQ⟩
  have hpR : p i y₀ ∈ Hr.target := by
    have h := Hr.map_source hcR
    change Hr (c,0) ∈ Hr.target at h
    rw [show Hr (c,0) = H (c,0) from congrFun hfR _,hH0] at h
    exact h
  refine ⟨E,N,ε,Hr,hN,hy₀,hε,hsub,hcR,hpR,hfR.trans hH,?_ ,?_,?_,?_,?_⟩
  · rw [hfR]
    exact hHsm
  · rw [hiR]
    exact hI
  · exact (congrFun hiR _).trans hI0
  · intro v hv
    have hs := Hr.map_target hv
    rw [hsrcR] at hs
    have hz : H (Hr.symm v) ∈ U := hs.2.2
    have eq : H (Hr.symm v) = v := (congrFun hfR _).symm.trans (Hr.right_inv hv)
    rwa [eq] at hz
  · intro z hz
    have hs : z ∈ H.source ∩ Q := hsrcR ▸ hz
    have ht : z.1 ∈ T ∧ z.2 ∈ Metric.ball (0 : V2) ε := hs.2.1.2
    have hw : ‖z.2‖ < ε := by simpa only [Metric.mem_ball,dist_zero_right] using ht.2
    refine ⟨ht.1.1,ht.1.2,hw,?_⟩
    have h := hmatch (α.symm z.1) ht.1.2 z.2 hw
    have eH : Hr z = normalizedExp (actualNormalExpChosenDataOn x d n S g a K hK hU)
        (p i (α.symm z.1)) ((actualNormalExpChosenDataOn x d n S g a K hK hU).time/2)
        (L i (α.symm z.1) z.2) :=
      (congrFun (hfR.trans hH) _).trans (actualNormalExpChosenSurfaceEndpoint_actual
        x d n S hn D7 P g D5 i K hK hU z)
    rw [eH]
    exact h

#print axioms actualNormalExpPositiveFrameCompactMatchedLocalInverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
