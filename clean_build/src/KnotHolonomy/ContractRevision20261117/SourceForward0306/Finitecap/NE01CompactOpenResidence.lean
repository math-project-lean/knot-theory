import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01CompactStartingBall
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

private theorem cp19_base_continuousAt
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

private theorem cp19_vel_continuousAt
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i) (w : V2) :
    ContinuousAt (fun q : Sigma × V2 =>
      actualNormalExpChartVelocity x d n S hn D7 P g D5 i q.1 q.2) (y,w) := by
  let C := positiveFrameCover x d n S hn D7 P
  let e := actualNormalExpChartEncoding
  let U := C.source i ×ˢ (univ : Set V2)
  have hU : IsOpen U := (C.source_open i).prod isOpen_univ
  have hc := (actualOrthogonalRepresentative_chart_smooth x d n S hn D7 P g D5 i).continuousOn
  have h : ContinuousOn (fun q : Sigma × V2 =>
      actualNormalExpChartVelocity x d n S hn D7 P g D5 i q.1 q.2) U :=
    e.symm.continuous.comp_continuousOn hc
  have hq : (y,w) ∈ U := ⟨hi,mem_univ _⟩
  exact (h _ hq).continuousAt (hU.mem_nhds hq)

/-- Uniform conversion from the raw first positive frame coordinate to the
two actual encoded velocities, over a true open neighborhood in original
Sigma with the first base in any prescribed positive-radius ball. -/
theorem actualNormalExpPositiveFrameRawVelocityNeighborhood
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y₀ : Sigma)
    (hi₀ : y₀ ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj₀ : y₀ ∈ (positiveFrameCover x d n S hn D7 P).source j)
    (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    let C := positiveFrameCover x d n S hn D7 P
    let p (k : C.Index) (y : Sigma) := actualNormalExpChartBase x d n S hn D7 P k y
    let L (k : C.Index) (y : Sigma) := actualNormalExpChartVelocity x d n S hn D7 P g D5 k y
    ∃ (N : Set Sigma) (ε : ℝ), IsOpen N ∧ y₀ ∈ N ∧ 0 < ε ∧
      N ⊆ C.source i ∩ C.source j ∩ (p i) ⁻¹' Metric.ball (p i y₀) r ∧
      ∀ y ∈ N, ∀ w : V2, ‖w‖ < ε →
        max ‖L i y w‖ ‖L j y (C.frame j y ((C.frame i y).symm w))‖ < δ := by
  intro C p L
  let F := actualNormalExpOverlapChange x d n S i.1.val j.1.val
  let z₀ : Sigma × V2 := (y₀,0)
  let A : Sigma × V2 → Coord 4 := fun q => L i q.1 q.2
  let B : Sigma × V2 → Coord 4 := fun q => fderiv ℝ F (p i q.1) (A q)
  have hP : ContinuousAt (p i) y₀ :=
    cp19_base_continuousAt x d n S hn D7 P i y₀ hi₀
  have hA : ContinuousAt A z₀ := cp19_vel_continuousAt x d n S hn D7 P g D5 i y₀ hi₀ 0
  have hDf : ContinuousAt (fderiv ℝ F) (p i y₀) :=
    (actualNormalExpMetricOverlap x d n S g i.1.val j.1.val (p i y₀)
      (actualNormalExpPositiveFrameBaseInOverlap x d n S hn D7 P i j y₀ hi₀ hj₀)).smooth.continuousAt_fderiv (by simp)
  have hP' : ContinuousAt (fun q : Sigma × V2 => p i q.1) z₀ :=
    ContinuousAt.comp (f := (Prod.fst : Sigma × V2 → Sigma)) (g := p i) hP continuousAt_fst
  have hd : ContinuousAt (fun q : Sigma × V2 => fderiv ℝ F (p i q.1)) z₀ :=
    ContinuousAt.comp (f := fun q : Sigma × V2 => p i q.1) (g := fderiv ℝ F) hDf hP'
  have hB : ContinuousAt B z₀ := hd.clm_apply hA
  have ha0 : A z₀ = 0 := (L i y₀).map_zero
  have hb0 : B z₀ = 0 := by change fderiv ℝ F (p i y₀) (A z₀) = 0; rw [ha0,map_zero]
  let Q : Set (Sigma × V2) := {q | max ‖A q‖ ‖B q‖ < δ}
  have hA' : Metric.ball (0 : Coord 4) δ ∈ 𝓝 (A z₀) := by
    rw [ha0]
    exact Metric.ball_mem_nhds _ hδ
  have hB' : Metric.ball (0 : Coord 4) δ ∈ 𝓝 (B z₀) := by
    rw [hb0]
    exact Metric.ball_mem_nhds _ hδ
  have hQ : Q ∈ 𝓝 z₀ := by
    filter_upwards [hA.eventually hA',hB.eventually hB'] with q hq hq'
    change max ‖A q‖ ‖B q‖ < δ
    exact max_lt
      (by simpa only [Metric.mem_ball,dist_zero_right] using hq)
      (by simpa only [Metric.mem_ball,dist_zero_right] using hq')
  obtain ⟨N₀,W,oN₀,hN₀,oW,hW,hrect⟩ := mem_nhds_prod_iff'.mp hQ
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp oW 0 hW
  let R := C.source i ∩ C.source j ∩ (p i) ⁻¹' Metric.ball (p i y₀) r
  have hR : R ∈ 𝓝 y₀ :=
    Filter.inter_mem (Filter.inter_mem ((C.source_open i).mem_nhds hi₀)
      ((C.source_open j).mem_nhds hj₀)) (hP.eventually (Metric.ball_mem_nhds _ hr))
  obtain ⟨N,hN,oN,yN⟩ := mem_nhds_iff.mp (Filter.inter_mem (oN₀.mem_nhds hN₀) hR)
  refine ⟨N,ε,oN,yN,hε,fun y hy => (hN hy).2,?_⟩
  intro y hy w hw
  have hy' : y ∈ N₀ ∩ R := hN hy
  have hi : y ∈ C.source i := hy'.2.1.1
  have hj : y ∈ C.source j := hy'.2.1.2
  have hq : (y,w) ∈ Q :=
    hrect ⟨hy'.1,hball (by simpa only [Metric.mem_ball,dist_zero_right] using hw)⟩
  have ht := congrArg Prod.snd (actualNormalExpOverlapInitialPhase
    x d n S hn D7 P g D5 i j y hi hj ((C.frame i y).symm w))
  change fderiv ℝ F (p i y) (L i y ((C.frame i y) ((C.frame i y).symm w))) =
    L j y (C.frame j y ((C.frame i y).symm w)) at ht
  rw [(C.frame i y).apply_symm_apply w] at ht
  change max ‖A (y,w)‖ ‖B (y,w)‖ < δ at hq
  rw [← ht]
  exact hq

/-- Same fixed pair of actual compact-set normal flows, now valid for
absolutely every base in one actual open surface neighborhood and for all
small raw coordinates in the first original GP04 frame. -/
theorem actualNormalExpPositiveFrameCompactOpenResidence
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
        (fun _q hq => (E.sourceOverlap hq).1)
      let B := actualNormalExpChosenDataOn x d n S g b K' E.compactTarget
        (fun _q hq => (E.targetOverlap hq).1)
      ∃ (N : Set Sigma) (ε : ℝ), IsOpen N ∧ y₀ ∈ N ∧ 0 < ε ∧
        N ⊆ C.source i ∩ C.source j ∩ (p i) ⁻¹' Metric.ball (p i y₀) E.width ∧
        ∀ y ∈ N, ∀ w : V2, ‖w‖ < ε →
          let v := L i y w
          let v' := L j y (C.frame j y ((C.frame i y).symm w))
          let z : Phase 4 := (p i y,(A.time/2)⁻¹ • v)
          let z' : Phase 4 := (p j y,(B.time/2)⁻¹ • v')
          z ∈ Metric.thickening A.radius (phaseZero K) ∧
          z' ∈ Metric.thickening B.radius (phaseZero K') ∧
          (∀ t ∈ actualNormalExpResidenceTimes,
            (reparam (A.time/2) (A.flow z) t).1 ∈ actualNormalExpResidenceDomain x d n S a b U') ∧
          (∀ t ∈ actualNormalExpResidenceTimes,
            (reparam (B.time/2) (B.flow z') t).1 ∈ actualNormalExpResidenceDomain x d n S b a U) := by
  intro C a b p L U U' F
  obtain ⟨E,δ,hδ,_,_,h⟩ := actualNormalExpPositiveFrameCompactPhysical
    x d n S hn D7 P g D5 i j y₀ hi₀ hj₀
  obtain ⟨N,ε,oN,hy₀,hε,hsub,H⟩ := actualNormalExpPositiveFrameRawVelocityNeighborhood
    x d n S hn D7 P g D5 i j y₀ hi₀ hj₀ E.width δ E.width_pos hδ
  refine ⟨E,N,ε,oN,hy₀,hε,hsub,?_⟩
  intro y hy w hw
  have hy' := hsub hy
  exact h y hy'.1.1 hy'.1.2 (Metric.ball_subset_closedBall hy'.2) w (H y hy w hw)

#print axioms actualNormalExpPositiveFrameRawVelocityNeighborhood
#print axioms actualNormalExpPositiveFrameCompactOpenResidence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
