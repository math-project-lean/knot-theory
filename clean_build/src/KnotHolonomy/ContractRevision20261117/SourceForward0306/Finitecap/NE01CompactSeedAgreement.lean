import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01IndependentCompactOverlap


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

/-- The original ambient endpoints of the two actually retained CP025
inverse charts agree on the entire compact intersection for uniformly
small input in the first frame, with the exact original same-fibre
transition. This compares the exact forward maps; applying both local
inverses still requires their own source membership. -/
theorem actualNormalCompactSeedsAgreeOnClosureIntersection
    (y₀ y₁ : Sigma)
    (v₀ : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 y₀)
    (v₁ : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 y₁) :
    let C := positiveFrameCover x d n S hn D7 P
    let i := v₀.val.frameIndex
    let j := v₁.val.frameIndex
    let α₀ := extChartAt (M := Sigma) I2 i.1
    let α₁ := extChartAt (M := Sigma) I2 j.1
    let β₀ := extChartAt (M := X) I4 i.1.val
    let β₁ := extChartAt (M := X) I4 j.1.val
    let H₀ := v₀.val.inverseChart
    let H₁ := v₁.val.inverseChart
    let e := actualNormalExpChartEncoding
    let Q := closure v₀.val.innerOpen ∩ closure v₁.val.innerOpen
    ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Q, ∀ w : V2, ‖w‖ < r →
        β₀.symm (e (H₀ (α₀ y,w))) =
          β₁.symm (e (H₁ (α₁ y,C.frame j y ((C.frame i y).symm w)))) := by
  intro C i j α₀ α₁ β₀ β₁ H₀ H₁ e Q
  let p (k : C.Index) (y : Sigma) := actualNormalExpChartBase x d n S hn D7 P k y
  let L (k : C.Index) (y : Sigma) := actualNormalExpChartVelocity x d n S hn D7 P g D5 k y
  have hp₀ := v₀.property
  have hp₁ := v₁.property
  have hiQ : Q ⊆ C.source i := fun _ hy => hp₀.2.2.2.1 hy.1
  have hjQ : Q ⊆ C.source j := fun _ hy => hp₁.2.2.2.1 hy.2
  letI : CompactSpace Sigma := actualOriginalSigmaCompactSpace x d n S
  have hQ : IsCompact Q := (isClosed_closure.inter isClosed_closure).isCompact
  obtain ⟨E₀,hE₀⟩ := hp₀.2.2.2.2.2
  obtain ⟨E₁,hE₁⟩ := hp₁.2.2.2.2.2
  let K₀ := Metric.closedBall (p i y₀) E₀.width
  let K₁ := Metric.closedBall (p j y₁) E₁.width
  have k₀ : IsCompact K₀ := isCompact_closedBall _ _
  have k₁ : IsCompact K₁ := isCompact_closedBall _ _
  have u₀ : K₀ ⊆ actualNormalExpNativeChartTarget x d n S i.1.val :=
    fun _ q => (E₀.sourceOverlap q).1
  have u₁ : K₁ ⊆ actualNormalExpNativeChartTarget x d n S j.1.val :=
    fun _ q => (E₁.sourceOverlap q).1
  have kp₀ : MapsTo (p i) Q K₀ := by
    intro y hy
    exact Metric.ball_subset_closedBall (hE₀.2.2.2.2.2.1 (hp₀.2.2.2.2.1 hy.1).1)
  have kp₁ : MapsTo (p j) Q K₁ := by
    intro y hy
    exact Metric.ball_subset_closedBall (hE₁.2.2.2.2.2.1 (hp₁.2.2.2.2.1 hy.2).1)
  have f₀ : (⇑H₀) = actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 i K₀ k₀ u₀ :=
    hE₀.2.2.2.2.2.2.1
  have f₁ : (⇑H₁) = actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 j K₁ k₁ u₁ :=
    hE₁.2.2.2.2.2.2.1
  obtain ⟨r,hr,h⟩ := actualNormalIndependentlyChosenCompactOverlapEndpoints
    x d n S hn D7 P g D5 i j K₀ K₁ k₀ k₁ u₀ u₁ Q hQ hiQ hjQ kp₀ kp₁
  refine ⟨r,hr,?_⟩
  intro y hy w hw
  let w' : V2 := C.frame j y ((C.frame i y).symm w)
  have hs (k : (positiveFrameCover x d n S hn D7 P).Index)
      (hk : y ∈ (positiveFrameCover x d n S hn D7 P).source k) :
      y ∈ (extChartAt (M := Sigma) I2 k.1).source := by
    let aσ : Sigma := k.1
    have hc : y ∈ (chartAt V2 aσ).source :=
      ((actualFrameCover x d n S hn D7 P).signedSource_subset
        (actualNormalForm x d n S hn D7 P) k.1 k.2 hk).1.1
    change y ∈ (extChartAt (M := Sigma) I2 aσ).source
    exact Eq.mpr (congrArg (fun T : Set Sigma => y ∈ T) (extChartAt_source I2 aσ)) hc
  let A := actualNormalExpChosenDataOn x d n S g i.1.val K₀ k₀ u₀
  let B := actualNormalExpChosenDataOn x d n S g j.1.val K₁ k₁ u₁
  have ea : H₀ (α₀ y,w) = normalizedExp A (p i y) (A.time/2) (L i y w) := by
    have eq := (congrFun f₀ (α₀ y,w)).trans
      (actualNormalExpChosenSurfaceEndpoint_actual x d n S hn D7 P g D5 i K₀ k₀ u₀ (α₀ y,w))
    change H₀ (α₀ y,w) = normalizedExp A (p i (α₀.symm (α₀ y))) (A.time/2)
      (L i (α₀.symm (α₀ y)) w) at eq
    rw [α₀.left_inv (hs i (hiQ hy))] at eq
    exact eq
  have eb : H₁ (α₁ y,w') = normalizedExp B (p j y) (B.time/2) (L j y w') := by
    have eq := (congrFun f₁ (α₁ y,w')).trans
      (actualNormalExpChosenSurfaceEndpoint_actual x d n S hn D7 P g D5 j K₁ k₁ u₁ (α₁ y,w'))
    change H₁ (α₁ y,w') = normalizedExp B (p j (α₁.symm (α₁ y))) (B.time/2)
      (L j (α₁.symm (α₁ y)) w') at eq
    rw [α₁.left_inv (hs j (hjQ hy))] at eq
    exact eq
  change β₀.symm (e (H₀ (α₀ y,w))) = β₁.symm (e (H₁ (α₁ y,w')))
  rw [ea,eb]
  exact h y hy w hw

#print axioms actualNormalCompactSeedsAgreeOnClosureIntersection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
