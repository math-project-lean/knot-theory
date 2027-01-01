import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01PhysicalSquareCoercivityJoint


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
local instance cp030GlueAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp030GlueAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp030GlueAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp030GlueAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp030GlueAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp030GlueAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

/-- Raw coordinates in the one actual CP025 selected positive chart.
The second coordinate is the original GP04 normal frame applied to the
very same physical quotient input. -/
def actualNormalCompactSeedCoordinate (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (y : Sigma) (q : physicalNormalFiber x d n S y) : V2 × V2 :=
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  (extChartAt (M := Sigma) I2 aσ y, (positiveFrameCover x d n S hn D7 P).frame i y q)

/-- Actual original X endpoint of the retained CP025 forward map. -/
def actualNormalCompactSeedEndpoint (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (y : Sigma) (q : physicalNormalFiber x d n S y) : X :=
  let a : X := v.val.frameIndex.1.val
  (extChartAt (M := X) I4 a).symm
    (actualNormalExpChartEncoding (v.val.inverseChart
      (actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q)))

/-- At every point of the actual compact inner closure, the original
retained forward chart fixes the zero section as an actual point of X,
with its exact C∞ zero jet and original full block derivative. -/
theorem actualNormalCompactSeedZeroChart (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (y : Sigma) (hy : y ∈ closure v.val.innerOpen) :
    let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y 0
    let H := v.val.inverseChart
    ContDiffAt ℝ ∞ (⇑H) z ∧
      HasFDerivAt (⇑H) (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 v.val.frameIndex y) z ∧
      actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y 0 = y.val := by
  intro z H
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  let p := actualNormalExpChartBase x d n S hn D7 P i
  have hi : y ∈ C.source i := v.property.2.2.2.1 hy
  obtain ⟨E,hE⟩ := v.property.2.2.2.2.2
  let K := Metric.closedBall (p c) E.width
  have hK : IsCompact K := isCompact_closedBall _ _
  have hU : K ⊆ actualNormalExpNativeChartTarget x d n S i.1.val :=
    fun _ q => (E.sourceOverlap q).1
  have hiK : p y ∈ interior K := Metric.ball_subset_interior_closedBall
    (hE.2.2.2.2.2.1 (v.property.2.2.2.2.1 hy).1)
  have hf : (⇑H) = actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 i K hK hU :=
    hE.2.2.2.2.2.2.1
  obtain ⟨hsm,hval,hder⟩ := actualNormalExpChosenSurfaceZeroJointJet x d n S hn D7 P g D5
    i y hi K hK hU hiK
  have ez : z = (α y,(0 : V2)) := by
    change (α y,C.frame i y 0) = (α y,0)
    simp only [map_zero]
  have eq : H z = p y := (congrFun hf z).trans (by rw [ez]; exact hval)
  have hyβ : y.val ∈ β.source := by
    change y.val ∈ (extChartAt (M := X) I4 (i.1.val : X)).source
    rw [extChartAt_source]
    exact ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hi).1.2
  refine ⟨?_,?_,?_⟩
  · rw [hf,ez]
    exact hsm
  · rw [hf,ez]
    exact hder
  · change β.symm (actualNormalExpChartEncoding (H z)) = y.val
    rw [eq]
    change β.symm (actualNormalExpChartEncoding (actualNormalExpChartEncoding.symm (β y.val))) = y.val
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact β.left_inv hyβ

/-- A positive *physical squared* buffer for the whole retained inverse
source. This is the same local inverse and strong coordinate readback. -/
theorem actualNormalCompactSeedPhysicalInverseBuffer (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closure v.val.innerOpen,
      ∀ q : physicalNormalFiber x d n S y,
        actualNormalPhysicalSq x d n S hn D7 P g D5 y q < r →
          let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q
          let H := v.val.inverseChart
          z ∈ H.source ∧ H z ∈ H.target ∧ H.symm (H z) = z := by
  obtain ⟨ε,hε,_,hI⟩ := actualNormalCompactSeedUniformInverseReadback x d n S hn D7 P g D5 c v
  obtain ⟨m,hm,hraw⟩ := actualNormalCompactSeedPhysicalSmallToRaw x d n S hn D7 P g D5 c v
  refine ⟨m * ε^2,mul_pos hm (pow_pos hε 2),?_⟩
  intro y hy q hq
  exact hI y hy _ (hraw ε hε y hy q hq)

/-- The actual overlap buffer for the ordered independently chosen pair,
measured in the frame-free physical squared length of the same q. -/
theorem actualNormalCompactSeedsPhysicalAgreement (c c' : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (v' : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c') :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closure v.val.innerOpen ∩ closure v'.val.innerOpen,
      ∀ q : physicalNormalFiber x d n S y,
        actualNormalPhysicalSq x d n S hn D7 P g D5 y q < r →
          actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y q =
            actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c' v' y q := by
  obtain ⟨ε,hε,hagree⟩ := actualNormalCompactSeedsAgreeOnClosureIntersection x d n S hn D7 P g D5 c c' v v'
  obtain ⟨m,hm,hraw⟩ := actualNormalCompactSeedPhysicalSmallToRaw x d n S hn D7 P g D5 c v
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let j := v'.val.frameIndex
  refine ⟨m * ε^2,mul_pos hm (pow_pos hε 2),?_⟩
  intro y hy q hq
  let w := C.frame i y q
  have hw : ‖w‖ < ε := hraw ε hε y hy.1 q hq
  have h := hagree y hy w hw
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let α' := extChartAt (M := Sigma) I2 (j.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  let β' := extChartAt (M := X) I4 (j.1.val : X)
  let e := actualNormalExpChartEncoding
  change β.symm (e (v.val.inverseChart (α y,w))) =
    β'.symm (e (v'.val.inverseChart (α' y,C.frame j y ((C.frame i y).symm w)))) at h
  rw [show (C.frame i y).symm w = q from (C.frame i y).symm_apply_apply q] at h
  exact h

private theorem cp030_positiveFiniteLowerBound {J : Type*} (T : Finset J) (f : J → ℝ)
    (hf : ∀ i ∈ T, 0 < f i) : ∃ r : ℝ, 0 < r ∧ ∀ i ∈ T, r ≤ f i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | insert a T ha ih =>
    obtain ⟨r,hr,h⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    let s := min r (f a)
    refine ⟨s,lt_min hr (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

/-- One global physical squared radius for the true finite CP025 cover.
The endpoint is selected from an actual positive open patch, and all
applicable retained inverse patches (including their compact closure
points) give exactly the same point of X with their genuine inverse
source and coordinate readback. The exact zero section and all local
zero jets are retained. No global injectivity is claimed. -/
theorem actualNormalFinitePhysicalEndpointGlue :
    ∃ (centers : Finset Sigma)
      (patch : ∀ c : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
      (r : ℝ) (pick : Sigma → Sigma)
      (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X),
      0 < r ∧
      (∀ y : Sigma, pick y ∈ centers ∧ y ∈ (patch (pick y)).val.innerOpen) ∧
      (∀ (y : Sigma) (q : physicalNormalFiber x d n S y),
        endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 (pick y) (patch (pick y)) y q) ∧
      (∀ y : Sigma, endpoint y 0 = y.val) ∧
      ∀ (c : Sigma), c ∈ centers → ∀ y ∈ closure (patch c).val.innerOpen,
        ∀ q : physicalNormalFiber x d n S y,
          actualNormalPhysicalSq x d n S hn D7 P g D5 y q < r →
            let v := patch c
            let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q
            let H := v.val.inverseChart
            endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y q ∧
              z ∈ H.source ∧ H z ∈ H.target ∧ H.symm (H z) = z := by
  classical
  obtain ⟨centers,patch,cover,_⟩ := actualNormalFiniteCompactInverseSeedCover x d n S hn D7 P g D5
  choose B hB readB using (fun c : Sigma =>
    actualNormalCompactSeedPhysicalInverseBuffer x d n S hn D7 P g D5 c (patch c))
  choose F hF readF using (fun cc : Sigma × Sigma =>
    actualNormalCompactSeedsPhysicalAgreement x d n S hn D7 P g D5 cc.1 cc.2 (patch cc.1) (patch cc.2))
  obtain ⟨rB,hrB,hBound⟩ := cp030_positiveFiniteLowerBound centers B (fun c _ => hB c)
  obtain ⟨rF,hrF,hAgree⟩ := cp030_positiveFiniteLowerBound (centers.product centers) F (fun cc _ => hF cc)
  let r := min rB rF
  let pick := fun y : Sigma => Classical.choose (cover y)
  have hpick (y : Sigma) : pick y ∈ centers ∧ y ∈ (patch (pick y)).val.innerOpen :=
    Classical.choose_spec (cover y)
  let endpoint (y : Sigma) (q : physicalNormalFiber x d n S y) : X :=
    actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 (pick y) (patch (pick y)) y q
  refine ⟨centers,patch,r,pick,endpoint,lt_min hrB hrF,hpick,fun _ _ => rfl,?_,?_⟩
  · intro y
    exact (actualNormalCompactSeedZeroChart x d n S hn D7 P g D5 (pick y) (patch (pick y)) y
      (subset_closure (hpick y).2)).2.2
  · intro c hc y hy q hq
    have hp : y ∈ closure (patch (pick y)).val.innerOpen := subset_closure (hpick y).2
    have hcc : (pick y,c) ∈ centers.product centers :=
      Finset.mem_product.mpr ⟨(hpick y).1,hc⟩
    have b : actualNormalPhysicalSq x d n S hn D7 P g D5 y q < B c :=
      hq.trans_le ((min_le_left _ _).trans (hBound c hc))
    have f : actualNormalPhysicalSq x d n S hn D7 P g D5 y q < F (pick y,c) :=
      hq.trans_le ((min_le_right _ _).trans (hAgree _ hcc))
    exact ⟨readF (pick y,c) y ⟨hp,hy⟩ q f,readB c y hy q b⟩

#print axioms actualNormalCompactSeedZeroChart
#print axioms actualNormalCompactSeedPhysicalInverseBuffer
#print axioms actualNormalCompactSeedsPhysicalAgreement
#print axioms actualNormalFinitePhysicalEndpointGlue
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
