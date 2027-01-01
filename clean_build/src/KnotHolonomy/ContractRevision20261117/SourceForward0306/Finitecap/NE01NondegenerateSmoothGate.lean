import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01FiniteGlobalInjectivity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps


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
local instance cp033SmoothAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp033SmoothAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp033SmoothAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp033SmoothAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp033SmoothAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp033SmoothAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

private theorem cp033_open_inter_preimage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {U : Set A} {V : Set B} {f : A → B} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ z ∈ U, ContinuousAt f z) : IsOpen (U ∩ f ⁻¹' V) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact Filter.inter_mem (hU.mem_nhds hz.1) ((hf z hz.1).eventually (hV.mem_nhds hz.2))

private theorem cp033_signedChartSource
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    y ∈ (extChartAt (M := Sigma) I2 (i.1 : Sigma)).source := by
  let aσ : Sigma := i.1
  have hc : y ∈ (chartAt V2 aσ).source :=
    ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hi).1.1
  change y ∈ (extChartAt (M := Sigma) I2 aσ).source
  exact Eq.mpr (congrArg (fun U : Set Sigma => y ∈ U) (extChartAt_source I2 aσ)) hc

/-- Smoothness of the literal phase inputs also at nonzero raw w.
The original signed frame and both real charts remain fixed. -/
theorem actualNormalExpSurfaceInputPair_contDiffAt
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : V2 × V2)
    (hz : z.1 ∈ (extChartAt (M := Sigma) I2 (i.1 : Sigma)).target)
    (hy : (extChartAt (M := Sigma) I2 (i.1 : Sigma)).symm z.1 ∈
      (positiveFrameCover x d n S hn D7 P).source i) :
    ContDiffAt ℝ ∞ (actualNormalExpSurfaceInputPair x d n S hn D7 P g D5 i) z := by
  let C := positiveFrameCover x d n S hn D7 P
  let aσ : Sigma := i.1
  let a : X := i.1.val
  let α := extChartAt (M := Sigma) I2 aσ
  let β := extChartAt (M := X) I4 a
  let e := actualNormalExpChartEncoding
  let y : Sigma := α.symm z.1
  let yOf : V2 → Sigma := α.symm
  have hαO : IsOpen α.target := isOpen_extChartAt_target (I := I2) (M := Sigma) aσ
  have ha : ContMDiffAt I2 I2 ∞ yOf z.1 :=
    ((contMDiffOn_extChartAt_symm (I := I2) (M := Sigma) (n := ∞) aσ) z.1 hz).contMDiffAt
      (hαO.mem_nhds hz)
  have hs := (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  have hb : ContMDiffAt I4 I4 ∞ (fun q : X => β q) y.val :=
    contMDiffAt_extChartAt' (I := I4) (n := ∞) hs.1.2
  have hinc : ContMDiffAt I2 I4 ∞ (Subtype.val : Sigma → X) y :=
    P.closedSurface.2.2.1.contMDiffAt
  have hchart : ContMDiffAt I2 I4 ∞ (actualFixedMap x d n S i.1) z.1 := by
    change ContMDiffAt I2 I4 ∞ ((fun q : X => β q) ∘ (fun u : V2 => (yOf u).val)) z.1
    exact hb.comp z.1 (hinc.comp z.1 ha)
  have hpU : ContDiffAt ℝ ∞ (fun u : V2 => e.symm (actualFixedMap x d n S i.1 u)) z.1 :=
    e.symm.contDiff.contDiffAt.comp z.1 (contMDiffAt_iff_contDiffAt.mp hchart)
  have hp : ContDiffAt ℝ ∞ (fun q : V2 × V2 => e.symm (actualFixedMap x d n S i.1 q.1)) z :=
    ContDiffAt.comp (f := Prod.fst) (g := fun u : V2 => e.symm (actualFixedMap x d n S i.1 u)) z hpU contDiffAt_fst
  have hVel : ContMDiffAt ((I2).prod I2) I4 ∞
      (fun q : Sigma × V2 => actualAmbientChange x d n S i.1 q.1
        (actualOrthogonalRepresentative x d n S hn D7 P g D5 q.1 ((C.frame i q.1).symm q.2))) (y,z.2) := by
    have ho : IsOpen (C.source i ×ˢ (univ : Set V2)) := (C.source_open i).prod isOpen_univ
    have hmem : (y,z.2) ∈ C.source i ×ˢ (univ : Set V2) := ⟨hy,mem_univ _⟩
    exact ((actualOrthogonalRepresentative_chart_smooth x d n S hn D7 P g D5 i) _ hmem).contMDiffAt
      (ho.mem_nhds hmem)
  have hfst : ContMDiffAt 𝓘(ℝ, V2 × V2) I2 ∞ (fun q : V2 × V2 => q.1) z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hsnd : ContMDiffAt 𝓘(ℝ, V2 × V2) I2 ∞ (fun q : V2 × V2 => q.2) z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have hZ : ContMDiffAt 𝓘(ℝ, V2 × V2) ((I2).prod I2) ∞
      (fun q : V2 × V2 => (yOf q.1,q.2)) z := (ha.comp z hfst).prodMk hsnd
  let M : V2 × V2 → V4 := fun q => actualAmbientChange x d n S i.1 (yOf q.1)
    (actualOrthogonalRepresentative x d n S hn D7 P g D5 (yOf q.1) ((C.frame i (yOf q.1)).symm q.2))
  have hM : ContMDiffAt 𝓘(ℝ, V2 × V2) I4 ∞ M z := hVel.comp z hZ
  have hv : ContDiffAt ℝ ∞ (fun q : V2 × V2 => e.symm (M q)) z :=
    e.symm.contDiff.contDiffAt.comp z (contMDiffAt_iff_contDiffAt.mp hM)
  exact hp.prodMk hv

/-- Genuine open non-zero smooth phase-time domain of the same
retained compact H. It contains the full compact patch zero section.
It is not inferred merely from ContDiffAt at zero or from the
topological OpenPartialHomeomorph type. -/
theorem actualNormalCompactSeedSmoothOpen
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) :
    let α := extChartAt (M := Sigma) I2 (v.val.frameIndex.1 : Sigma)
    let H := v.val.inverseChart
    ∃ O : Set (V2 × V2), IsOpen O ∧ O ⊆ H.source ∧
      (∀ y ∈ closure v.val.innerOpen, (α y,(0 : V2)) ∈ O) ∧ ContDiffOn ℝ ∞ (⇑H) O := by
  intro α H
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let a : X := i.1.val
  let p := actualNormalExpChartBase x d n S hn D7 P i
  obtain ⟨E,hE⟩ := v.property.2.2.2.2.2
  let K := Metric.closedBall (p c) E.width
  have hK : IsCompact K := isCompact_closedBall _ _
  have hU : K ⊆ actualNormalExpNativeChartTarget x d n S a :=
    fun _ q => (E.sourceOverlap q).1
  have hf : (⇑H) = actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 i K hK hU :=
    hE.2.2.2.2.2.2.1
  let A := actualNormalExpChosenDataOn x d n S g a K hK hU
  let A4 : GC04Data A := actualNormalExpChosenGC04On x d n S g a K hK hU
  let T := A.time/2
  let V : Set (Phase 4 × ℝ) := Metric.thickening A.radius (phaseZero K) ×ˢ Ioo (-A.time) A.time
  let Z : Coord 4 × Coord 4 → Phase 4 × ℝ := fun z => ((z.1,T⁻¹ • z.2),T)
  let q := actualNormalExpSurfaceInputPair x d n S hn D7 P g D5 i
  let Y : V2 × V2 → Sigma := fun z => α.symm z.1
  let U₀ : Set (V2 × V2) := Prod.fst ⁻¹' α.target
  let U₁ := U₀ ∩ Y ⁻¹' C.source i
  let W := (U₁ ∩ H.source) ∩ (Z ∘ q) ⁻¹' V
  have hV : IsOpen V := Metric.isOpen_thickening.prod isOpen_Ioo
  have hZ : ContDiff ℝ ∞ Z := by unfold Z; fun_prop
  have hU₀ : IsOpen U₀ := (isOpen_extChartAt_target (I := I2) (M := Sigma) aσ).preimage continuous_fst
  have hY (z : V2 × V2) (hz : z ∈ U₀) : ContinuousAt Y z := by
    have hα : ContinuousAt (⇑α.symm) z.1 := continuousAt_extChartAt_symm'' hz
    exact ContinuousAt.comp (f := Prod.fst) (g := ⇑α.symm) hα continuousAt_fst
  have hU₁ : IsOpen U₁ := cp033_open_inter_preimage hU₀ (C.source_open i) hY
  have hq (z : V2 × V2) (hz : z ∈ U₁) : ContDiffAt ℝ ∞ q z :=
    actualNormalExpSurfaceInputPair_contDiffAt x d n S hn D7 P g D5 i z hz.1 hz.2
  have hI (z : V2 × V2) (hz : z ∈ U₁) : ContDiffAt ℝ ∞ (Z ∘ q) z :=
    hZ.contDiffAt.comp z (hq z hz)
  have hW : IsOpen W := cp033_open_inter_preimage (hU₁.inter H.open_source) hV
    (fun z hz => (hI z hz.1).continuousAt)
  refine ⟨W,hW,fun _ hz => hz.1.2,?_,?_⟩
  · intro y hy
    have hi : y ∈ C.source i := v.property.2.2.2.1 hy
    have hs : y ∈ α.source := cp033_signedChartSource x d n S hn D7 P i y hi
    have hpK : p y ∈ K := Metric.ball_subset_closedBall (hE.2.2.2.2.2.1 (v.property.2.2.2.2.1 hy).1)
    have hq0 : q (α y,0) = (p y,0) := by
      change (p (α.symm (α y)), actualNormalExpChartVelocity x d n S hn D7 P g D5 i (α.symm (α y)) 0) =
        (p y,0)
      rw [α.left_inv hs,map_zero]
    have hz : Z (q (α y,0)) ∈ V := by
      rw [hq0]
      change (p y,T⁻¹ • (0 : Coord 4)) ∈ Metric.thickening A.radius (phaseZero K) ∧
        T ∈ Ioo (-A.time) A.time
      rw [smul_zero]
      exact ⟨Metric.self_subset_thickening A.radius_pos _ ⟨p y,hpK,rfl⟩,
        by constructor <;> dsimp [T] <;> linarith [A.time_pos]⟩
    have x1 : (α y,(0 : V2)) ∈ U₀ := α.map_source hs
    have x2 : Y (α y,0) ∈ C.source i := by
      change α.symm (α y) ∈ C.source i
      rw [α.left_inv hs]
      exact hi
    exact ⟨⟨⟨x1,x2⟩,(v.property.2.2.2.2.1 hy).2⟩,hz⟩
  · intro z hz
    have hphase : (Z ∘ q) z ∈ V := hz.2
    have hP : ContDiffAt ℝ ∞ (fun t : Phase 4 × ℝ => (A.flow t.1 t.2).1) ((Z ∘ q) z) :=
      (A4.joint_smooth.fst _ hphase).contDiffAt (hV.mem_nhds hphase)
    have h := hP.comp z (hI z hz.1.1)
    rw [hf]
    exact h.contDiffWithinAt

/-- On an actual open region containing the entire compact patch zero
section, the full derivative of the same retained forward H is
everywhere invertible and the same H is C∞. -/
theorem actualNormalCompactSeedNondegenerateOpen
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) :
    let α := extChartAt (M := Sigma) I2 (v.val.frameIndex.1 : Sigma)
    let H := v.val.inverseChart
    ∃ O : Set (V2 × V2), IsOpen O ∧ O ⊆ H.source ∧
      (∀ y ∈ closure v.val.innerOpen, (α y,(0 : V2)) ∈ O) ∧
      ContDiffOn ℝ ∞ (⇑H) O ∧ ∀ z ∈ O, (fderiv ℝ (⇑H) z).IsInvertible := by
  intro α H
  obtain ⟨U,hU,hsub,hzero,hsm⟩ := actualNormalCompactSeedSmoothOpen x d n S hn D7 P g D5 c v
  let F := fderiv ℝ (⇑H)
  let I : Set ((V2 × V2) →L[ℝ] Coord 4) := {D | D.IsInvertible}
  let O := U ∩ F ⁻¹' I
  have hI : IsOpen I := ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hc : ContinuousOn F U := hsm.continuousOn_fderiv_of_isOpen hU (by simp)
  have hO : IsOpen O := cp033_open_inter_preimage hU hI (fun z hz =>
    (hc z hz).continuousAt (hU.mem_nhds hz))
  refine ⟨O,hO,fun _ hz => hsub hz.1,?_,hsm.mono inter_subset_left,fun _ hz => hz.2⟩
  intro y hy
  have hi := v.property.2.2.2.1 hy
  have hz0 : actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y 0 = (α y,(0 : V2)) := by
    change (α y,(positiveFrameCover x d n S hn D7 P).frame v.val.frameIndex y 0) = (α y,0)
    simp only [map_zero]
  have hder : HasFDerivAt (⇑H)
      (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 v.val.frameIndex y) (α y,0) :=
    hz0 ▸ (actualNormalCompactSeedZeroChart x d n S hn D7 P g D5 c v y hy).2.1
  refine ⟨hzero y hy,?_⟩
  change (fderiv ℝ (⇑H) (α y,0)).IsInvertible
  rw [hder.fderiv,← actualNormalExpFullZeroBlockEquiv_exact x d n S hn D7 P g D5 v.val.frameIndex y hi]
  exact ContinuousLinearMap.isInvertible_equiv

#print axioms actualNormalExpSurfaceInputPair_contDiffAt
#print axioms actualNormalCompactSeedSmoothOpen
#print axioms actualNormalCompactSeedNondegenerateOpen
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
