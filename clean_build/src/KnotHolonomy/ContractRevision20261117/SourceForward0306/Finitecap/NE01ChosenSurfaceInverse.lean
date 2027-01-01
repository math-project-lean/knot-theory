import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01ChosenPhaseZeroJoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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

/-- Genuine original surface/open frame coordinates sent to actual encoded
ambient base and original GC02 orthogonal GP04 velocity. -/
def actualNormalExpSurfaceInputPair
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : V2 × V2) :
    Coord 4 × Coord 4 :=
  let y := (extChartAt (M := Sigma) I2 i.1).symm z.1
  (actualNormalExpChartEncoding.symm (actualFixedMap x d n S i.1 z.1),
    actualNormalExpChartVelocity x d n S hn D7 P g D5 i y z.2)

theorem actualNormalExpSurfaceInputPair_actual
    (i : (positiveFrameCover x d n S hn D7 P).Index) (z : V2 × V2) :
    let y := (extChartAt (M := Sigma) I2 i.1).symm z.1
    actualNormalExpSurfaceInputPair x d n S hn D7 P g D5 i z =
      (actualNormalExpChartBase x d n S hn D7 P i y,
        actualNormalExpChartVelocity x d n S hn D7 P g D5 i y z.2) := rfl

/-- The exact normalized endpoint function in one actual original
surface chart and the SAME chosen compact native ambient flow. -/
def actualNormalExpChosenSurfaceEndpoint
    (i : (positiveFrameCover x d n S hn D7 P).Index) (K : Set (Coord 4)) (hK : IsCompact K)
    (hU : K ⊆ actualNormalExpNativeChartTarget x d n S i.1.val)
    (z : V2 × V2) : Coord 4 :=
  let A := actualNormalExpChosenDataOn x d n S g i.1.val K hK hU
  let q := actualNormalExpSurfaceInputPair x d n S hn D7 P g D5 i z
  normalizedExp A q.1 (A.time/2) q.2

theorem actualNormalExpChosenSurfaceEndpoint_actual
    (i : (positiveFrameCover x d n S hn D7 P).Index) (K : Set (Coord 4)) (hK : IsCompact K)
    (hU : K ⊆ actualNormalExpNativeChartTarget x d n S i.1.val) (z : V2 × V2) :
    let y := (extChartAt (M := Sigma) I2 i.1).symm z.1
    let A := actualNormalExpChosenDataOn x d n S g i.1.val K hK hU
    actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 i K hK hU z =
      normalizedExp A (actualNormalExpChartBase x d n S hn D7 P i y) (A.time/2)
        (actualNormalExpChartVelocity x d n S hn D7 P g D5 i y z.2) := rfl

/-- Full joint C∞/Fréchet jet of the *exact* normal chart endpoint at
the zero section over y, including the true tangential derivative,
not just the vertical normal fibre. -/
theorem actualNormalExpChosenSurfaceZeroJointJet
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (K : Set (Coord 4)) (hK : IsCompact K)
    (hU : K ⊆ actualNormalExpNativeChartTarget x d n S i.1.val)
    (hInt : actualNormalExpChartBase x d n S hn D7 P i y ∈ interior K) :
    let c := extChartAt (M := Sigma) I2 i.1 y
    let f := actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 i K hK hU
    ContDiffAt ℝ ∞ f (c,0) ∧ f (c,0) = actualNormalExpChartBase x d n S hn D7 P i y ∧
      HasFDerivAt f (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y) (c,0) := by
  intro c f
  let C := positiveFrameCover x d n S hn D7 P
  let a : X := i.1.val
  let e := actualNormalExpChartEncoding
  let aσ : Sigma := i.1
  let α := extChartAt (M := Sigma) I2 aσ
  let β := extChartAt (M := X) I4 a
  let yOf : V2 → Sigma := α.symm
  let p₀ := actualNormalExpChartBase x d n S hn D7 P i y
  let p : V2 → Coord 4 := fun u => e.symm (actualFixedMap x d n S i.1 u)
  let L := actualNormalExpChartVelocity x d n S hn D7 P g D5 i
  let V : V2 × V2 → Coord 4 := fun q => L (yOf q.1) q.2
  let q : V2 × V2 → Coord 4 × Coord 4 := actualNormalExpSurfaceInputPair x d n S hn D7 P g D5 i
  let H := e.symm.toContinuousLinearMap.comp (actualChartTangent x d n S hn D7 P i y)
  let A := actualNormalExpChosenDataOn x d n S g a K hK hU
  let Φ : Coord 4 × Coord 4 → Coord 4 := fun z => normalizedExp A z.1 (A.time/2) z.2
  let τ : V2 × V2 := (c,0)
  have hSrc := (actualFrameCover x d n S hn D7 P).signedSource_subset
    (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  have hyα : y ∈ α.source := by
    change y ∈ (extChartAt (M := Sigma) I2 aσ).source
    rw [extChartAt_source]
    exact hSrc.1.1
  have hc : c ∈ α.target := α.map_source hyα
  have hRead : yOf c = y := α.left_inv hyα
  have haInv : ContMDiffAt I2 I2 ∞ yOf c := by
    have ho : IsOpen α.target := isOpen_extChartAt_target (I := I2) (M := Sigma) aσ
    exact ((contMDiffOn_extChartAt_symm (I := I2) (M := Sigma) (n := ∞) aσ) c hc).contMDiffAt (ho.mem_nhds hc)
  have hIncl : ContMDiffAt I2 I4 ∞ (Subtype.val : Sigma → X) (yOf c) :=
    P.closedSurface.2.2.1.contMDiffAt
  have haFwd : ContMDiffAt I4 I4 ∞ (fun x : X => β x) (yOf c).val := by
    rw [hRead]
    exact contMDiffAt_extChartAt' (I := I4) (n := ∞) hSrc.1.2
  have hInclChart : ContMDiffAt I2 I4 ∞ (fun z : V2 => (yOf z).val) c :=
    hIncl.comp c haInv
  have hchart : ContMDiffAt I2 I4 ∞ (actualFixedMap x d n S i.1) c := by
    change ContMDiffAt I2 I4 ∞ ((fun q : X => β q) ∘ (fun z : V2 => (yOf z).val)) c
    exact haFwd.comp c hInclChart
  have hF : ContDiffAt ℝ ∞ (actualFixedMap x d n S i.1) c :=
    contMDiffAt_iff_contDiffAt.mp hchart
  have hp : ContDiffAt ℝ ∞ p c :=
    e.symm.contDiff.contDiffAt.comp c hF
  have hpDer : HasFDerivAt p H c :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp c
      ((hF.differentiableAt (by simp)).hasFDerivAt)
  have hpc : p c = p₀ := by
    change e.symm (β (yOf c).val) = e.symm (β y.val)
    rw [hRead]
  have hq0 : q τ = (p₀,0) := by
    change (p c, L (yOf c) 0) = (p₀,0)
    rw [hpc,hRead,map_zero]
  have hVel0 : ContMDiffAt ((I2).prod I2) I4 ∞
      (fun z : Sigma × V2 => actualAmbientChange x d n S i.1 z.1
        (actualOrthogonalRepresentative x d n S hn D7 P g D5 z.1 ((C.frame i z.1).symm z.2))) (y,0) := by
    have hOpen : IsOpen (C.source i ×ˢ (univ : Set V2)) :=
      (C.source_open i).prod isOpen_univ
    have hl : (y,(0:V2)) ∈ C.source i ×ˢ (univ : Set V2) := ⟨hy,mem_univ _⟩
    exact ((actualOrthogonalRepresentative_chart_smooth x d n S hn D7 P g D5 i) _ hl).contMDiffAt
      (hOpen.mem_nhds hl)
  have hfirst : ContMDiffAt 𝓘(ℝ, V2 × V2) I2 ∞ (fun z : V2 × V2 => z.1) τ :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hm1 : ContMDiffAt 𝓘(ℝ, V2 × V2) I2 ∞
      (fun z : V2 × V2 => yOf z.1) τ :=
    haInv.comp τ hfirst
  have hm2 : ContMDiffAt 𝓘(ℝ, V2 × V2) I2 ∞ (fun z : V2 × V2 => z.2) τ :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have hZ : ContMDiffAt 𝓘(ℝ, V2 × V2) ((I2).prod I2) ∞
      (fun z : V2 × V2 => (yOf z.1,z.2)) τ := hm1.prodMk hm2
  let M : V2 × V2 → V4 := fun z => actualAmbientChange x d n S i.1 (yOf z.1)
    (actualOrthogonalRepresentative x d n S hn D7 P g D5 (yOf z.1)
      ((C.frame i (yOf z.1)).symm z.2))
  have hM0 : ContMDiffAt 𝓘(ℝ, V2 × V2) I4 ∞ M τ := by
    have hv := hVel0
    rw [← hRead] at hv
    exact hv.comp τ hZ
  have hM : ContDiffAt ℝ ∞ M τ := contMDiffAt_iff_contDiffAt.mp hM0
  have hV : ContDiffAt ℝ ∞ V τ :=
    e.symm.contDiff.contDiffAt.comp τ hM
  have hpq : ContDiffAt ℝ ∞ (fun z : V2 × V2 => p z.1) τ :=
    ContDiffAt.comp (f := (Prod.fst : V2 × V2 → V2)) (g := p) τ hp contDiffAt_fst
  have hqs : ContDiffAt ℝ ∞ q τ := hpq.prodMk hV
  have hvPart : HasFDerivAt (fun w => V (c,w)) (L y) 0 := by
    change HasFDerivAt (fun w => L (yOf c) w) (L y) 0
    rw [hRead]
    exact (L y).hasFDerivAt
  have hvZero : HasFDerivAt (fun u => V (u,0)) (0 : V2 →L[ℝ] Coord 4) c := by
    have hv : (fun u : V2 => V (u,0)) = (fun _ => (0 : Coord 4)) := by
      funext u
      exact (L (yOf u)).map_zero
    rw [hv]
    exact hasFDerivAt_const _ _
  have hvDer : HasFDerivAt V ((0 : V2 →L[ℝ] Coord 4).coprod (L y)) τ :=
    fullFDerivAt_of_partials (hV.differentiableAt (by simp)) hvZero hvPart
  let H' := H.comp (ContinuousLinearMap.fst ℝ V2 V2)
  have hFstDer : HasFDerivAt (Prod.fst : V2 × V2 → V2) (ContinuousLinearMap.fst ℝ V2 V2) τ :=
    (ContinuousLinearMap.fst ℝ V2 V2).hasFDerivAt
  have hpDer' : HasFDerivAt (fun z : V2 × V2 => p z.1) H' τ :=
    HasFDerivAt.comp (f := (Prod.fst : V2 × V2 → V2)) (g := p) (g' := H) τ hpDer hFstDer
  have hqDer : HasFDerivAt q (H'.prod ((0 : V2 →L[ℝ] Coord 4).coprod (L y))) τ :=
    hpDer'.prodMk hvDer
  obtain ⟨hΦ,hΦ0,hΦder⟩ := actualNormalExpChosenPhaseZeroJointJet x d n S g a K hK hU p₀ hInt
  have hcΦ : ContDiffAt ℝ ∞ Φ (q τ) := hq0.symm ▸ hΦ
  have hdΦ : HasFDerivAt Φ ((ContinuousLinearMap.id ℝ (Coord 4)).coprod
      (ContinuousLinearMap.id ℝ (Coord 4))) (q τ) := hq0.symm ▸ hΦder
  have hD := hdΦ.comp τ hqDer
  have heq : (((ContinuousLinearMap.id ℝ (Coord 4)).coprod (ContinuousLinearMap.id ℝ (Coord 4))).comp
      (H'.prod ((0 : V2 →L[ℝ] Coord 4).coprod (L y)))) =
        actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,w⟩
    change H u + (0 + L y w) = H u + L y w
    rw [zero_add]
  refine ⟨hcΦ.comp τ hqs, ?_, heq ▸ hD⟩
  change Φ (q τ) = p₀
  rw [hq0]
  exact hΦ0

/-- Actual C∞ local inverse near an original zero-section point for
the same chosen compact original normal endpoint, not a phase/endpoints
placeholder. The forward map is exactly literal normalizedExp. -/
theorem actualNormalExpChosenSurfaceLocalInverse
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (K : Set (Coord 4)) (hK : IsCompact K)
    (hU : K ⊆ actualNormalExpNativeChartTarget x d n S i.1.val)
    (hInt : actualNormalExpChartBase x d n S hn D7 P i y ∈ interior K) :
    let c := extChartAt (M := Sigma) I2 i.1 y
    let p := actualNormalExpChartBase x d n S hn D7 P i y
    let f := actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 i K hK hU
    ∃ H : OpenPartialHomeomorph (V2 × V2) (Coord 4),
      (c,0) ∈ H.source ∧ p ∈ H.target ∧ (⇑H = f) ∧
        ContDiffAt ℝ ∞ (⇑H) (c,0) ∧ ContDiffAt ℝ ∞ (⇑H.symm) p ∧ H.symm p = (c,0) := by
  intro c p f
  obtain ⟨hf,hz,hD⟩ := actualNormalExpChosenSurfaceZeroJointJet
    x d n S hn D7 P g D5 i y hy K hK hU hInt
  let B := actualNormalExpFullZeroBlockEquiv x d n S hn D7 P g D5 i y hy
  have hB : HasFDerivAt f B.toContinuousLinearMap (c,0) := by
    rw [show B.toContinuousLinearMap = actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y from
      actualNormalExpFullZeroBlockEquiv_exact x d n S hn D7 P g D5 i y hy]
    exact hD
  have hnonzero : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let H := ContDiffAt.toOpenPartialHomeomorph f hf hB hnonzero
  have Hcoe : ⇑H = f := hf.toOpenPartialHomeomorph_coe hB hnonzero
  have hsource : (c,0) ∈ H.source := hf.mem_toOpenPartialHomeomorph_source hB hnonzero
  have htarget : f (c,0) ∈ H.target := hf.image_mem_toOpenPartialHomeomorph_target hB hnonzero
  have Hinv : ContDiffAt ℝ ∞ (⇑H.symm) (f (c,0)) := hf.to_localInverse hB hnonzero
  have H0 : H.symm (f (c,0)) = (c,0) := hf.localInverse_apply_image hB hnonzero
  have e0 : f (c,0) = p := hz
  refine ⟨H,hsource,e0 ▸ htarget,Hcoe,?_,e0 ▸ Hinv,e0 ▸ H0⟩
  rw [Hcoe]
  exact hf

#print axioms actualNormalExpChosenSurfaceEndpoint_actual
#print axioms actualNormalExpChosenSurfaceZeroJointJet
#print axioms actualNormalExpChosenSurfaceLocalInverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
