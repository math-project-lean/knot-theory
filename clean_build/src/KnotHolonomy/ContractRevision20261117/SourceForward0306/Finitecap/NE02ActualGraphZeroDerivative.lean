import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualSmoothScalingHomotopy


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02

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
local instance cp040JetBAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp040JetBAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp040JetBAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp040JetBAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp040JetBAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp040JetBAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open NE01 GC03 GC04 Filter
open scoped Topology
local notation "P₀" => GP03.actual x d n S hn D7
local notation "U₀" => actualOriginalTubeCore x d n S hn D7 g D5
local notation "Cₚ" => positiveFrameCover x d n S hn D7 P₀
local notation "σ₀" => actualOriginalNormalSection x d n S hn D7

/-- The actual original section in the literal retained CP037 physical
frame over the unchanged extended Sigma chart. -/
def actualNormalGraphPatchCoefficient (c : Sigma) (a : V2) : V2 :=
  let i := ((U₀).patch c).val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let y := α.symm a
  (Cₚ).frame i y (σ₀ y)

/-- Both graph maps in original charts, at the same physical zero. -/
def actualNormalGraphPatchAmbient (c : Sigma) (t : ℝ) (a : V2) : V4 :=
  let i := ((U₀).patch c).val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  β (actualScaledNormalGraph x d n S hn D7 g D5 t (α.symm a))

/-- The literal original scaled graph jet along the same retained
chart at the original TE09 zero, before orientation transport. -/
theorem actualNormalGraphPatchAmbient_hasFDerivAt_zero
    (c : Sigma) (hc : c ∈ (U₀).centers) (t : ℝ) (y : Sigma)
    (hy : y ∈ ((U₀).patch c).val.innerOpen)
    (hz : y ∈ (TE09.actual x d n S hn D7).2.zeros)
    (hg : ∀ z : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t z) :
    let v := (U₀).patch c
    let i := v.val.frameIndex
    let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
    let γ := actualNormalGraphPatchCoefficient x d n S hn D7 g D5 c
    let B := actualNormalExpFullZeroBlock x d n S hn D7 P₀ g D5 i y
    let A := (ContinuousLinearMap.id ℝ V2).prod (t • fderiv ℝ γ (α y))
    HasFDerivAt (actualNormalGraphPatchAmbient x d n S hn D7 g D5 c t)
      (actualNormalExpChartEncoding.toContinuousLinearMap.comp (B.comp A)) (α y) := by
  dsimp only
  letI : CompactSpace Sigma := (GP031067.actual_closed_surface_law x d n S).1
  letI : T2Space Sigma := GP031054.originalSigmaHausdorff x d S.completion
  let v := (U₀).patch c
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let α := extChartAt (M := Sigma) I2 aσ
  let β := extChartAt (M := X) I4 (aσ.val : X)
  let a := α y
  let e := actualNormalExpChartEncoding
  let γ := actualNormalGraphPatchCoefficient x d n S hn D7 g D5 c
  let A := (ContinuousLinearMap.id ℝ V2).prod (t • fderiv ℝ γ a)
  let K := actualNormalExpFullZeroBlock x d n S hn D7 P₀ g D5 i y
  let F := actualNormalTubePatchForward x d n S hn D7 P₀ g D5 c v (U₀).endpoint
  let Q : V2 → V2 × V2 := fun b => (b,t • γ b)
  let H := v.val.inverseChart
  let G := actualScaledNormalGraph x d n S hn D7 g D5 t
  have hi : y ∈ (Cₚ).source i := v.property.2.2.2.1 (subset_closure hy)
  have hsrc₀ : y ∈ (chartAt V2 aσ).source :=
    ((actualFrameCover x d n S hn D7 P₀).signedSource_subset
      (actualNormalForm x d n S hn D7 P₀) i.1 i.2 hi).1.1
  have hsrc : y ∈ α.source :=
    Eq.mpr (congrArg (fun T : Set Sigma => y ∈ T) (extChartAt_source I2 aσ)) hsrc₀
  have ha : a ∈ α.target := α.map_source hsrc
  have hay : α.symm a = y := α.left_inv hsrc
  have hσ : σ₀ y = 0 := ((TE09.actual x d n S hn D7).2.mem_zeros y).mp hz
  have hγ₀ : γ a = 0 := by
    change (Cₚ).frame i (α.symm a) (σ₀ (α.symm a)) = 0
    rw [hay,hσ,map_zero]
  have hα' : ContMDiffAt I2 I2 ∞ (⇑α.symm) a :=
    (contMDiffOn_extChartAt_symm (I := I2) (M := Sigma) (n := ∞) aσ a ha).contMDiffAt
      ((isOpen_extChartAt_target (I := I2) (M := Sigma) aσ).mem_nhds ha)
  let coefficient : Sigma → V2 := fun z => (Cₚ).frame i z (σ₀ z)
  have hs : ContMDiffAt I2 I2 ∞ coefficient y :=
    actualOriginalNormalSection_frame_contMDiffAt x d n S hn D7 i y hi
  have hso : ContMDiffAt I2 I2 ∞ coefficient (α.symm a) := hay.symm ▸ hs
  have hγ : ContDiffAt ℝ ∞ γ a := contMDiffAt_iff_contDiffAt.mp (hso.comp a hα')
  have hγd : HasFDerivAt γ (fderiv ℝ γ a) a :=
    (hγ.differentiableAt (by simp)).hasFDerivAt
  have hQ : HasFDerivAt Q A a := (hasFDerivAt_id a).prodMk (hγd.fun_const_smul t)
  have hQ₀ : Q a = actualNormalCompactSeedCoordinate x d n S hn D7 P₀ g D5 c v y 0 := by
    change (a,t • γ a) = (a,(Cₚ).frame i y 0)
    rw [hγ₀,smul_zero,map_zero]
  have hcert := actualOriginalTubeCore_certified x d n S hn D7 g D5
  have hzero : actualNormalTubeZeroChartLaw x d n S hn D7 P₀ g D5 (U₀) :=
    hcert.2.2.2.2.2.2.2.2.2.2.2
  have hHd : HasFDerivAt (⇑H) K (Q a) := by
    rw [hQ₀]
    exact (hzero c hc y (subset_closure hy)).1
  have hHcomp : HasFDerivAt ((⇑H) ∘ Q) (K.comp A) a := hHd.comp a hQ
  have hEcomp : HasFDerivAt (fun b : V2 => e (H (Q b)))
      (e.toContinuousLinearMap.comp (K.comp A)) a := e.toContinuousLinearMap.hasFDerivAt.comp a hHcomp
  have hforward : actualNormalTubeForwardLaw x d n S hn D7 P₀ g D5 (U₀) :=
    hcert.2.2.2.2.2.2.2.2.2.1
  have hnearT : ∀ᶠ b in 𝓝 a, b ∈ α.target :=
    (isOpen_extChartAt_target (I := I2) (M := Sigma) aσ).mem_nhds ha
  have hin : α.symm a ∈ v.val.innerOpen := hay.symm ▸ hy
  have hnearW : ∀ᶠ b in 𝓝 a, α.symm b ∈ v.val.innerOpen :=
    hα'.continuousAt.eventually (v.property.1.mem_nhds hin)
  have hnear : actualNormalGraphPatchAmbient x d n S hn D7 g D5 c t
      =ᶠ[𝓝 a] (fun b : V2 => e (H (Q b))) := (hnearT.and hnearW).mono fun b hb => by
    let z := α.symm b
    let raw := actualNormalGraphRawCoordinate x d n S hn D7 g D5 c t z
    have hread := actualNormalGraph_chartReadback x d n S hn D7 g D5 c hc t z hb.2 (hg z)
    have hchart : β (G z) = e (F raw) := by
      have hcon := congrArg (fun q : X => β q) hread.2.2
      change β (G z) = β (β.symm (e (F raw))) at hcon
      rw [β.right_inv hread.2.1] at hcon
      exact hcon
    have hraw : raw = Q b := by
      change (α (α.symm b), (Cₚ).frame i z (t • σ₀ z)) = (b,t • γ b)
      rw [α.right_inv hb.1,map_smul]
      rfl
    have heq : F raw = H raw := (hforward c hc).2.1 hread.1
    change β (G z) = e (H (Q b))
    rw [hchart,heq,hraw]
  exact hEcomp.congr_of_eventuallyEq hnear

#print axioms actualNormalGraphPatchCoefficient
#print axioms actualNormalGraphPatchAmbient
#print axioms actualNormalGraphPatchAmbient_hasFDerivAt_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
