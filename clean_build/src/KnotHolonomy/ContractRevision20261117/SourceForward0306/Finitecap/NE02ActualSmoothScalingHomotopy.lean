import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualUniformScaleZeros
import Mathlib.Topology.Homotopy.Basic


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
local instance cp039GraphDAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp039GraphDAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp039GraphDAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp039GraphDAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp039GraphDAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp039GraphDAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open NE01 GC03 GC04 Filter
open scoped Topology
local notation "P₀" => GP03.actual x d n S hn D7
local notation "U₀" => actualOriginalTubeCore x d n S hn D7 g D5
local notation "Cₚ" => positiveFrameCover x d n S hn D7 P₀
local notation "σ₀" => actualOriginalNormalSection x d n S hn D7

theorem actualOriginalNormalSection_frame_contMDiffAt
    (i : (Cₚ).Index) (y : Sigma) (hy : y ∈ (Cₚ).source i) :
    ContMDiffAt I2 I2 ∞ (fun z : Sigma => (Cₚ).frame i z (σ₀ z)) y := by
  let C₀ := actualFrameCover x d n S hn D7 P₀
  let ν := actualNormalForm x d n S hn D7 P₀
  let hν := actualFrameCover_volume_continuous x d n S hn D7 P₀
  let B := TE09.positiveBaseAtlas (actualSurfaceOrientation x d n S hn D7 P₀)
  let A := TE09ActualNormal.normalAtlas x d n S hn D7
  obtain ⟨b,hb⟩ := mem_iUnion.mp (B.cover (mem_univ y))
  let j : A.Index := ⟨b,i.1,i.2⟩
  let a := A.chart j
  have hj : y ∈ a.base.source := by
    change y ∈ (C₀.signedChart ν hν B b i.1 i.2).base.source
    rw [C₀.signedChart_source]
    exact ⟨hb,hy⟩
  have hs : ContDiffOn ℝ ∞ (a.coefficient σ₀) a.base.target :=
    (TE09.actual x d n S hn D7).2.smooth j
  have hc : ContDiffAt ℝ ∞ (a.coefficient σ₀) (a.base y) :=
    (hs _ (a.base.map_source hj)).contDiffAt (a.base.open_target.mem_nhds (a.base.map_source hj))
  have ha : ContMDiffAt I2 I2 ∞ (⇑a.base) y :=
    contMDiffAt_of_mem_maximalAtlas a.base_smooth hj
  have hf : ContMDiffAt I2 I2 ∞ (a.coefficient σ₀) (a.base y) :=
    contMDiffAt_iff_contDiffAt.mpr hc
  have hNear : ∀ᶠ z in 𝓝 y, z ∈ a.base.source := a.base.open_source.mem_nhds hj
  exact (hf.comp y ha).congr_of_eventuallyEq (hNear.mono fun z hz => by
    change (Cₚ).frame i z (σ₀ z) = a.frame (a.base.symm (a.base z)) (σ₀ (a.base.symm (a.base z)))
    rw [a.base.left_inv hz] <;> rfl)

def actualNormalGraphInTube (t : ℝ) (y : Sigma) : Prop :=
  (_root_.Sigma.mk y (t • σ₀ y) : ActualPhysicalNormalTotal x d n S) ∈
    actualNormalTubeGate x d n S hn D7 P₀ g D5 (U₀).radiusSq

/-- The literal raw chart of the actual scaled TE09 section. -/
def actualNormalGraphRawCoordinate (c : Sigma) (t : ℝ) (y : Sigma) : V2 × V2 :=
  actualNormalCompactSeedCoordinate x d n S hn D7 P₀ g D5 c ((U₀).patch c) y (t • σ₀ y)

private theorem cp039_alphaSource (i : (Cₚ).Index) (y : Sigma) (hi : y ∈ (Cₚ).source i) :
    y ∈ (extChartAt (M := Sigma) I2 (i.1 : Sigma)).source := by
  let aσ : Sigma := i.1
  have hc : y ∈ (chartAt V2 aσ).source :=
    ((actualFrameCover x d n S hn D7 P₀).signedSource_subset
      (actualNormalForm x d n S hn D7 P₀) i.1 i.2 hi).1.1
  change y ∈ (extChartAt (M := Sigma) I2 aσ).source
  exact Eq.mpr (congrArg (fun T : Set Sigma => y ∈ T) (extChartAt_source I2 aσ)) hc

/-- Same physical input after raw decode, and the actual ambient chart
and chart inverse readback on that same retained CP037 patch. -/
theorem actualNormalGraph_chartReadback (c : Sigma) (hc : c ∈ (U₀).centers)
    (t : ℝ) (y : Sigma) (hy : y ∈ ((U₀).patch c).val.innerOpen)
    (hg : actualNormalGraphInTube x d n S hn D7 g D5 t y) :
    let v := (U₀).patch c
    let z := actualNormalGraphRawCoordinate x d n S hn D7 g D5 c t y
    let F := actualNormalTubePatchForward x d n S hn D7 P₀ g D5 c v (U₀).endpoint
    let β := extChartAt (M := X) I4 (v.val.frameIndex.1.val : X)
    let e := actualNormalExpChartEncoding
    z ∈ actualNormalTubePatchDomain x d n S hn D7 P₀ g D5 c v (U₀).radiusSq ∧
      e (F z) ∈ β.target ∧
      actualScaledNormalGraph x d n S hn D7 g D5 t y = β.symm (e (F z)) := by
  dsimp only
  let v := (U₀).patch c
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  let e := actualNormalExpChartEncoding
  let z := actualNormalGraphRawCoordinate x d n S hn D7 g D5 c t y
  let D := actualNormalTubePatchDomain x d n S hn D7 P₀ g D5 c v (U₀).radiusSq
  let F := actualNormalTubePatchForward x d n S hn D7 P₀ g D5 c v (U₀).endpoint
  let p : ActualPhysicalNormalTotal x d n S := ⟨y,t • σ₀ y⟩
  let u := actualScaledNormalGraph x d n S hn D7 g D5 t y
  have hα : y ∈ α.source := cp039_alphaSource x d n S hn D7 i y
    (v.property.2.2.2.1 (subset_closure hy))
  have hdecode : actualNormalCompactSeedDecode x d n S hn D7 P₀ g D5 c v z = p := by
    change (_root_.Sigma.mk (α.symm (α y)) (((Cₚ).frame i (α.symm (α y))).symm
      ((Cₚ).frame i y (t • σ₀ y))) : ActualPhysicalNormalTotal x d n S) = p
    refine (congrArg (fun b : Sigma => (_root_.Sigma.mk b
      (((Cₚ).frame i b).symm ((Cₚ).frame i y (t • σ₀ y))) : ActualPhysicalNormalTotal x d n S))
      (α.left_inv hα)).trans ?_
    exact congrArg (_root_.Sigma.mk y) (((Cₚ).frame i y).symm_apply_apply _)
  have hz : z ∈ D := by
    refine ⟨α.map_source hα,?_⟩
    rw [hdecode]
    exact ⟨hy,hg⟩
  have hq : u ∈ actualNormalTubeImage x d n S hn D7 P₀ g D5 (U₀).endpoint (U₀).radiusSq :=
    ⟨p,hg,rfl⟩
  have hpatch : u ∈ actualNormalTubePatchImage x d n S hn D7 P₀ g D5 c v (U₀).endpoint (U₀).radiusSq :=
    ⟨p,⟨hy,hg⟩,rfl⟩
  have hInv : actualNormalTubeInverseLaw x d n S hn D7 P₀ g D5 U₀ :=
    (actualOriginalTubeCore_certified x d n S hn D7 g D5).2.2.2.2.2.2.2.2.2.2.1
  have hβ : u ∈ β.source := ((hInv c hc).2 ⟨u,hq⟩ hpatch).1
  have hF : F z = e.symm (β u) :=
    congrArg (fun w : ActualPhysicalNormalTotal x d n S => e.symm (β ((U₀).endpoint w.1 w.2))) hdecode
  have he : e (F z) = β u := by rw [hF,e.apply_symm_apply]
  change z ∈ D ∧ e (F z) ∈ β.target ∧ u = β.symm (e (F z))
  exact ⟨hz,by rw [he]; exact β.map_source hβ,by rw [he,β.left_inv hβ]⟩

/-- A fixed admissible scaling gives the actual smooth Sigma -> X graph. -/
theorem actualScaledNormalGraph_contMDiff (t : ℝ)
    (hg : ∀ y : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t y) :
    ContMDiff I2 I4 ∞ (actualScaledNormalGraph x d n S hn D7 g D5 t) := by
  intro y
  have hc₀ := actualOriginalTubeCore_certified x d n S hn D7 g D5
  let c := (U₀).chosen y
  let v := (U₀).patch c
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  let e := actualNormalExpChartEncoding
  let A := actualNormalGraphRawCoordinate x d n S hn D7 g D5 c t
  let F := actualNormalTubePatchForward x d n S hn D7 P₀ g D5 c v (U₀).endpoint
  have hc : c ∈ (U₀).centers := (hc₀.2.1 y).1
  have hy : y ∈ v.val.innerOpen := (hc₀.2.1 y).2
  have hi : y ∈ (Cₚ).source i := v.property.2.2.2.1 (subset_closure hy)
  let aσ : Sigma := i.1
  have hsrc : y ∈ (chartAt V2 aσ).source :=
    ((actualFrameCover x d n S hn D7 P₀).signedSource_subset
      (actualNormalForm x d n S hn D7 P₀) i.1 i.2 hi).1.1
  have ha : ContMDiffAt I2 I2 ∞ (⇑α) y := contMDiffAt_extChartAt' (I := I2) (n := ∞) hsrc
  let coefficient : Sigma → V2 := fun z => (Cₚ).frame i z (σ₀ z)
  have hs : ContMDiffAt I2 I2 ∞ coefficient y :=
    actualOriginalNormalSection_frame_contMDiffAt x d n S hn D7 i y hi
  let L : V2 →L[ℝ] V2 := t • ContinuousLinearMap.id ℝ V2
  have hL : ContMDiffAt I2 I2 ∞ (⇑L) (coefficient y) :=
    contMDiffAt_iff_contDiffAt.mpr L.contDiff.contDiffAt
  have hs' : ContMDiffAt I2 I2 ∞ (fun z : Sigma => t • coefficient z) y := hL.comp y hs
  have hRaw : ContMDiffAt I2 𝓘(ℝ, V2 × V2) ∞ A y := by
    change ContMDiffAt I2 𝓘(ℝ, V2 × V2) ∞
      (fun z : Sigma => (α z, (Cₚ).frame i z (t • σ₀ z))) y
    simp only [map_smul]
    exact ha.prodMk_space hs'
  have hR := actualNormalGraph_chartReadback x d n S hn D7 g D5 c hc t y hy (hg y)
  have hFLaw : actualNormalTubeForwardLaw x d n S hn D7 P₀ g D5 U₀ :=
    hc₀.2.2.2.2.2.2.2.2.2.1
  have hFl := hFLaw c hc
  have hF : ContMDiffAt 𝓘(ℝ, V2 × V2) 𝓘(ℝ, Coord 4) ∞ F (A y) :=
    contMDiffAt_iff_contDiffAt.mpr ((hFl.2.2 _ hR.1).contDiffAt (hFl.1.mem_nhds hR.1))
  have he : ContMDiffAt 𝓘(ℝ, Coord 4) I4 ∞ (⇑e) (F (A y)) :=
    contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt
  have hb : ContMDiffAt I4 I4 ∞ (⇑β.symm) (e (F (A y))) :=
    (contMDiffOn_extChartAt_symm (I := I4) (M := X) (n := ∞) (i.1.val : X) _ hR.2.1).contMDiffAt
      ((isOpen_extChartAt_target (I := I4) (M := X) (i.1.val : X)).mem_nhds hR.2.1)
  have hComp : ContMDiffAt I2 I4 ∞ (fun z : Sigma => β.symm (e (F (A z)))) y :=
    hb.comp y (he.comp y (hF.comp y hRaw))
  have hNear : ∀ᶠ z in 𝓝 y, z ∈ v.val.innerOpen := v.property.1.mem_nhds hy
  exact hComp.congr_of_eventuallyEq (hNear.mono fun z hz =>
    (actualNormalGraph_chartReadback x d n S hn D7 g D5 c hc t z hz (hg z)).2.2)

def actualNormalGraphHomotopyMap (r : ℝ) (p : ↑unitInterval × Sigma) : X :=
  actualScaledNormalGraph x d n S hn D7 g D5 (r * (p.1 : ℝ)) p.2

/-- Joint continuity in physical scaling and the original surface variable. -/
theorem actualNormalGraphHomotopyMap_continuous (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ y : Sigma,
      actualNormalGraphInTube x d n S hn D7 g D5 t y) :
    Continuous (actualNormalGraphHomotopyMap x d n S hn D7 g D5 r) := by
  rw [continuous_iff_continuousAt]
  intro p
  let T : ↑unitInterval × Sigma → ℝ := fun q => r * (q.1 : ℝ)
  have hT (q : ↑unitInterval × Sigma) : T q ∈ Set.Icc (0 : ℝ) r :=
    ⟨mul_nonneg hr q.1.property.1,by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left q.1.property.2 hr)⟩
  have ht : ContinuousAt T p := continuousAt_const.mul
    (continuous_subtype_val.continuousAt.comp continuousAt_fst)
  have hc₀ := actualOriginalTubeCore_certified x d n S hn D7 g D5
  let c := (U₀).chosen p.2
  let v := (U₀).patch c
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  let e := actualNormalExpChartEncoding
  let A : ↑unitInterval × Sigma → V2 × V2 := fun q =>
    actualNormalGraphRawCoordinate x d n S hn D7 g D5 c (T q) q.2
  let F := actualNormalTubePatchForward x d n S hn D7 P₀ g D5 c v (U₀).endpoint
  have hc : c ∈ (U₀).centers := (hc₀.2.1 p.2).1
  have hy : p.2 ∈ v.val.innerOpen := (hc₀.2.1 p.2).2
  have hi : p.2 ∈ (Cₚ).source i := v.property.2.2.2.1 (subset_closure hy)
  have ha : ContinuousAt (⇑α) p.2 :=
    continuousAt_extChartAt' (cp039_alphaSource x d n S hn D7 i p.2 hi)
  have hs : ContinuousAt (fun z : Sigma => (Cₚ).frame i z (σ₀ z)) p.2 :=
    (actualOriginalNormalSection_frame_contMDiffAt x d n S hn D7 i p.2 hi).continuousAt
  have hA : ContinuousAt A p := by
    have h₁ : ContinuousAt (fun q : ↑unitInterval × Sigma => α q.2) p :=
      ContinuousAt.comp (f := Prod.snd) (g := ⇑α) ha continuousAt_snd
    let coefficient : Sigma → V2 := fun z => (Cₚ).frame i z (σ₀ z)
    have h₂ : ContinuousAt (fun q : ↑unitInterval × Sigma => coefficient q.2) p :=
      ContinuousAt.comp (f := Prod.snd) (g := coefficient) hs continuousAt_snd
    have h₂' : ContinuousAt (fun q : ↑unitInterval × Sigma => T q • coefficient q.2) p :=
      ContinuousAt.smul ht h₂
    change ContinuousAt (fun q : ↑unitInterval × Sigma =>
      (α q.2, (Cₚ).frame i q.2 (T q • σ₀ q.2))) p
    simp only [map_smul]
    exact h₁.prodMk h₂'
  have hR := actualNormalGraph_chartReadback x d n S hn D7 g D5 c hc (T p) p.2 hy (hg _ (hT p) p.2)
  have hFLaw : actualNormalTubeForwardLaw x d n S hn D7 P₀ g D5 U₀ :=
    hc₀.2.2.2.2.2.2.2.2.2.1
  have hFl := hFLaw c hc
  have hF : ContinuousAt F (A p) :=
    (hFl.2.2.continuousOn _ hR.1).continuousAt (hFl.1.mem_nhds hR.1)
  have hb : ContinuousAt (⇑β.symm) (e (F (A p))) := continuousAt_extChartAt_symm'' hR.2.1
  have hFA : ContinuousAt (fun q : ↑unitInterval × Sigma => F (A q)) p :=
    ContinuousAt.comp (f := A) (g := F) hF hA
  have he : ContinuousAt (⇑e) (F (A p)) := e.continuous.continuousAt
  have heFA : ContinuousAt (fun q : ↑unitInterval × Sigma => e (F (A q))) p :=
    ContinuousAt.comp (f := fun q : ↑unitInterval × Sigma => F (A q)) (g := ⇑e) he hFA
  have hComp : ContinuousAt (fun q : ↑unitInterval × Sigma => β.symm (e (F (A q)))) p :=
    ContinuousAt.comp (f := fun q : ↑unitInterval × Sigma => e (F (A q))) (g := ⇑β.symm) hb heFA
  exact hComp.congr_of_eventuallyEq
    ((continuousAt_snd.eventually (v.property.1.mem_nhds hy)).mono fun q hq =>
      (actualNormalGraph_chartReadback x d n S hn D7 g D5 c hc (T q) q.2 hq (hg _ (hT q) q.2)).2.2)

def actualNormalGraphInclusion : C(Sigma,X) := ⟨Subtype.val,continuous_subtype_val⟩

def actualScaledNormalGraphMap (t : ℝ)
    (hg : ∀ y : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t y) : C(Sigma,X) :=
  ⟨actualScaledNormalGraph x d n S hn D7 g D5 t,
    (actualScaledNormalGraph_contMDiff x d n S hn D7 g D5 t hg).continuous⟩

/-- Actual topological homotopy from the original inclusion, along the
same physical rays, to the exact original scaled normal graph. -/
def actualNormalGraphHomotopy (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ y : Sigma,
      actualNormalGraphInTube x d n S hn D7 g D5 t y) :
    (actualNormalGraphInclusion x d n S).Homotopy
      (actualScaledNormalGraphMap x d n S hn D7 g D5 r (hg r ⟨hr,le_rfl⟩)) where
  toFun := actualNormalGraphHomotopyMap x d n S hn D7 g D5 r
  continuous_toFun := actualNormalGraphHomotopyMap_continuous x d n S hn D7 g D5 r hr hg
  map_zero_left y := by
    change (U₀).endpoint y ((r * (0 : ℝ)) • σ₀ y) = y.val
    rw [mul_zero,zero_smul]
    exact (actualOriginalTubeCore_certified x d n S hn D7 g D5).2.2.2.1 y
  map_one_left y := by
    change actualScaledNormalGraph x d n S hn D7 g D5 (r * (1 : ℝ)) y =
      actualScaledNormalGraph x d n S hn D7 g D5 r y
    rw [mul_one]

/-- One unchanged CP038 scale works simultaneously for smooth slices,
the actual fibre scaling homotopy, and the exact old TE09 zero set. -/
theorem actualNormalGraph_smoothHomotopy_hits :
    ∃ (r : ℝ) (hr : 0 < r)
      (hg : ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ y : Sigma,
        actualNormalGraphInTube x d n S hn D7 g D5 t y),
      (∀ t ∈ Set.Icc (0 : ℝ) r,
        ContMDiff I2 I4 ∞ (actualScaledNormalGraph x d n S hn D7 g D5 t)) ∧
      Nonempty ((actualNormalGraphInclusion x d n S).Homotopy
        (actualScaledNormalGraphMap x d n S hn D7 g D5 r (hg r ⟨hr.le,le_rfl⟩))) ∧
      ∀ t : ℝ, 0 < t → t ≤ r → ∀ y z : Sigma,
        actualScaledNormalGraph x d n S hn D7 g D5 t y = z.val ↔
          y = z ∧ z ∈ (TE09.actual x d n S hn D7).2.zeros := by
  obtain ⟨r,hr,hg,hh⟩ := actualOriginalNormalGraph_uniformScale_hits x d n S hn D7 g D5
  exact ⟨r,hr,hg,(fun t ht => actualScaledNormalGraph_contMDiff x d n S hn D7 g D5 t (hg t ht)),
    ⟨actualNormalGraphHomotopy x d n S hn D7 g D5 r hr.le hg⟩,hh⟩

#print axioms actualOriginalNormalSection_frame_contMDiffAt
#print axioms actualNormalGraph_chartReadback
#print axioms actualScaledNormalGraph_contMDiff
#print axioms actualNormalGraphHomotopy
#print axioms actualNormalGraph_smoothHomotopy_hits
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
