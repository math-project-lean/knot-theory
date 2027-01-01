import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualGraphZeroDerivative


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
local instance cp041PosBAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp041PosBAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp041PosBAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp041PosBAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp041PosBAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp041PosBAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open NE01 GC03 GC04 Filter
open scoped Topology
local notation "P₀" => GP03.actual x d n S hn D7
local notation "U₀" => actualOriginalTubeCore x d n S hn D7 g D5
local notation "Cₚ" => positiveFrameCover x d n S hn D7 P₀
local notation "σ₀" => actualOriginalNormalSection x d n S hn D7
local notation "A₀" => TE09ActualNormal.normalAtlas x d n S hn D7
local instance cp041CompactSigma : CompactSpace Sigma := (GP031067.actual_closed_surface_law x d n S).1
local instance cp041HausdorffSigma : T2Space Sigma := GP031054.originalSigmaHausdorff x d S.completion

/-- Move the actual CP040 graph derivative to an actual positive TE09
base chart, retaining the literal selected signed normal frame and
identifying its vertical derivative sign with the old same zero. -/
theorem actualNormalGraph_positiveChartZeroDerivative
    (c : Sigma) (hc : c ∈ (U₀).centers) (t : ℝ) (y : Sigma)
    (hy : y ∈ ((U₀).patch c).val.innerOpen)
    (hz : y ∈ (TE09.actual x d n S hn D7).2.zeros)
    (hg : ∀ z : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t z) :
    ∃ (j : (A₀).Index) (hj : y ∈ ((A₀).chart j).base.source),
    let v := (U₀).patch c
    let i := v.val.frameIndex
    let a := (A₀).chart j
    let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
    let β := extChartAt (M := X) I4 (i.1.val : X)
    let B : V2 → V2 := fun w => α (a.base.symm w)
    let L := fderiv ℝ (a.coefficient σ₀) (a.base y)
    let K := actualNormalExpFullZeroBlock x d n S hn D7 P₀ g D5 i y
    let z : (TE09.actual x d n S hn D7).2.Z := ⟨y,((TE09.actual x d n S hn D7).2.mem_zeros y).mp hz⟩
    (∀ z' : Sigma, a.frame z' = (Cₚ).frame i z') ∧
    actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y
      (fun k => (TE09.SmoothBaseChart.tangentFrame
        (⟨a.base,a.base_smooth⟩ : TE09.SmoothBaseChart Sigma) y).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ k)) ∧
    HasFDerivAt (fun w : V2 => β (actualScaledNormalGraph x d n S hn D7 g D5 t (a.base.symm w)))
      (actualNormalExpChartEncoding.toContinuousLinearMap.comp
        (K.comp ((fderiv ℝ B (a.base y)).prod (t • L)))) (a.base y) ∧
    SignType.sign L.det = SignType.sign ((TE09.actual x d n S hn D7).2.verticalDerivative z).det := by
  let v := (U₀).patch c
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let α := extChartAt (M := Sigma) I2 aσ
  let β := extChartAt (M := X) I4 (aσ.val : X)
  let e := actualNormalExpChartEncoding
  let R := actualFrameCover x d n S hn D7 P₀
  let ν := actualNormalForm x d n S hn D7 P₀
  let hν := actualFrameCover_volume_continuous x d n S hn D7 P₀
  let B₀ := TE09.positiveBaseAtlas (actualSurfaceOrientation x d n S hn D7 P₀)
  have hi : y ∈ (Cₚ).source i := v.property.2.2.2.1 (subset_closure hy)
  obtain ⟨b,hb⟩ := mem_iUnion.mp (B₀.cover (mem_univ y))
  let j : (A₀).Index := ⟨b,i.1,i.2⟩
  let a := (A₀).chart j
  have hj : y ∈ a.base.source := by
    change y ∈ (R.signedChart ν hν B₀ b i.1 i.2).base.source
    rw [R.signedChart_source]
    exact ⟨hb,hi⟩
  refine ⟨j,hj, (fun _ => rfl), TE09ActualNormal.normalAtlas_base_calibrated x d n S hn D7 j y hj, ?_, ?_⟩
  · let w₀ := a.base y
    let w₁ := α y
    let B : V2 → V2 := fun w => α (a.base.symm w)
    let γ := actualNormalGraphPatchCoefficient x d n S hn D7 g D5 c
    let L := fderiv ℝ (a.coefficient σ₀) w₀
    let K := actualNormalExpFullZeroBlock x d n S hn D7 P₀ g D5 i y
    let G := actualScaledNormalGraph x d n S hn D7 g D5 t
    have hsrc₀ : y ∈ (chartAt V2 aσ).source :=
      (R.signedSource_subset ν i.1 i.2 hi).1.1
    have hsrc : y ∈ α.source :=
      Eq.mpr (congrArg (fun T : Set Sigma => y ∈ T) (extChartAt_source I2 aσ)) hsrc₀
    have hα : ContMDiffAt I2 I2 ∞ (⇑α) y :=
      contMDiffAt_extChartAt' (I := I2) (n := ∞) hsrc₀
    have hα' : ContMDiffAt I2 I2 ∞ (⇑α.symm) w₁ :=
      (contMDiffOn_extChartAt_symm (I := I2) (M := Sigma) (n := ∞) aσ w₁ (α.map_source hsrc)).contMDiffAt
        ((isOpen_extChartAt_target (I := I2) (M := Sigma) aσ).mem_nhds (α.map_source hsrc))
    have hbase : ContMDiffAt I2 I2 ∞ (⇑a.base.symm) w₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas a.base_smooth (a.base.map_source hj)
    have hbase0 : a.base.symm w₀ = y := a.base.left_inv hj
    have hB0 : B w₀ = w₁ := congrArg (fun z : Sigma => α z) hbase0
    have hαAt : ContMDiffAt I2 I2 ∞ (⇑α) (a.base.symm w₀) := hbase0.symm ▸ hα
    have hB : ContDiffAt ℝ ∞ B w₀ := contMDiffAt_iff_contDiffAt.mp (hαAt.comp w₀ hbase)
    have hBd : HasFDerivAt B (fderiv ℝ B w₀) w₀ := (hB.differentiableAt (by simp)).hasFDerivAt
    let coefficient : Sigma → V2 := fun z => (Cₚ).frame i z (σ₀ z)
    have hcoef : ContMDiffAt I2 I2 ∞ coefficient y :=
      actualOriginalNormalSection_frame_contMDiffAt x d n S hn D7 i y hi
    have hcoe' : ContMDiffAt I2 I2 ∞ coefficient (α.symm w₁) := (α.left_inv hsrc).symm ▸ hcoef
    have hγ : ContDiffAt ℝ ∞ γ w₁ := contMDiffAt_iff_contDiffAt.mp (hcoe'.comp w₁ hα')
    have hγd : HasFDerivAt γ (fderiv ℝ γ w₁) w₁ :=
      (hγ.differentiableAt (by simp)).hasFDerivAt
    have haNear : ∀ᶠ w in 𝓝 w₀, a.base.symm w ∈ α.source :=
      hbase.continuousAt.eventually (by
        rw [hbase0]
        exact (isOpen_extChartAt_source (I := I2) (M := Sigma) aσ).mem_nhds hsrc)
    have hnear : (a.coefficient σ₀) =ᶠ[𝓝 w₀] (γ ∘ B) := haNear.mono fun w hw => by
      change a.frame (a.base.symm w) (σ₀ (a.base.symm w)) =
        (Cₚ).frame i (α.symm (α (a.base.symm w))) (σ₀ (α.symm (α (a.base.symm w))))
      rw [α.left_inv hw] <;> rfl
    have hγd' : HasFDerivAt γ (fderiv ℝ γ w₁) (B w₀) := hB0.symm ▸ hγd
    have hL : L = (fderiv ℝ γ w₁).comp (fderiv ℝ B w₀) :=
      ((hγd'.comp w₀ hBd).congr_of_eventuallyEq hnear).fderiv
    have hraw := actualNormalGraphPatchAmbient_hasFDerivAt_zero x d n S hn D7 g D5 c hc t y hy hz hg
    let Φ := actualNormalGraphPatchAmbient x d n S hn D7 g D5 c t
    let T := e.toContinuousLinearMap.comp
      (K.comp ((ContinuousLinearMap.id ℝ V2).prod (t • fderiv ℝ γ w₁)))
    have hr : HasFDerivAt Φ T w₁ := hraw
    have hr' : HasFDerivAt Φ T (B w₀) := hB0.symm ▸ hr
    have heq : (fun w : V2 => β (G (a.base.symm w))) =ᶠ[𝓝 w₀] (Φ ∘ B) :=
      haNear.mono fun w hw => by
        change β (G (a.base.symm w)) = β (G (α.symm (α (a.base.symm w))))
        rw [α.left_inv hw]
    have hit : HasFDerivAt (fun w : V2 => β (G (a.base.symm w)))
        (T.comp (fderiv ℝ B w₀)) w₀ := (hr'.comp w₀ hBd).congr_of_eventuallyEq heq
    have hmap : T.comp (fderiv ℝ B w₀) =
        e.toContinuousLinearMap.comp (K.comp ((fderiv ℝ B w₀).prod (t • L))) := by
      ext q
      rw [hL] <;> rfl
    rw [hmap] at hit
    exact hit
  · let z : (TE09.actual x d n S hn D7).2.Z := ⟨y,((TE09.actual x d n S hn D7).2.mem_zeros y).mp hz⟩
    exact ((TE09.actual x d n S hn D7).2.derivative_sign_independent z j hj).symm

#print axioms actualNormalGraph_positiveChartZeroDerivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
