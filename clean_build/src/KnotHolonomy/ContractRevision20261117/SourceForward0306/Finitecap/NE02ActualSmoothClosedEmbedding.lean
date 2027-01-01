import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualLocalIntersectionSign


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
local instance cp044EmbedAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp044EmbedAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp044EmbedAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp044EmbedAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp044EmbedAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp044EmbedAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
open NE01 GC03 GC04 Filter
open scoped Topology
local notation "P₀" => GP03.actual x d n S hn D7
local notation "U₀" => actualOriginalTubeCore x d n S hn D7 g D5
local notation "Cₚ" => positiveFrameCover x d n S hn D7 P₀
local notation "σ₀" => actualOriginalNormalSection x d n S hn D7
local instance cp044CompactSigma : CompactSpace Sigma := (GP031067.actual_closed_surface_law x d n S).1

/-- The actual graph has a smooth local left inverse at each point:
the base projection of the exact retained inverse physical tube chart. -/
theorem actualScaledNormalGraph_localSmoothLeftInverse
    (t : ℝ) (hg : ∀ z : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t z) (y : Sigma) :
    ∃ p : X → Sigma,
      ContMDiffAt I4 I2 ∞ p (actualScaledNormalGraph x d n S hn D7 g D5 t y) ∧
      (p ∘ actualScaledNormalGraph x d n S hn D7 g D5 t) =ᶠ[𝓝 y] (id : Sigma → Sigma) := by
  let G := actualScaledNormalGraph x d n S hn D7 g D5 t
  have hcert := actualOriginalTubeCore_certified x d n S hn D7 g D5
  let c := (U₀).chosen y
  let v := (U₀).patch c
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let aX : X := aσ.val
  let α := extChartAt (M := Sigma) I2 aσ
  let β := extChartAt (M := X) I4 aX
  let es := actualNormalExpChartEncoding.symm
  let H := v.val.inverseChart
  let K := actualNormalTubeGate x d n S hn D7 P₀ g D5 (U₀).radiusSq
  let Q := actualNormalTubeImage x d n S hn D7 P₀ g D5 (U₀).endpoint (U₀).radiusSq
  let V := actualNormalTubePatchImage x d n S hn D7 P₀ g D5 c v (U₀).endpoint (U₀).radiusSq
  let q (z : Sigma) : ActualPhysicalNormalTotal x d n S := ⟨z,t • σ₀ z⟩
  let u (z : Sigma) : Q := ⟨G z,⟨q z,hg z,rfl⟩⟩
  let p : X → Sigma := fun x' => α.symm (H.symm (es (β x'))).1
  have hc : c ∈ (U₀).centers := (hcert.2.1 y).1
  have hy : y ∈ v.val.innerOpen := (hcert.2.1 y).2
  have hu (z : Sigma) (hz : z ∈ v.val.innerOpen) : (u z).val ∈ V :=
    ⟨q z,⟨hz,hg z⟩,rfl⟩
  have hInv : actualNormalTubeInverseLaw x d n S hn D7 P₀ g D5 (U₀) :=
    hcert.2.2.2.2.2.2.2.2.2.2.1
  have hα (z : Sigma) (hz : z ∈ v.val.innerOpen) : z ∈ α.source := by
    have hi : z ∈ (Cₚ).source i := v.property.2.2.2.1 (subset_closure hz)
    have h₁ : z ∈ (chartAt V2 aσ).source :=
      ((actualFrameCover x d n S hn D7 P₀).signedSource_subset
        (actualNormalForm x d n S hn D7 P₀) i.1 i.2 hi).1.1
    exact Eq.mpr (congrArg (fun T : Set Sigma => z ∈ T) (extChartAt_source I2 aσ)) h₁
  have hfst (z : Sigma) (hz : z ∈ v.val.innerOpen) :
      (H.symm (es (β (G z)))).1 = α z := by
    have hl : (U₀).inverse (u z) = q z := hcert.2.2.2.2.2.2.2.1 (q z) (hg z)
    have hh := ((hInv c hc).2 (u z) (hu z hz)).2.2.1
    rw [hl] at hh
    exact (congrArg Prod.fst hh).symm
  have hh := (hInv c hc).2 (u y) (hu y hy)
  have hβsrc : G y ∈ β.source := hh.1
  have hβsrc₀ : G y ∈ (chartAt V4 aX).source :=
    Eq.mp (congrArg (fun T : Set X => G y ∈ T) (extChartAt_source I4 aX)) hβsrc
  have hβ : ContMDiffAt I4 I4 ∞ (⇑β) (G y) :=
    contMDiffAt_extChartAt' (I := I4) (n := ∞) hβsrc₀
  have he : ContMDiffAt I4 𝓘(ℝ, Coord 4) ∞ (⇑es) (β (G y)) :=
    contMDiffAt_iff_contDiffAt.mpr es.contDiff.contDiffAt
  have hH : ContMDiffAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, V2 × V2) ∞ (⇑H.symm) (es (β (G y))) :=
    contMDiffAt_iff_contDiffAt.mpr hh.2.2.2
  have hFst : ContMDiffAt 𝓘(ℝ, V2 × V2) I2 ∞ (Prod.fst : V2 × V2 → V2) (H.symm (es (β (G y)))) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have ht : (H.symm (es (β (G y)))).1 ∈ α.target := by
    rw [hfst y hy]
    exact α.map_source (hα y hy)
  have ha : ContMDiffAt I2 I2 ∞ (⇑α.symm) (H.symm (es (β (G y)))).1 :=
    (contMDiffOn_extChartAt_symm (I := I2) (M := Sigma) (n := ∞) aσ _ ht).contMDiffAt
      ((isOpen_extChartAt_target (I := I2) (M := Sigma) aσ).mem_nhds ht)
  have hp : ContMDiffAt I4 I2 ∞ p (G y) :=
    ha.comp (G y) (hFst.comp (G y) (hH.comp (G y) (he.comp (G y) hβ)))
  refine ⟨p,hp,?_⟩
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ v.val.innerOpen := v.property.1.mem_nhds hy
  exact hnear.mono fun z hz => by
    change α.symm (H.symm (es (β (G z)))).1 = z
    rw [hfst z hz,α.left_inv (hα z hz)]

/-- The literal push-off is smooth, a closed topological embedding,
and its actual manifold derivative is everywhere injective. -/
theorem actualScaledNormalGraph_smoothClosedEmbedding
    (t : ℝ) (hg : ∀ z : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t z) :
    let G := actualScaledNormalGraph x d n S hn D7 g D5 t
    ContMDiff I2 I4 ∞ G ∧ Topology.IsClosedEmbedding G ∧
      ∀ y : Sigma, Function.Injective (mfderiv I2 I4 G y) := by
  let G := actualScaledNormalGraph x d n S hn D7 g D5 t
  have hS : ContMDiff I2 I4 ∞ G := actualScaledNormalGraph_contMDiff x d n S hn D7 g D5 t hg
  have hcert := actualOriginalTubeCore_certified x d n S hn D7 g D5
  have hinj : Function.Injective G := by
    intro y z he
    let q₁ : ActualPhysicalNormalTotal x d n S := ⟨y,t • σ₀ y⟩
    let q₂ : ActualPhysicalNormalTotal x d n S := ⟨z,t • σ₀ z⟩
    have hh : q₁ = q₂ := hcert.2.2.2.2.1 (hg y) (hg z) he
    exact congrArg _root_.Sigma.fst hh
  refine ⟨hS,hS.continuous.isClosedEmbedding hinj,?_⟩
  intro y
  obtain ⟨p,hp,he⟩ := actualScaledNormalGraph_localSmoothLeftInverse x d n S hn D7 g D5 t hg y
  let J : V2 →L[ℝ] V4 := mfderiv I2 I4 G y
  let R : V4 →L[ℝ] V2 := mfderiv I4 I2 p (G y)
  have hC : (show V2 →L[ℝ] V2 from mfderiv I2 I2 (p ∘ G) y) = R.comp J :=
    mfderiv_comp y (hp.mdifferentiableAt (by simp)) ((hS y).mdifferentiableAt (by simp))
  have hE := he.mfderiv_eq (I := I2) (I' := I2)
  have hI : (show V2 →L[ℝ] V2 from mfderiv I2 I2 (p ∘ G) y) = ContinuousLinearMap.id ℝ V2 := by
    apply ContinuousLinearMap.ext
    intro q
    have hEq := congrArg (fun A : V2 →L[ℝ] V2 => A q) hE
    rw [mfderiv_id] at hEq
    exact hEq
  have hL : Function.LeftInverse (⇑R) (⇑J) := by
    intro q
    exact congrArg (fun A : V2 →L[ℝ] V2 => A q) (hC.symm.trans hI)
  exact hL.injective

#print axioms actualScaledNormalGraph_localSmoothLeftInverse
#print axioms actualScaledNormalGraph_smoothClosedEmbedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
