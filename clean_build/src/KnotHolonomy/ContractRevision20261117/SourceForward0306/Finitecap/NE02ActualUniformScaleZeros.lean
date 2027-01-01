import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01PhysicalTubeForward
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE09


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
local instance cp038ScaleAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp038ScaleAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp038ScaleAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp038ScaleAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp038ScaleAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp038ScaleAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open NE01 GC03 GC04 Filter
open scoped Topology
local notation "P₀" => GP03.actual x d n S hn D7

/-- The original final TE09 normal section used by the actual TE10 receiver:
not a replacement section or an arbitrary TΣ section. -/
def actualOriginalNormalSection (y : Sigma) : physicalNormalFiber x d n S y :=
  (TE09.actual x d n S hn D7).2.sectionValue y

/-- The graph family uses the one actual previously qualified NE01 tube
at the original positive GP03/GP04 geometry, with the same native metric. -/
def actualOriginalTubeCore : NE01.ActualNormalTubeCore x d n S hn D7 P₀ g D5 :=
  let A : {U : NE01.ActualNormalTubeCore x d n S hn D7 P₀ g D5 //
      NE01.actualNormalTubeAllLaws x d n S hn D7 P₀ g D5 U} :=
    NE01.actualNormalTube x d n S hn D7 P₀ g D5
  A.val

theorem actualOriginalTubeCore_certified :
    NE01.actualNormalTubeAllLaws x d n S hn D7 P₀ g D5
      (actualOriginalTubeCore x d n S hn D7 g D5) := by
  let A : {U : NE01.ActualNormalTubeCore x d n S hn D7 P₀ g D5 //
      NE01.actualNormalTubeAllLaws x d n S hn D7 P₀ g D5 U} :=
    NE01.actualNormalTube x d n S hn D7 P₀ g D5
  exact A.property

/-- The literal original normal section has continuous intrinsic
physical squared length. Its TE09 normal chart and the physical tube
have exactly the same signed frame, though their base charts differ. -/
theorem actualOriginalNormalSection_physicalSq_continuous :
    Continuous (fun y : Sigma => actualNormalPhysicalSq x d n S hn D7 P₀ g D5 y
      (actualOriginalNormalSection x d n S hn D7 y)) := by
  let C₀ := actualFrameCover x d n S hn D7 P₀
  let C := positiveFrameCover x d n S hn D7 P₀
  let ν := actualNormalForm x d n S hn D7 P₀
  let hν := actualFrameCover_volume_continuous x d n S hn D7 P₀
  let B := TE09.positiveBaseAtlas (actualSurfaceOrientation x d n S hn D7 P₀)
  let A := TE09ActualNormal.normalAtlas x d n S hn D7
  let S₀ := (TE09.actual x d n S hn D7).2
  let σ := actualOriginalNormalSection x d n S hn D7
  let N := actualNormalPhysicalSq x d n S hn D7 P₀ g D5
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.cover (mem_univ y))
  let a := A.chart j
  let i : C.Index := ⟨j.2.1,j.2.2⟩
  have hi (z : Sigma) (hz : z ∈ a.base.source) : z ∈ C.source i := by
    change z ∈ (C₀.signedChart ν hν B j.1 j.2.1 j.2.2).base.source at hz
    rw [C₀.signedChart_source] at hz
    exact hz.2
  have hj' : y ∈ a.base.source := hj
  have hCoef : ContDiffOn ℝ ∞ (a.coefficient σ) a.base.target := S₀.smooth j
  have hRead : ContinuousOn (fun z : Sigma => a.coefficient σ (a.base z)) a.base.source :=
    hCoef.continuousOn.comp a.base.continuousOn_toFun (fun z hz => a.base.map_source hz)
  have hRaw : ContinuousOn (fun z : Sigma => C.frame i z (σ z)) a.base.source := by
    apply hRead.congr
    intro z hz
    change C.frame i z (σ z) = a.frame (a.base.symm (a.base z)) (σ (a.base.symm (a.base z)))
    rw [a.base.left_inv hz] <;> rfl
  let m : Sigma × V2 → ℝ := fun p => N p.1 ((C.frame i p.1).symm p.2)
  have hm : ContinuousOn m (C.source i ×ˢ (univ : Set V2)) :=
    actualNormalPhysicalSq_positiveChart_continuousOn x d n S hn D7 P₀ g D5 i
  have hIn : ContinuousOn (fun z : Sigma => (z,C.frame i z (σ z))) a.base.source :=
    continuous_id.continuousOn.prodMk hRaw
  have hc : ContinuousOn (fun z : Sigma => m (z,C.frame i z (σ z))) a.base.source :=
    hm.comp hIn (fun z hz => ⟨hi z hz,mem_univ _⟩)
  have h : ContinuousOn (fun z : Sigma => N z (σ z)) a.base.source := by
    apply hc.congr
    intro z hz
    change N z (σ z) = N z ((C.frame i z).symm (C.frame i z (σ z)))
    rw [LinearEquiv.symm_apply_apply]
  exact (h y hj').continuousAt (a.base.open_source.mem_nhds hj')

/-- The actual prospective push-off graph in the original X. It is
qualified below on a common uniform small physical interval. -/
def actualScaledNormalGraph (t : ℝ) (y : Sigma) : X :=
  (actualOriginalTubeCore x d n S hn D7 g D5).endpoint y
    (t • actualOriginalNormalSection x d n S hn D7 y)

/-- All heights in [0,r] lie in the original NE01 tube. At each strictly
positive height, an original surface hit is exactly that same point
and one of the old literal TE09/TE10 zeros. No local sign or integral
class assertion is contained in this theorem. -/
theorem actualOriginalNormalGraph_uniformScale_hits :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ Set.Icc (0 : ℝ) r, ∀ y : Sigma,
        (_root_.Sigma.mk y (t • actualOriginalNormalSection x d n S hn D7 y) :
          NE01.ActualPhysicalNormalTotal x d n S) ∈
          NE01.actualNormalTubeGate x d n S hn D7 P₀ g D5
            (actualOriginalTubeCore x d n S hn D7 g D5).radiusSq) ∧
      ∀ t : ℝ, 0 < t → t ≤ r → ∀ y z : Sigma,
        actualScaledNormalGraph x d n S hn D7 g D5 t y = z.val ↔
          y = z ∧ z ∈ (TE09.actual x d n S hn D7).2.zeros := by
  let U := actualOriginalTubeCore x d n S hn D7 g D5
  let δ : ℝ := U.radiusSq
  let σ := actualOriginalNormalSection x d n S hn D7
  let N := actualNormalPhysicalSq x d n S hn D7 P₀ g D5
  let D := (TE09.actual x d n S hn D7).2
  let E := U.endpoint
  let K := NE01.actualNormalTubeGate x d n S hn D7 P₀ g D5 δ
  have hc := actualOriginalTubeCore_certified x d n S hn D7 g D5
  have hδ : 0 < δ := hc.1
  have hz : ∀ y : Sigma, E y 0 = y.val := hc.2.2.2.1
  have hi : Set.InjOn (fun p : NE01.ActualPhysicalNormalTotal x d n S => E p.1 p.2) K :=
    hc.2.2.2.2.1
  letI : CompactSpace Sigma := (GP031067.actual_closed_surface_law x d n S).1
  have hcont : Continuous (fun y : Sigma => N y (σ y)) :=
    actualOriginalNormalSection_physicalSq_continuous x d n S hn D7 g D5
  obtain ⟨b,hb⟩ : BddAbove (Set.range (fun y : Sigma => N y (σ y))) :=
    (isCompact_range hcont).bddAbove
  let B : ℝ := max 1 b
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBound (y : Sigma) : N y (σ y) ≤ B :=
    (hb (Set.mem_range_self y)).trans (le_max_right _ _)
  let r : ℝ := min 1 (δ / (2 * B))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hδ (mul_pos (by norm_num) hB))
  have hGate (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) r) (y : Sigma) :
      (_root_.Sigma.mk y (t • σ y) : NE01.ActualPhysicalNormalTotal x d n S) ∈ K := by
    have ht1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
    have htB : t ≤ δ / (2 * B) := ht.2.trans (min_le_right _ _)
    have h2B : 0 < 2 * B := mul_pos (by norm_num) hB
    have hLin : t * B ≤ δ / 2 := by
      have h := (le_div_iff₀ h2B).mp htB
      nlinarith only [h]
    have hSq : t^2 ≤ t := by
      have hh := mul_nonneg ht.1 (sub_nonneg.mpr ht1)
      nlinarith only [hh]
    change N y (t • σ y) < δ
    have hN : N y (t • σ y) = t^2 * N y (σ y) :=
      actualNormalPhysicalSq_smul x d n S hn D7 P₀ g D5 y t (σ y)
    rw [hN]
    calc
      t^2 * N y (σ y) ≤ t^2 * B := mul_le_mul_of_nonneg_left (hBound y) (sq_nonneg t)
      _ ≤ t * B := mul_le_mul_of_nonneg_right hSq hB.le
      _ ≤ δ / 2 := hLin
      _ < δ := half_lt_self hδ
  refine ⟨r,hr,hGate,?_⟩
  intro t ht htr y z
  change E y (t • σ y) = z.val ↔ y = z ∧ z ∈ D.zeros
  constructor
  · intro h
    have h0 : (_root_.Sigma.mk z 0 : NE01.ActualPhysicalNormalTotal x d n S) ∈ K := by
      change N z 0 < δ
      have hN₀ : N z 0 = 0 := actualNormalPhysicalSq_zero x d n S hn D7 P₀ g D5 z
      rw [hN₀]
      exact hδ
    have he : (_root_.Sigma.mk y (t • σ y) : NE01.ActualPhysicalNormalTotal x d n S) =
        _root_.Sigma.mk z 0 :=
      hi (hGate t ⟨ht.le,htr⟩ y) h0 (h.trans (hz z).symm)
    have heq : y = z := congrArg _root_.Sigma.fst he
    refine ⟨heq,?_⟩
    subst z
    have htσ : t • σ y = 0 := by
      first
      | exact eq_of_heq ((_root_.Sigma.mk.inj_iff.mp he).2)
      | injection he
    have hσ : σ y = 0 := by
      have hsc := congrArg (fun q : physicalNormalFiber x d n S y => t⁻¹ • q) htσ
      rwa [smul_smul,inv_mul_cancel₀ (ne_of_gt ht),one_smul,smul_zero] at hsc
    exact (D.mem_zeros y).mpr hσ
  · rintro ⟨rfl,h⟩
    have hh : σ y = 0 := (D.mem_zeros y).mp h
    rw [hh,smul_zero]
    exact hz y

#print axioms actualOriginalNormalSection_physicalSq_continuous
#print axioms actualOriginalNormalGraph_uniformScale_hits
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
