import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01ZeroDerivativePhysical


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
local instance cp037TubeForwardAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp037TubeForwardAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp037TubeForwardAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp037TubeForwardAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp037TubeForwardAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp037TubeForwardAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

/-- Exact raw domain of one retained GP04 physical quotient chart over
the open CP025 patch and one common actual physical squared radius. -/
def actualNormalTubePatchDomain
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) (δ : ℝ) : Set (V2 × V2) :=
  let α := extChartAt (M := Sigma) I2 (v.val.frameIndex.1 : Sigma)
  {z | z.1 ∈ α.target ∧
    let p := actualNormalCompactSeedDecode x d n S hn D7 P g D5 c v z
    p.1 ∈ v.val.innerOpen ∧ actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ}


theorem actualNormalTubePatchDomain_open
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) (δ : ℝ) :
    IsOpen (actualNormalTubePatchDomain x d n S hn D7 P g D5 c v δ) := by
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let α := extChartAt (M := Sigma) I2 aσ
  let W := v.val.innerOpen
  let D := actualNormalTubePatchDomain x d n S hn D7 P g D5 c v δ
  let B : Sigma × V2 → ℝ := fun p =>
    actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 ((C.frame i p.1).symm p.2)
  let U := C.source i ×ˢ (univ : Set V2)
  let t : V2 × V2 → Sigma × V2 := fun z => (α.symm z.1,z.2)
  have hU : IsOpen U := (C.source_open i).prod isOpen_univ
  have hB : ContinuousOn B U := actualNormalPhysicalSq_positiveChart_continuousOn x d n S hn D7 P g D5 i
  have hα : IsOpen α.target := isOpen_extChartAt_target (I := I2) (M := Sigma) aσ
  change IsOpen D
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have ha : z.1 ∈ α.target := hz.1
  have hy : α.symm z.1 ∈ W := hz.2.1
  have hb : B (t z) < δ := hz.2.2
  have hmem : t z ∈ U := ⟨v.property.2.2.2.1 (subset_closure hy),mem_univ _⟩
  have ht₁ : ContinuousAt (fun p : V2 × V2 => α.symm p.1) z :=
    ContinuousAt.comp (f := Prod.fst) (g := ⇑α.symm)
      (continuousAt_extChartAt_symm'' ha) continuousAt_fst
  have ht : ContinuousAt t z := ht₁.prodMk continuousAt_snd
  have hBt : ContinuousAt (fun p => B (t p)) z :=
    ContinuousAt.comp (f := t) (g := B) ((hB _ hmem).continuousAt (hU.mem_nhds hmem)) ht
  exact Filter.inter_mem (continuousAt_fst.eventually (hα.mem_nhds ha))
    (Filter.inter_mem (ht₁.eventually (v.property.1.mem_nhds hy))
      (hBt.eventually (isOpen_Iio.mem_nhds hb)))

/-- The exact actual ambient chart representation of the global endpoint,
after decoding the original physical quotient chart. -/
def actualNormalTubePatchForward
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X) (z : V2 × V2) : Coord 4 :=
  let p := actualNormalCompactSeedDecode x d n S hn D7 P g D5 c v z
  let β := extChartAt (M := X) I4 (v.val.frameIndex.1.val : X)
  actualNormalExpChartEncoding.symm (β (endpoint p.1 p.2))

/-- Pointwise regularity of the retained chart is the regularity of the
literal forward endpoint in the original physical bundle coordinates. -/
theorem actualNormalTubePatchForward_matches
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (δ : ℝ) (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X)
    (hlocal : ∀ y ∈ closure v.val.innerOpen, ∀ q : physicalNormalFiber x d n S y,
      actualNormalPhysicalSq x d n S hn D7 P g D5 y q < δ →
      endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y q ∧
      let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q
      z ∈ v.val.inverseChart.source ∧ ContDiffAt ℝ ∞ (⇑v.val.inverseChart) z) :
    let D := actualNormalTubePatchDomain x d n S hn D7 P g D5 c v δ
    let F := actualNormalTubePatchForward x d n S hn D7 P g D5 c v endpoint
    Set.EqOn F (⇑v.val.inverseChart) D ∧ ContDiffOn ℝ ∞ F D := by
  dsimp only
  let H := v.val.inverseChart
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  let e := actualNormalExpChartEncoding
  let C := positiveFrameCover x d n S hn D7 P
  let D := actualNormalTubePatchDomain x d n S hn D7 P g D5 c v δ
  let F := actualNormalTubePatchForward x d n S hn D7 P g D5 c v endpoint
  let Q := actualNormalCompactSeedDecode x d n S hn D7 P g D5 c v
  let K := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v
  have h (z : V2 × V2) (hz : z ∈ D) : F z = H z ∧ ContDiffAt ℝ ∞ (⇑H) z := by
    let p := Q z
    have ha : z.1 ∈ α.target := hz.1
    have hp : p.1 ∈ v.val.innerOpen := hz.2.1
    have hnrm : actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ := hz.2.2
    have hK : K p.1 p.2 = z := by
      change (α (α.symm z.1), (C.frame i (α.symm z.1)) ((C.frame i (α.symm z.1)).symm z.2)) = z
      exact Prod.ext (α.right_inv ha) ((C.frame i (α.symm z.1)).apply_symm_apply z.2)
    have he : endpoint p.1 p.2 = β.symm (e (H (K p.1 p.2))) ∧
        K p.1 p.2 ∈ H.source ∧ ContDiffAt ℝ ∞ (⇑H) (K p.1 p.2) :=
      hlocal p.1 (subset_closure hp) p.2 hnrm
    rw [hK] at he
    obtain ⟨_,hdata⟩ := v.property.2.2.2.2.2
    have ht : e (H z) ∈ β.target := hdata.2.2.2.2.2.2.2.1 (H.map_source he.2.1)
    have hF : F z = H z := by
      change e.symm (β (endpoint p.1 p.2)) = H z
      rw [he.1,β.right_inv ht,e.symm_apply_apply]
    exact ⟨hF,he.2.2⟩
  have hF : Set.EqOn F (⇑H) D := fun z hz => (h z hz).1
  have hHs : ContDiffOn ℝ ∞ (⇑H) D := fun z hz => (h z hz).2.contDiffWithinAt
  exact ⟨hF,hHs.congr hF⟩


/-- The actual dependent total space: not a product with an arbitrary
normal plane or a reoriented quotient. -/
abbrev ActualPhysicalNormalTotal :=
  _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y)

def actualNormalTubeGate (δ : ℝ) : Set (ActualPhysicalNormalTotal x d n S) :=
  {p | actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ}

def actualNormalTubeImage
    (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X) (δ : ℝ) : Set X :=
  (fun p : ActualPhysicalNormalTotal x d n S => endpoint p.1 p.2) ''
    actualNormalTubeGate x d n S hn D7 P g D5 δ

def actualNormalTubePatchImage
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X) (δ : ℝ) : Set X :=
  (fun p : ActualPhysicalNormalTotal x d n S => endpoint p.1 p.2) ''
    {p | p.1 ∈ v.val.innerOpen ∧ p ∈ actualNormalTubeGate x d n S hn D7 P g D5 δ}

/-- The actual stored coordinates, endpoint and dependent inverse on
its literal image. The alias avoids synthetic record injectivity over
large dependent chart types; there is no mathematical quotienting. -/
abbrev ActualNormalTubeCore :=
  Finset Sigma × (∀ c : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) ×
    _root_.Sigma (fun δ : ℝ =>
      _root_.Sigma (fun E : ∀ y : Sigma, physicalNormalFiber x d n S y → X =>
        (actualNormalTubeImage x d n S hn D7 P g D5 E δ → ActualPhysicalNormalTotal x d n S) ×
          (Sigma → Sigma)))

namespace ActualNormalTubeCore
variable {x d n S hn D7 P g D5}
variable (U : ActualNormalTubeCore x d n S hn D7 P g D5)
abbrev centers : Finset Sigma := U.1
abbrev patch (c : Sigma) : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c := U.2.1 c
abbrev radiusSq : ℝ := U.2.2.1
abbrev endpoint (y : Sigma) (q : physicalNormalFiber x d n S y) : X := U.2.2.2.1 y q
abbrev chosen (y : Sigma) : Sigma := U.2.2.2.2.2 y
abbrev inverse (u : actualNormalTubeImage x d n S hn D7 P g D5 U.endpoint U.radiusSq) :
    ActualPhysicalNormalTotal x d n S := U.2.2.2.2.1 u
end ActualNormalTubeCore

def actualNormalTubeForwardLaw
    (U : ActualNormalTubeCore x d n S hn D7 P g D5) : Prop :=
  ∀ c ∈ U.centers,
    let D := actualNormalTubePatchDomain x d n S hn D7 P g D5 c (U.patch c) U.radiusSq
    let F := actualNormalTubePatchForward x d n S hn D7 P g D5 c (U.patch c) U.endpoint
    IsOpen D ∧ Set.EqOn F (⇑(U.patch c).val.inverseChart) D ∧ ContDiffOn ℝ ∞ F D

def actualNormalTubeInverseLaw
    (U : ActualNormalTubeCore x d n S hn D7 P g D5) : Prop :=
  ∀ c ∈ U.centers,
    let V := actualNormalTubePatchImage x d n S hn D7 P g D5 c (U.patch c) U.endpoint U.radiusSq
    let β := extChartAt (M := X) I4 ((U.patch c).val.frameIndex.1.val : X)
    IsOpen V ∧ ∀ u : actualNormalTubeImage x d n S hn D7 P g D5 U.endpoint U.radiusSq, u.val ∈ V →
      u.val ∈ β.source ∧
      U.inverse u = actualNormalCompactSeedDecode x d n S hn D7 P g D5 c (U.patch c)
        (actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c (U.patch c) u.val) ∧
      actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c (U.patch c) (U.inverse u).1 (U.inverse u).2 =
        actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c (U.patch c) u.val ∧
      ContDiffAt ℝ ∞ (⇑(U.patch c).val.inverseChart.symm) (actualNormalExpChartEncoding.symm (β u.val))

def actualNormalTubeZeroChartLaw
    (U : ActualNormalTubeCore x d n S hn D7 P g D5) : Prop :=
  ∀ c ∈ U.centers, ∀ y ∈ closure (U.patch c).val.innerOpen,
    let i := (U.patch c).val.frameIndex
    let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c (U.patch c) y 0
    HasFDerivAt (⇑(U.patch c).val.inverseChart)
      (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y) z ∧
    (∀ (u : V2) (q : physicalNormalFiber x d n S y),
      actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y u q =
        (show V4 from mfderiv I2 I4 (Subtype.val : Sigma → X) y u) +
          actualOrthogonalRepresentative x d n S hn D7 P g D5 y q) ∧
    (∀ q : physicalNormalFiber x d n S y, physicalNormalProjection x d n S y
      (actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y 0 q) = q) ∧
    ∀ b : Module.Basis (Fin 2) ℝ V2,
      actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b →
      let bN := TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y)
      (actualGP02 x d n S).positive y.val
        (fun k : Fin 4 => actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y
          (((b.prod bN).reindex finSumFinEquiv k).1) (((b.prod bN).reindex finSumFinEquiv k).2))

/-- Exact laws on the same original data. -/
def actualNormalTubeAllLaws (U : ActualNormalTubeCore x d n S hn D7 P g D5) : Prop :=
  0 < U.radiusSq ∧
  (∀ y, U.chosen y ∈ U.centers ∧ y ∈ (U.patch (U.chosen y)).val.innerOpen) ∧
  (∀ (y : Sigma) (q : physicalNormalFiber x d n S y),
    U.endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5
      (U.chosen y) (U.patch (U.chosen y)) y q) ∧
  (∀ y, U.endpoint y 0 = y.val) ∧
  Set.InjOn (fun p : ActualPhysicalNormalTotal x d n S => U.endpoint p.1 p.2)
    (actualNormalTubeGate x d n S hn D7 P g D5 U.radiusSq) ∧
  IsOpen (actualNormalTubeImage x d n S hn D7 P g D5 U.endpoint U.radiusSq) ∧
  (∀ u, U.inverse u ∈ actualNormalTubeGate x d n S hn D7 P g D5 U.radiusSq ∧
    U.endpoint (U.inverse u).1 (U.inverse u).2 = u.val) ∧
  (∀ p (hp : p ∈ actualNormalTubeGate x d n S hn D7 P g D5 U.radiusSq),
    U.inverse ⟨U.endpoint p.1 p.2,⟨p,hp,rfl⟩⟩ = p) ∧
  (∀ y (hu : y.val ∈ actualNormalTubeImage x d n S hn D7 P g D5 U.endpoint U.radiusSq),
    U.inverse ⟨y.val,hu⟩ = _root_.Sigma.mk y 0) ∧
  actualNormalTubeForwardLaw x d n S hn D7 P g D5 U ∧
  actualNormalTubeInverseLaw x d n S hn D7 P g D5 U ∧
  actualNormalTubeZeroChartLaw x d n S hn D7 P g D5 U

/-- C0306-325: the original physical tube data with all exact laws.
Use a subtype to record the proofs without a second atlas or any
generated equality principle for large dependent geometric records. -/
def _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01Data :=
  {U : ActualNormalTubeCore x d n S hn D7 P g D5 // actualNormalTubeAllLaws x d n S hn D7 P g D5 U}

set_option maxHeartbeats 2200000 in
/-- Assemble the exact global NE01 contract, using one witness throughout
so the forward, inverse, zero-jet and orientation all use the same E. -/
theorem actualNormalTube_exists : Nonempty (NE01Data x d n S hn D7 P g D5) := by
  classical
  obtain ⟨centers,patch,δ,pick,E,hδ,hpick,hE,hzero,hinj,hlocal⟩ :=
    actualNormalFinitePhysicalEndpoint_smoothInverseCharts x d n S hn D7 P g D5
  let N := ActualPhysicalNormalTotal x d n S
  let F : N → X := fun p => E p.1 p.2
  let D := actualNormalTubeGate x d n S hn D7 P g D5 δ
  let Q := actualNormalTubeImage x d n S hn D7 P g D5 E δ
  let L : Sigma → Set N := fun c => {p | p.1 ∈ (patch c).val.innerOpen ∧ p ∈ D}
  have hpatch := fun c (hc : c ∈ centers) =>
    actualNormalCompactSeedEndpointImage_open_inverse x d n S hn D7 P g D5 c (patch c) δ E
      (fun y hy q hq => let h := hlocal c hc y hy q hq; ⟨h.1,h.2.1,h.2.2.2.2.2.2⟩)
  have hunion : Q = ⋃ c ∈ centers, F '' L c := by
    ext u
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact mem_iUnion.2 ⟨pick p.1, mem_iUnion.2 ⟨(hpick p.1).1,
        ⟨p,⟨(hpick p.1).2,hp⟩,rfl⟩⟩⟩
    · intro hu
      rcases mem_iUnion.1 hu with ⟨c,hc⟩
      rcases mem_iUnion.1 hc with ⟨_,p,hp,he⟩
      exact ⟨p,hp.2,he⟩
  have hQ : IsOpen Q := by
    rw [hunion]
    exact isOpen_iUnion (fun c => isOpen_iUnion (fun hc => (hpatch c hc).1))
  have hpre : ∀ u : Q, ∃ p : N, p ∈ D ∧ F p = u.val := fun u => u.property
  let inv : Q → N := fun u => Classical.choose (hpre u)
  have hInv : ∀ u : Q, inv u ∈ D ∧ F (inv u) = u.val := fun u => Classical.choose_spec (hpre u)
  let A : ActualNormalTubeCore x d n S hn D7 P g D5 :=
    ⟨centers,patch,⟨δ,⟨E,inv,pick⟩⟩⟩
  let u0 : {U : ActualNormalTubeCore x d n S hn D7 P g D5 //
      actualNormalTubeAllLaws x d n S hn D7 P g D5 U} := ⟨A, by
    refine ⟨hδ,hpick,hE,hzero,hinj,hQ,hInv,?_,?_,?_,?_,?_⟩
    · intro p hp
      exact hinj (hInv _).1 hp (hInv _).2
    · intro y hy
      let p : N := ⟨y,0⟩
      have hp : p ∈ D := by
        change actualNormalPhysicalSq x d n S hn D7 P g D5 y 0 < δ
        rw [actualNormalPhysicalSq_zero]
        exact hδ
      exact hinj (hInv ⟨y.val,hy⟩).1 hp ((hInv ⟨y.val,hy⟩).2.trans (hzero y).symm)
    · unfold actualNormalTubeForwardLaw
      intro c hc
      refine ⟨actualNormalTubePatchDomain_open x d n S hn D7 P g D5 c (patch c) δ, ?_⟩
      apply actualNormalTubePatchForward_matches
      intro y hy q hq
      have h := hlocal c hc y hy q hq
      exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩
    · unfold actualNormalTubeInverseLaw
      intro c hc
      have h := hpatch c hc
      refine ⟨h.1,?_⟩
      intro u hu
      obtain ⟨hs,hL,he,hsm⟩ := h.2 u.val hu
      refine ⟨hs,hinj (hInv u).1 hL.2 ((hInv u).2.trans he.symm),?_,hsm⟩
      obtain ⟨p,hp,heq⟩ : ∃ p : N, p ∈ L c ∧ F p = u.val := hu
      have hInvP : inv u = p := hinj (hInv u).1 hp.2 ((hInv u).2.trans heq.symm)
      let v := patch c
      let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v p.1 p.2
      let H := v.val.inverseChart
      let e := actualNormalExpChartEncoding
      let β := extChartAt (M := X) I4 (v.val.frameIndex.1.val : X)
      have hphys := hlocal c hc p.1 (subset_closure hp.1) p.2 hp.2
      have hz : z ∈ H.source := hphys.2.1
      obtain ⟨_,hmdat⟩ := v.property.2.2.2.2.2
      have hβ : e (H z) ∈ β.target := hmdat.2.2.2.2.2.2.2.1 (H.map_source hz)
      have hval : u.val = β.symm (e (H z)) := heq.symm.trans hphys.1
      have hraw : actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c v u.val = z := by
        change H.symm (e.symm (β u.val)) = z
        rw [hval,β.right_inv hβ,e.symm_apply_apply,H.left_inv hz]
      change actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v (inv u).1 (inv u).2 =
        actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c v u.val
      rw [hInvP]
      exact hraw.symm
    · unfold actualNormalTubeZeroChartLaw
      intro c hc y hy
      let i := (patch c).val.frameIndex
      have hs : y ∈ (positiveFrameCover x d n S hn D7 P).source i := (patch c).property.2.2.2.1 hy
      have h := actualNormalCompactSeedZeroDerivative_physical x d n S hn D7 P g D5 c (patch c) y hy
      exact ⟨h.1,actualNormalExpPhysicalZeroDerivative_readback x d n S hn D7 P g D5 i y hs,h.2.2⟩⟩
  exact ⟨u0⟩

/-- The selected actual tube data, not a new unconstrained provider. -/
def actualNormalTube : NE01Data x d n S hn D7 P g D5 :=
  Classical.choice (actualNormalTube_exists x d n S hn D7 P g D5)

#print axioms actualNormalTubePatchDomain_open
#print axioms actualNormalTubePatchForward_matches
#print axioms actualNormalTube_exists
#print axioms actualNormalTube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
