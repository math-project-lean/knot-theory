import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualSmoothClosedEmbedding
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions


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
local instance cp045DiagonalAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp045DiagonalAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp045DiagonalAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp045DiagonalAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp045DiagonalAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp045DiagonalAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
open NE01 GC03 GC04 Filter
open scoped Topology
local notation "U₀" => actualOriginalTubeCore x d n S hn D7 g D5
local notation "σ₀" => actualOriginalNormalSection x d n S hn D7
local notation "A₀" => TE09ActualNormal.normalAtlas x d n S hn D7
private abbrev cp045CanonicalBasis : Module.Basis (Fin 2) ℝ V2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
local notation "E₂" => cp045CanonicalBasis
local instance cp045CompactSigma : CompactSpace Sigma := (GP031067.actual_closed_surface_law x d n S).1
local instance cp045HausdorffSigma : T2Space Sigma := GP031054.originalSigmaHausdorff x d S.completion

/-- The actual test map from the two original compact surface factors. -/
def actualNormalGraphDiagonalMap (t : ℝ) : Sigma × Sigma → X × X :=
  Prod.map (Subtype.val : Sigma → X) (actualScaledNormalGraph x d n S hn D7 g D5 t)

/-- At a point of the actual ambient diagonal, take the range of the
literal manifold derivative of the diagonal embedding. -/
def actualDiagonalTangent (a : X) : Submodule ℝ (V4 × V4) :=
  (show V4 →L[ℝ] (V4 × V4) from
    mfderiv I4 (ModelWithCorners.prod I4 I4) (fun w : X => (w,w)) a).toLinearMap.range

def actualDiagonalTangentDifference : (V4 × V4) →ₗ[ℝ] V4 :=
  LinearMap.snd ℝ V4 V4 - LinearMap.fst ℝ V4 V4

private theorem cp045Difference_onto : Function.Surjective actualDiagonalTangentDifference := by
  intro v
  refine ⟨(0,v),?_⟩
  change v - 0 = v
  exact sub_zero v

theorem actualDiagonalTangentDifference_ker (a : X) :
    actualDiagonalTangentDifference.ker = actualDiagonalTangent x d n S a := by
  let D : V4 →L[ℝ] (V4 × V4) :=
    mfderiv I4 (ModelWithCorners.prod I4 I4) (fun w : X => (w,w)) a
  have hi : MDifferentiableAt I4 I4 (id : X → X) a := mdifferentiableAt_id
  have hd : D = (ContinuousLinearMap.id ℝ V4).prod (ContinuousLinearMap.id ℝ V4) := by
    have h := mfderiv_prodMk hi hi
    rw [mfderiv_id] at h
    exact h
  change actualDiagonalTangentDifference.ker = D.toLinearMap.range
  rw [hd]
  apply Submodule.ext
  intro z
  change (z.2 - z.1 = 0) ↔ ∃ v : V4, (v,v) = z
  constructor
  · intro h
    exact ⟨z.1,Prod.ext rfl (sub_eq_zero.mp h).symm⟩
  · rintro ⟨v,hv⟩
    have hl : v = z.1 := congrArg Prod.fst hv
    have hr : v = z.2 := congrArg Prod.snd hv
    exact sub_eq_zero.mpr (hr.symm.trans hl)

/-- The normal quotient of the actual diagonal, in the fixed convention
q(w₁,w₂)=w₂−w₁. Its orientation is transported from the original V4. -/
def actualDiagonalNormalQuotient (a : X) :
    ((V4 × V4) ⧸ actualDiagonalTangent x d n S a) ≃ₗ[ℝ] V4 :=
  ((actualDiagonalTangent x d n S a).quotEquivOfEq actualDiagonalTangentDifference.ker
    (actualDiagonalTangentDifference_ker x d n S a).symm).trans
    (actualDiagonalTangentDifference.quotKerEquivOfSurjective cp045Difference_onto)

theorem actualDiagonalNormalQuotient_mk (a : X) (w : V4 × V4) :
    actualDiagonalNormalQuotient x d n S a ((actualDiagonalTangent x d n S a).mkQ w) =
      actualDiagonalTangentDifference w := by
  simp [actualDiagonalNormalQuotient,Submodule.mkQ_apply]

private def cp045ReverseFirst : (V2 × V2) →ₗ[ℝ] (V2 × V2) :=
  LinearMap.prodMap (-(LinearMap.id : V2 →ₗ[ℝ] V2)) (LinearMap.id : V2 →ₗ[ℝ] V2)

private theorem cp045ReverseFirst_det : LinearMap.det cp045ReverseFirst = 1 := by
  have hdim : Module.finrank ℝ V2 = 2 := by
    rw [Module.finrank_eq_card_basis E₂,Fintype.card_fin]
  have hs : -(LinearMap.id : V2 →ₗ[ℝ] V2) = (-1 : ℝ) • (LinearMap.id : V2 →ₗ[ℝ] V2) := by
    ext v
    simp
  rw [cp045ReverseFirst,LinearMap.det_prodMap,hs,LinearMap.det_smul,hdim]
  norm_num

/-- Signed actual normal-quotient derivative at an original paired zero.
The two input frames and the V4 output orientation are literally CP043's. -/
def ActualNormalGraphDiagonalSigned (t : ℝ) (y : Sigma)
    (hz : y ∈ (TE09.actual x d n S hn D7).2.zeros) : Prop :=
  ∃ (j : (A₀).Index) (_hj : y ∈ ((A₀).chart j).base.source)
    (E : (V2 × V2) ≃ₗ[ℝ] V4),
  let a := (A₀).chart j
  let af : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
  let b := (af.tangentFrame y).symm.toContinuousLinearMap
  let B := b.prodMap b
  let L := fderiv ℝ (a.coefficient σ₀) (a.base y)
  let DF : (V2 × V2) →L[ℝ] (V4 × V4) :=
    mfderiv (ModelWithCorners.prod I2 I2) (ModelWithCorners.prod I4 I4) (actualNormalGraphDiagonalMap x d n S hn D7 g D5 t) (y,y)
  let Q := (actualDiagonalTangent x d n S y.val).mkQ.comp DF.toLinearMap
  let R := (actualDiagonalTangentDifference.comp DF.toLinearMap).comp B.toLinearMap
  let detR := LinearMap.det (E.symm.toLinearMap.comp R)
  let z : (TE09.actual x d n S hn D7).2.Z := ⟨y,((TE09.actual x d n S hn D7).2.mem_zeros y).mp hz⟩
  (actualGP02 x d n S).positive y.val
    (fun k : Fin 4 => E (((Module.Basis.prod E₂ E₂).reindex finSumFinEquiv) k)) ∧
  actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y
    (fun k => b (E₂ k)) ∧
  Function.Surjective Q ∧ detR = t^2 * L.det ∧ detR ≠ 0 ∧
    SignType.sign detR = SignType.sign ((TE09.actual x d n S hn D7).2.verticalDerivative z).det

set_option maxHeartbeats 1600000 in
theorem actualNormalGraphDiagonal_signedAt
    (t : ℝ) (ht : 0 < t) (y : Sigma)
    (hz : y ∈ (TE09.actual x d n S hn D7).2.zeros)
    (hg : ∀ z : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t z)
    (hiSmooth : ContMDiff I2 I4 ∞ (Subtype.val : Sigma → X))
    (hgSmooth : ContMDiff I2 I4 ∞ (actualScaledNormalGraph x d n S hn D7 g D5 t)) :
    ActualNormalGraphDiagonalSigned x d n S hn D7 g D5 t y hz := by
  let c := (U₀).chosen y
  have hc := (actualOriginalTubeCore_certified x d n S hn D7 g D5).2.1 y
  obtain ⟨j,hj,E,hE,hb,hJdet,hJne,hJsign⟩ :=
    actualNormalGraph_localIntersectionSign x d n S hn D7 g D5 c hc.1 t ht y hc.2 hz hg
  let a := (A₀).chart j
  let af : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
  let b := (af.tangentFrame y).symm.toContinuousLinearMap
  let B := b.prodMap b
  let L := fderiv ℝ (a.coefficient σ₀) (a.base y)
  let i : Sigma → X := Subtype.val
  let G := actualScaledNormalGraph x d n S hn D7 g D5 t
  let I : V2 →L[ℝ] V4 := mfderiv I2 I4 i y
  let Dg : V2 →L[ℝ] V4 := mfderiv I2 I4 G y
  let J : (V2 × V2) →ₗ[ℝ] V4 :=
    (I.comp b).toLinearMap.comp (LinearMap.fst ℝ V2 V2) +
      (Dg.comp b).toLinearMap.comp (LinearMap.snd ℝ V2 V2)
  let DF : (V2 × V2) →L[ℝ] (V4 × V4) :=
    mfderiv (ModelWithCorners.prod I2 I2) (ModelWithCorners.prod I4 I4) (actualNormalGraphDiagonalMap x d n S hn D7 g D5 t) (y,y)
  let Q := (actualDiagonalTangent x d n S y.val).mkQ.comp DF.toLinearMap
  let R := (actualDiagonalTangentDifference.comp DF.toLinearMap).comp B.toLinearMap
  let A := E.symm.toLinearMap.comp R
  have hI : MDifferentiableAt I2 I4 i y := (hiSmooth y).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt I2 I4 G y := (hgSmooth y).mdifferentiableAt (by simp)
  have hDF : DF = I.prodMap Dg := by
    exact mfderiv_prodMap (p := (y,y)) hI hG
  have hR : R = J.comp cp045ReverseFirst := by
    apply LinearMap.ext
    intro v
    change actualDiagonalTangentDifference (DF (B v)) = J (cp045ReverseFirst v)
    rw [hDF]
    change Dg (b v.2) - I (b v.1) = I (b (-v.1)) + Dg (b v.2)
    rw [b.map_neg,I.map_neg,sub_eq_add_neg]
    exact add_comm _ _
  have hdet : LinearMap.det A = LinearMap.det (E.symm.toLinearMap.comp J) := by
    change LinearMap.det (E.symm.toLinearMap.comp R) = _
    rw [hR,← LinearMap.comp_assoc,LinearMap.det_comp,cp045ReverseFirst_det,mul_one]
  have hKA : A.ker = ⊥ := by
    by_contra hker
    exact hJne (hdet.symm.trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker))
  have hA : Function.Surjective A := LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hKA)
  have hQ : Function.Surjective Q := by
    intro v
    let K := actualDiagonalNormalQuotient x d n S y.val
    obtain ⟨u,hu⟩ := hA (E.symm (K v))
    refine ⟨B u,K.injective ?_⟩
    change K ((actualDiagonalTangent x d n S y.val).mkQ (DF (B u))) = K v
    rw [actualDiagonalNormalQuotient_mk]
    exact E.symm.injective hu
  exact ⟨j,hj,E,hE,hb,hQ,hdet.trans hJdet,fun h => hJne (hdet.symm.trans h),(congrArg SignType.sign hdet).trans hJsign⟩

/-- Literal DG11 geometric inlet, with no cohomology or intersection-number
assumption: the admissible old push-offs give smooth product maps whose
diagonal preimages are exactly the original finite paired zeros, transverse
in the actual diagonal normal quotient with the old signs. -/
theorem actualNormalGraphDiagonal_transverseSigned :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
    let F := actualNormalGraphDiagonalMap x d n S hn D7 g D5 t
    let G := actualScaledNormalGraph x d n S hn D7 g D5 t
    let Z : Set Sigma := {y | y ∈ (TE09.actual x d n S hn D7).2.zeros}
    let H : Set (Sigma × Sigma) := {p | (F p).1 = (F p).2}
    ContMDiff (ModelWithCorners.prod I2 I2) (ModelWithCorners.prod I4 I4) ∞ F ∧ Topology.IsClosedEmbedding G ∧
      H = (fun y => (y,y)) '' Z ∧ H.Finite ∧
      ∀ (y : Sigma) (hz : y ∈ (TE09.actual x d n S hn D7).2.zeros),
        ActualNormalGraphDiagonalSigned x d n S hn D7 g D5 t y hz := by
  obtain ⟨r,hr,hg,hSmooth,_,hHits⟩ := actualNormalGraph_smoothHomotopy_hits x d n S hn D7 g D5
  have h0 : actualScaledNormalGraph x d n S hn D7 g D5 0 = (Subtype.val : Sigma → X) := by
    funext y
    change (U₀).endpoint y ((0 : ℝ) • σ₀ y) = y.val
    rw [zero_smul]
    exact (actualOriginalTubeCore_certified x d n S hn D7 g D5).2.2.2.1 y
  have hiSmooth : ContMDiff I2 I4 ∞ (Subtype.val : Sigma → X) := by
    rw [← h0]
    exact hSmooth 0 ⟨le_rfl,hr.le⟩
  refine ⟨r,hr,?_⟩
  intro t ht htr
  have hBand := hg t ⟨ht.le,htr⟩
  obtain ⟨hG,hClosed,_⟩ := actualScaledNormalGraph_smoothClosedEmbedding x d n S hn D7 g D5 t hBand
  let F := actualNormalGraphDiagonalMap x d n S hn D7 g D5 t
  let Z : Set Sigma := {y | y ∈ (TE09.actual x d n S hn D7).2.zeros}
  let H : Set (Sigma × Sigma) := {p | (F p).1 = (F p).2}
  have hF : ContMDiff (ModelWithCorners.prod I2 I2) (ModelWithCorners.prod I4 I4) ∞ F := hiSmooth.prodMap hG
  have hHit : H = (fun y => (y,y)) '' Z := by
    ext p
    change p.1.val = actualScaledNormalGraph x d n S hn D7 g D5 t p.2 ↔
      p ∈ (fun y => (y,y)) '' Z
    constructor
    · intro h
      obtain ⟨hy,hz⟩ := (hHits t ht htr p.2 p.1).mp h.symm
      exact ⟨p.1,hz,Prod.ext rfl hy.symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ((hHits t ht htr y y).mpr ⟨rfl,hy⟩).symm
  have hZ : Z.Finite := (TE09.actual x d n S hn D7).2.zeros.finite_toSet
  have hH : H.Finite := by
    rw [hHit]
    exact hZ.image (fun y => (y,y))
  refine ⟨hF,hClosed,hHit,hH,?_⟩
  intro y hz
  exact actualNormalGraphDiagonal_signedAt x d n S hn D7 g D5 t ht y hz hBand hiSmooth hG

#print axioms actualDiagonalTangentDifference_ker
#print axioms actualDiagonalNormalQuotient_mk
#print axioms actualNormalGraphDiagonal_signedAt
#print axioms actualNormalGraphDiagonal_transverseSigned
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
