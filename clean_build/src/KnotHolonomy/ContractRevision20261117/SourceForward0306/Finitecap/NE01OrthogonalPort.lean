import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import P019ReceiverApplications
import NE01GC02ExactReplay

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

section FiberAlgebra
variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup N] [Module ℝ N]

/-- Restriction of a positive ambient bilinear form to test vectors in the
given tangent subspace. The codomain is the algebraic dual of the actual subspace. -/
def metricRestriction (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ) :
    V →ₗ[ℝ] Module.Dual ℝ E where
  toFun v := (g v).toLinearMap.comp E.subtype
  map_add' u v := by ext e; simp
  map_smul' c v := by ext e; simp

/-- Positivity forces the Gram map on the tangent subspace to have zero kernel.
Equal finite dimensions give the unique tangent representer for every dual vector. -/
def tangentGramEquiv (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) : E ≃ₗ[ℝ] Module.Dual ℝ E := by
  let G := (metricRestriction E g).comp E.subtype
  have hinj : Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro e he
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hne
    have h0 : G e = 0 := LinearMap.mem_ker.mp he
    have h0e := DFunLike.congr_fun h0 e
    exact (ne_of_gt (hpos (e : V) hne)) h0e
  refine LinearEquiv.ofBijective G ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]) (f := G)).mp hinj

/-- The actual orthogonal complement defined by the specified metric, not
mathlib's fixed coordinate Euclidean metric. -/
def metricNormal (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ) : Submodule ℝ V :=
  (metricRestriction E g).ker

/-- Subtract the unique tangent representer of the metric pairing against E. -/
def tangentCorrection (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) : V →ₗ[ℝ] E :=
  (tangentGramEquiv E g hpos).symm.toLinearMap.comp (metricRestriction E g)

def ambientNormalProjection (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) : V →ₗ[ℝ] V :=
  LinearMap.id - E.subtype.comp (tangentCorrection E g hpos)

theorem ambientNormalProjection_defect (E : Submodule ℝ V)
    (g : V →L[ℝ] V →L[ℝ] ℝ) (hpos : ∀ v, v ≠ 0 → 0 < g v v) (v : V) :
    v - ambientNormalProjection E g hpos v ∈ E := by
  change v - (v - (tangentCorrection E g hpos v : V)) ∈ E
  rw [sub_sub_cancel]
  exact (tangentCorrection E g hpos v).property

theorem ambientNormalProjection_normal (E : Submodule ℝ V)
    (g : V →L[ℝ] V →L[ℝ] ℝ) (hpos : ∀ v, v ≠ 0 → 0 < g v v) (v : V) :
    ambientNormalProjection E g hpos v ∈ metricNormal E g := by
  have hg : metricRestriction E g (tangentCorrection E g hpos v : V) =
       metricRestriction E g v := (tangentGramEquiv E g hpos).apply_symm_apply _
  change metricRestriction E g (v - (tangentCorrection E g hpos v : V)) = 0
  rw [map_sub, hg, sub_self]

theorem metricNormal_eq_zero (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) {v : V}
    (hE : v ∈ E) (hC : v ∈ metricNormal E g) : v = 0 := by
  by_contra hn
  have hR : metricRestriction E g v = 0 := LinearMap.mem_ker.mp hC
  have h0 : g v v = 0 := DFunLike.congr_fun hR (⟨v,hE⟩ : E)
  exact (ne_of_gt (hpos _ hn)) h0

/-- The correction is intrinsic: a normal representative with the same
tangent coset is unique. This also supplies overlap equality for chart formulas. -/
theorem ambientNormalProjection_unique (E : Submodule ℝ V)
    (g : V →L[ℝ] V →L[ℝ] ℝ) (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    {v z : V} (hE : v-z ∈ E) (hC : z ∈ metricNormal E g) :
    ambientNormalProjection E g hpos v = z := by
  have hET : ambientNormalProjection E g hpos v - z ∈ E := by
    have he := E.sub_mem hE (ambientNormalProjection_defect E g hpos v)
    convert he using 1 <;> abel
  exact sub_eq_zero.mp (metricNormal_eq_zero E g hpos hET
    ((metricNormal E g).sub_mem (ambientNormalProjection_normal E g hpos v) hC))

theorem quotient_normalProjection (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (q : V →ₗ[ℝ] N) (hker : q.ker = E) (v : V) :
    q (ambientNormalProjection E g hpos v) = q v := by
  have h : v - ambientNormalProjection E g hpos v ∈ q.ker := by
    rw [hker]
    exact ambientNormalProjection_defect E g hpos v
  have hz := LinearMap.mem_ker.mp h
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The inverse sends the literal quotient class of v to its metric-orthogonal
representative. No substitution of either the quotient or ambient V occurs. -/
def restrictQuotientEquiv (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (q : V →ₗ[ℝ] N) (hker : q.ker = E) (hsurj : Surjective q) :
    metricNormal E g ≃ₗ[ℝ] N := by
  let f := q.comp (metricNormal E g).subtype
  apply LinearEquiv.ofBijective f
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hv' : (v : V) ∈ q.ker := hv
    have hE : (v : V) ∈ E :=
      Eq.mp (congrArg (fun F : Submodule ℝ V => (v : V) ∈ F) hker) hv'
    exact metricNormal_eq_zero E g hpos hE v.property
  · intro n
    obtain ⟨v,rfl⟩ := hsurj n
    refine ⟨⟨ambientNormalProjection E g hpos v,
      ambientNormalProjection_normal E g hpos v⟩, ?_⟩
    exact quotient_normalProjection E g hpos q hker v

theorem restrictQuotientEquiv_inverse (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (q : V →ₗ[ℝ] N) (hker : q.ker = E) (hsurj : Surjective q) (v : V) :
    ((restrictQuotientEquiv E g hpos q hker hsurj).symm (q v) : V) =
      ambientNormalProjection E g hpos v := by
  let z : metricNormal E g :=
    ⟨ambientNormalProjection E g hpos v, ambientNormalProjection_normal E g hpos v⟩
  have hz : (restrictQuotientEquiv E g hpos q hker hsurj) z = q v :=
    quotient_normalProjection E g hpos q hker v
  rw [← hz, LinearEquiv.symm_apply_apply]
/-- A transparent finite-dimensional orthogonal-lift port; keeping this
structure polymorphic prevents dependent elaboration from unfolding the entire
actual cap atlas to synthesize each of its six fields. -/
structure OrthogonalLiftPort (E : Submodule ℝ V) (h : V →L[ℝ] V →L[ℝ] ℝ)
    (q : V →ₗ[ℝ] N) where
  equiv : metricNormal E h ≃ₗ[ℝ] N
  forward : ∀ (v : metricNormal E h), equiv v = q (v : V)
  kernel_exact : q.ker = E
  complement_rank : Module.finrank ℝ (metricNormal E h) = 2
  inverse_defect : ∀ (v : V), v - (equiv.symm (q v) : V) ∈ E
  inverse_orthogonal : ∀ (v : V) (t : E), h (equiv.symm (q v) : V) t = 0

/-- This constructor is entirely finite-dimensional algebra. In the actual
application its hypotheses are discharged by GC02 positivity and GP04's
literal quotient laws. -/
def buildOrthogonalLiftPort (E : Submodule ℝ V) (h : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < h v v) (q : V →ₗ[ℝ] N)
    (hk : q.ker = E) (hs : Surjective q) (hr : Module.finrank ℝ N = 2) :
    OrthogonalLiftPort E h q := by
  let e := restrictQuotientEquiv E h hpos q hk hs
  refine ⟨e, (fun _ => rfl), hk, e.finrank_eq.trans hr, ?_, ?_⟩
  · intro v
    change v - (e.symm (q v) : V) ∈ E
    rw [restrictQuotientEquiv_inverse E h hpos q hk hs v]
    exact ambientNormalProjection_defect E h hpos v
  · intro v t
    have hz : metricRestriction E h (e.symm (q v) : V) = 0 :=
      LinearMap.mem_ker.mp (e.symm (q v)).property
    exact DFunLike.congr_fun hz t
end FiberAlgebra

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

/-- The closed original X has the GP02 ordinary smooth atlas. GC02 supplies
its auxiliary metric without a new metric premise, retaining the exact
existing native physical datum separately. The capped compact carrier in
the earlier GC02 collar constructor is not substituted for X. -/
def actualAuxiliaryMetric :
    GC02Data I4 I4 (M := X) (B := X) none g :=
  buildGC02NoCollar I4 (Or.inr (by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4
    simp [finrank_euclideanSpace_fin])) g

/-- Pointwise NE01 port on the actual ambient tangent spaces. Subsequent
global smooth tube/endpoint data are intentionally not asserted here. -/
abbrev tangentPlaneAt (y : Sigma) : Submodule ℝ V4 :=
  (mfderiv I2 I4 (Subtype.val : Sigma → X) y).toLinearMap.range

abbrev actualMetricAt (y : Sigma) : V4 →L[ℝ] V4 →L[ℝ] ℝ :=
  (actualAuxiliaryMetric x d n S g).metric y.val

abbrev actualQuotientAt (A : GP04Data x d n S hn D7 P) (y : Sigma) :
    V4 →ₗ[ℝ] physicalNormalFiber x d n S y :=
  GP04Receivers.NE01.quotient x d n S hn D7 P
    (GP04Receivers.NE01.receive x d n S hn D7 P A) y

theorem actualAuxiliaryMetric_retained :
    (actualAuxiliaryMetric x d n S g).retainedPhysical = g :=
  (actualAuxiliaryMetric x d n S g).physical_unchanged

abbrev ActualOrthogonalLiftData (A : GP04Data x d n S hn D7 P) (y : Sigma) :=
  OrthogonalLiftPort (tangentPlaneAt x d n S y) (actualMetricAt x d n S g y)
    (actualQuotientAt x d n S hn D7 P A y)

/-- A non-vacuous original NE01 construction: each actual GP04 physical
quotient class has exactly one GC02-orthogonal representative. -/
def actualAuxiliaryOrthogonalLift (y : Sigma) :
    ActualOrthogonalLiftData x d n S hn D7 P g (GP04.actual x d n S hn D7 P g D5) y := by
  let A := GP04.actual x d n S hn D7 P g D5
  let q := actualQuotientAt x d n S hn D7 P A y
  let E := tangentPlaneAt x d n S y
  let h := actualMetricAt x d n S g y
  have hpos : ∀ v, v ≠ 0 → 0 < h v v := (actualAuxiliaryMetric x d n S g).metric_pos y.val
  obtain ⟨hk,hs,hr⟩ := GP04Receivers.NE01.quotient_exact_rank x d n S hn D7 P
    (GP04Receivers.NE01.receive x d n S hn D7 P A) y
  exact buildOrthogonalLiftPort E h hpos q hk hs hr

/-- Actual downstream computation, not just parameter carriage: lifting a
literal quotient class and projecting it gives the unchanged original mkQ.
The returned vector is orthogonal to every derivative tangent vector. -/
theorem actualOrthogonalLift_readback (y : Sigma) (v : V4) :
    let A := GP04.actual x d n S hn D7 P g D5
    let Q := actualQuotientAt x d n S hn D7 P A y
    let L := actualAuxiliaryOrthogonalLift x d n S hn D7 P g D5 y
    Q (L.equiv.symm (Q v) : V4) = (actualTangentPlane x d n S y).mkQ v ∧
    (∀ t : tangentPlaneAt x d n S y,
      actualMetricAt x d n S g y (L.equiv.symm (Q v) : V4) t = 0) := by
  let A := GP04.actual x d n S hn D7 P g D5
  let Q := actualQuotientAt x d n S hn D7 P A y
  let L := actualAuxiliaryOrthogonalLift x d n S hn D7 P g D5 y
  change Q (L.equiv.symm (Q v) : V4) = (actualTangentPlane x d n S y).mkQ v ∧ _
  refine ⟨?_, L.inverse_orthogonal v⟩
  rw [← L.forward (L.equiv.symm (Q v)), LinearEquiv.apply_symm_apply]
  exact GP04Receivers.actual_NE01_call x d n S hn D7 P g D5 y v

#print axioms actualAuxiliaryMetric
#print axioms actualAuxiliaryOrthogonalLift
#print axioms actualOrthogonalLift_readback

/-- Orthogonal section of the original projection. -/
def actualOrthogonalRepresentative (y : Sigma) : physicalNormalFiber x d n S y →ₗ[ℝ] V4 :=
  (metricNormal (tangentPlaneAt x d n S y) (actualMetricAt x d n S g y)).subtype.comp
    (actualAuxiliaryOrthogonalLift x d n S hn D7 P g D5 y).equiv.symm.toLinearMap

theorem actualOrthogonalRepresentative_section (y : Sigma) (q : physicalNormalFiber x d n S y) :
    physicalNormalProjection x d n S y
      (actualOrthogonalRepresentative x d n S hn D7 P g D5 y q) = q := by
  let L := actualAuxiliaryOrthogonalLift x d n S hn D7 P g D5 y
  change actualQuotientAt x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5) y
    (L.equiv.symm q : V4) = q
  rw [← L.forward (L.equiv.symm q), LinearEquiv.apply_symm_apply]

theorem actualOrthogonalRepresentative_positive
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (y : Sigma) (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (b : Module.Basis (Fin 2) ℝ V2)
    (hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b) :
    let c := TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y)
    let S₀ := tangentNormalSplitting x d n S hn D7 P y
    let L := actualOrthogonalRepresentative x d n S hn D7 P g D5 y
    (actualGP02 x d n S).positive y.val
      (fun k : Fin 4 => S₀ (((b.prod c).reindex finSumFinEquiv k).1, 0) +
        L (((b.prod c).reindex finSumFinEquiv k).2)) := by
  let c := TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y)
  let B := tangentNormalSplitting x d n S hn D7 P y
  let L := actualOrthogonalRepresentative x d n S hn D7 P g D5 y
  let A := GP04.actual x d n S hn D7 P g D5
  apply (A.ambient_orientation _ _).mpr
  apply (actualAmbientOrientation_ray x d n S hn D7 P y.val _).mp
  let F : AlternatingMap ℝ V4 ℝ (Fin 4) :=
    ((actualAmbientOrientation x d n S hn D7 P).topForm y.val).toAlternatingMap
  have h := P018.TE09.topForm_lift_replacement_of_projection B
    (physicalNormalProjection x d n S y) L
    (fun p => normalProjection_splitting x d n S hn D7 P y p.1 p.2)
    (actualOrthogonalRepresentative_section x d n S hn D7 P g D5 y)
    b c finSumFinEquiv F
  have hpos : 0 < F (((b.prod c).map B).reindex finSumFinEquiv) :=
    (actualAmbientOrientation_ray x d n S hn D7 P y.val _).mpr
      (A.normal.tangent_first_physical_orientation i y hy b hb)
  change 0 < F (fun k : Fin 4 => B (((b.prod c).reindex finSumFinEquiv k).1, 0) +
    L (((b.prod c).reindex finSumFinEquiv k).2))
  exact hpos.trans_eq h.symm

#print axioms actualOrthogonalRepresentative
#print axioms actualOrthogonalRepresentative_positive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
