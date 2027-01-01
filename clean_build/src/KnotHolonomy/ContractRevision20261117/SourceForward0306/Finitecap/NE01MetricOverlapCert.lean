import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01MetricOverlap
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
open scoped Topology BigOperators Matrix

private def ne01LiteralEncodedMetric (a : X) (q : Coord 4) :
    Coord 4 →L[ℝ] Coord 4 →L[ℝ] ℝ :=
  let e := actualNormalExpChartEncoding
  let L := e.toContinuousLinearMap
  let m := (actualAuxiliaryMetric x d n S g).metric
  let z := (extChartAt (M := X) I4 a).symm (e q)
  (L.precomp ℝ).comp ((GC02.chartTensorRepr I4 m a z).comp L)

private theorem ne01LiteralEncodedMetric_symm (a : X) (q u v : Coord 4) :
    ne01LiteralEncodedMetric x d n S g a q u v =
      ne01LiteralEncodedMetric x d n S g a q v u := by
  let e := actualNormalExpChartEncoding
  let z := (extChartAt (M := X) I4 a).symm (e q)
  let t := trivializationAt V4 (TangentSpace I4) a
  exact (actualAuxiliaryMetric x d n S g).metric_symm z
    (t.symmL ℝ z (e u)) (t.symmL ℝ z (e v))

private theorem ne01_literalBasisEval (a : X) (q u v : Coord 4) :
    ne01LiteralEncodedMetric x d n S g a q u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        u i * actualNormalExpMetricCoeff x d n S g a q i j * v j := by
  let B := ne01LiteralEncodedMetric x d n S g a q
  change B u v = ∑ i : Fin 4, ∑ j : Fin 4,
      u i * B (axisVector i) (axisVector j) * v j
  conv_lhs => rw [← axis_decomp u, ← axis_decomp v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualNormalExpMetricCoeff_contDiffAt (a : X) (q : Coord 4)
    (hq : actualNormalExpChartEncoding q ∈ (extChartAt (M := X) I4 a).target)
    (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun r => actualNormalExpMetricCoeff x d n S g a r i j) q := by
  let M := actualAuxiliaryMetric x d n S g
  let aExt := extChartAt (M := X) I4 a
  let e := actualNormalExpChartEncoding
  let U : Set (Coord 4) := e ⁻¹' aExt.target
  have hmap : MapsTo aExt.symm aExt.target ((chartAt V4 a).source ∩ Set.univ) := by
    intro r hr
    have hr' : aExt.symm r ∈ aExt.source := aExt.map_target hr
    exact ⟨(extChartAt_source I4 a) ▸ hr',Set.mem_univ _⟩
  have H1 := (M.metric_smooth a).comp (contMDiffOn_extChartAt_symm a) hmap
  have H2 := contMDiffOn_iff_contDiffOn.mp H1
  have hE : MapsTo e U aExt.target := fun _ hr => hr
  have C := H2.comp e.contDiff.contDiffOn hE
  have Ci : ContDiffOn ℝ ∞ (fun _ : Coord 4 => e (axisVector i)) U := contDiffOn_const
  have Cj : ContDiffOn ℝ ∞ (fun _ : Coord 4 => e (axisVector j)) U := contDiffOn_const
  have hQ : ContDiffOn ℝ ∞ (fun r => actualNormalExpMetricCoeff x d n S g a r i j) U :=
    (C.clm_apply Ci).clm_apply Cj
  have hOpen : IsOpen U := (isOpen_extChartAt_target (I := I4) a).preimage e.continuous
  exact (hQ q hq).contDiffAt (hOpen.mem_nhds hq)

theorem actualNormalExpMetricCoeff_posDef (a : X) (q : Coord 4)
    (hq : actualNormalExpChartEncoding q ∈ (extChartAt (M := X) I4 a).target) :
    (actualNormalExpMetricCoeff x d n S g a q).PosDef := by
  let e := actualNormalExpChartEncoding
  let A := extChartAt (M := X) I4 a
  let z := A.symm (e q)
  let t := trivializationAt V4 (TangentSpace I4) a
  let H := actualAuxiliaryMetric x d n S g
  have hz : z ∈ A.source := A.map_target hq
  have hz' : z ∈ (chartAt V4 a).source := by simpa only [A,extChartAt_source] using hz
  have ht : z ∈ t.baseSet := by
    simpa only [t,TangentBundle.trivializationAt_baseSet] using hz'
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial]
    exact ne01LiteralEncodedMetric_symm x d n S g a q (axisVector j) (axisVector i)
  · intro v hv
    have hne : t.symmL ℝ z (e v) ≠ 0 := by
      intro hz0
      have hs := t.continuousLinearMapAt_symmL (R := ℝ) ht (e v)
      have h1 := congrArg (fun u => t.continuousLinearMapAt ℝ z u) hz0
      rw [map_zero] at h1
      exact hv (e.injective (hs.symm.trans (h1.trans e.map_zero.symm)))
    have hh : 0 < ne01LiteralEncodedMetric x d n S g a q v v :=
      H.metric_pos z _ hne
    have eq : dotProduct (star v) (Matrix.mulVec (actualNormalExpMetricCoeff x d n S g a q) v) =
        ne01LiteralEncodedMetric x d n S g a q v v := by
      rw [ne01_literalBasisEval]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rwa [eq]

/-- Actual GC04 transition certificate: both chart coefficients are the
same already chosen named GC02 metric on the fixed ordinary original X. -/
theorem actualNormalExpMetricOverlap (a b : X) (q : Coord 4)
    (hq : q ∈ actualNormalExpMetricOverlapDomain x d n S a b) :
    MetricOverlapAt (actualNormalExpMetricCoeff x d n S g a)
      (actualNormalExpMetricCoeff x d n S g b)
      (actualNormalExpOverlapChange x d n S a b) q := by
  let e := actualNormalExpChartEncoding
  let A := extChartAt (M := X) I4 a
  let B := extChartAt (M := X) I4 b
  let F := actualNormalExpOverlapChange x d n S a b
  have ha : e q ∈ A.target := hq.1
  have hb : e (F q) ∈ B.target :=
    (actualNormalExpMetricOverlapChange_inverse x d n S a b q hq).1.1
  have hs : e q ∈ (A.symm.trans B).source := by
    change e q ∈ A.target ∧ A.symm (e q) ∈ B.source
    exact hq
  have huniv : Set.range (I4 : V4 → V4) = Set.univ := by
    change Set.range (id : V4 → V4) = Set.univ
    exact Set.range_id
  have H := contDiffWithinAt_ext_coord_change (I := I4) (n := ∞) b a hs
  have H0 : ContDiffAt ℝ ∞ ((B : X → V4) ∘ (A.symm : V4 → X)) (e q) := by
    rw [huniv,contDiffWithinAt_univ] at H
    exact H
  have H1 : ContDiffAt ℝ ∞ (fun r : Coord 4 => B (A.symm (e r))) q :=
    H0.comp q e.contDiff.contDiffAt
  have H2 : ContDiffAt ℝ ∞ F q := e.symm.contDiff.contDiffAt.comp q H1
  refine ⟨H2,
      fun i j => (actualNormalExpMetricCoeff_contDiffAt x d n S g a q ha i j).differentiableAt (by simp),
      fun i j => (actualNormalExpMetricCoeff_contDiffAt x d n S g b (F q) hb i j).differentiableAt (by simp),
      (actualNormalExpMetricCoeff_posDef x d n S g a q ha).det_pos.ne',
      (actualNormalExpMetricCoeff_posDef x d n S g b (F q) hb).det_pos.ne',
      ?_,actualNormalExpMetricCongruence_eventually x d n S g a b q hq⟩
  apply Filter.Eventually.of_forall
  intro r
  ext i j
  exact ne01LiteralEncodedMetric_symm x d n S g b r (axisVector j) (axisVector i)

#print axioms actualNormalExpMetricCoeff_contDiffAt
#print axioms actualNormalExpMetricCoeff_posDef
#print axioms actualNormalExpMetricOverlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
