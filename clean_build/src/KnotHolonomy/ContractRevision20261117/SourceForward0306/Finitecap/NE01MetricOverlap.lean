import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01OverlapInitialPhase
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

/-- Source of the encoded transition, keeping both actual chart tests. -/
def actualNormalExpMetricOverlapDomain (a b : X) : Set (Coord 4) :=
  {q | actualNormalExpChartEncoding q ∈ (extChartAt (M := X) I4 a).target ∧
    (extChartAt (M := X) I4 a).symm (actualNormalExpChartEncoding q) ∈
      (extChartAt (M := X) I4 b).source}

theorem actualNormalExpMetricOverlapDomain_open (a b : X) :
    IsOpen (actualNormalExpMetricOverlapDomain x d n S a b) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  let e := actualNormalExpChartEncoding
  let A := extChartAt (M := X) I4 a
  let B := extChartAt (M := X) I4 b
  have h : e q ∈ A.target ∧ A.symm (e q) ∈ B.source := hq
  have hA : ∀ᶠ r : Coord 4 in 𝓝 q, e r ∈ A.target :=
    e.continuous.continuousAt.eventually (extChartAt_target_mem_nhds' h.1)
  have hca : ContinuousAt (fun r : Coord 4 => A.symm (e r)) q :=
    (continuousAt_extChartAt_symm'' h.1).comp e.continuous.continuousAt
  have hB0 : B.source ∈ 𝓝 (A.symm (e q)) :=
    (isOpen_extChartAt_source (I := I4) b).mem_nhds h.2
  have hB : ∀ᶠ r : Coord 4 in 𝓝 q, A.symm (e r) ∈ B.source :=
    hca.eventually hB0
  exact hA.and hB

theorem actualNormalExpMetricOverlapChange_inverse (a b : X) (q : Coord 4)
    (hq : q ∈ actualNormalExpMetricOverlapDomain x d n S a b) :
    let F := actualNormalExpOverlapChange x d n S a b
    F q ∈ actualNormalExpMetricOverlapDomain x d n S b a ∧
      actualNormalExpOverlapChange x d n S b a (F q) = q := by
  let e := actualNormalExpChartEncoding
  let A := extChartAt (M := X) I4 a
  let B := extChartAt (M := X) I4 b
  let F := actualNormalExpOverlapChange x d n S a b
  let z := A.symm (e q)
  have h : e q ∈ A.target ∧ z ∈ B.source := hq
  have hA : z ∈ A.source := A.map_target h.1
  have hF : e (F q) = B z := e.apply_symm_apply _
  have hB : B.symm (e (F q)) = z := hF ▸ (B.left_inv h.2)
  constructor
  · change e (F q) ∈ B.target ∧ B.symm (e (F q)) ∈ A.source
    exact ⟨hF.symm ▸ B.map_source h.2, hB.symm ▸ hA⟩
  · change e.symm (A (B.symm (e (F q)))) = q
    rw [hB]
    exact (congrArg e.symm (A.right_inv h.1)).trans (e.symm_apply_apply q)

private theorem ne01_actualBilinearExpand
    (T : Coord 4 →L[ℝ] Coord 4 →L[ℝ] ℝ) (u v : Coord 4) :
    T u v = ∑ i : Fin 4, ∑ j : Fin 4,
      u i * T (axisVector i) (axisVector j) * v j := by
  conv_lhs => rw [← axis_decomp u, ← axis_decomp v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Pointwise congruence of the original coefficient matrices, on the real
ordinary overlap of the same auxiliary metric on X. -/
theorem actualNormalExpMetricCongruence (a b : X) (q : Coord 4)
    (hq : q ∈ actualNormalExpMetricOverlapDomain x d n S a b) :
    let F := actualNormalExpOverlapChange x d n S a b
    let J := jac F q
    actualNormalExpMetricCoeff x d n S g a q =
      J.transpose * actualNormalExpMetricCoeff x d n S g b (F q) * J := by
  let e := actualNormalExpChartEncoding
  let A := extChartAt (M := X) I4 a
  let B := extChartAt (M := X) I4 b
  let F := actualNormalExpOverlapChange x d n S a b
  let z := A.symm (e q)
  let J := jac F q
  let H := (actualAuxiliaryMetric x d n S g).metric
  let ta := trivializationAt V4 (TangentSpace I4) a
  let tb := trivializationAt V4 (TangentSpace I4) b
  have h : e q ∈ A.target ∧ z ∈ B.source := hq
  have haz : z ∈ A.source := A.map_target h.1
  have hA : A z = e q := A.right_inv h.1
  have hF : e (F q) = B z := e.apply_symm_apply _
  have hB : B.symm (e (F q)) = z := by rw [hF]; exact B.left_inv h.2
  have h0 : z ∈ (extChartAt (M := X) I4 z).source := mem_extChartAt_source z
  have ha' : z ∈ (chartAt V4 a).source := by simpa only [A,extChartAt_source] using haz
  have hb' : z ∈ (chartAt V4 b).source := by simpa only [B,extChartAt_source] using h.2
  have ha0 : z ∈ ta.baseSet := by
    simpa only [ta,TangentBundle.trivializationAt_baseSet] using ha'
  have hb0 : z ∈ tb.baseSet := by
    simpa only [tb,TangentBundle.trivializationAt_baseSet] using hb'
  have hra : ta.continuousLinearMapAt ℝ z = tangentCoordChange I4 z a z :=
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I4) ha'
  have hrb : tb.continuousLinearMapAt ℝ z = tangentCoordChange I4 z b z :=
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I4) hb'
  have hp : e.symm (A z) = q := (congrArg e.symm hA).trans (e.symm_apply_apply q)
  have hDf0 := (actualNormalExpOverlapChange_hasFDerivAt x d n S a b z haz h.2).fderiv
  have hDf : fderiv ℝ F q = e.symm.toContinuousLinearMap.comp
      ((tangentCoordChange I4 a b z).comp e.toContinuousLinearMap) := by
    change fderiv ℝ F (e.symm (A z)) = _ at hDf0
    rw [hp] at hDf0
    exact hDf0
  have lift_eq (u : Coord 4) :
      tb.symmL ℝ z (e (fderiv ℝ F q u)) = ta.symmL ℝ z (e u) := by
    have Einj : Function.Injective (tb.continuousLinearMapAt ℝ z) :=
      (show Function.LeftInverse (tb.symmL ℝ z) (tb.continuousLinearMapAt ℝ z) from
        fun w => tb.symmL_continuousLinearMapAt hb0 w).injective
    apply Einj
    rw [tb.continuousLinearMapAt_symmL hb0]
    have hleft : ta.continuousLinearMapAt ℝ z (ta.symmL ℝ z (e u)) = e u :=
      ta.continuousLinearMapAt_symmL ha0 (e u)
    have ht := tangentCoordChange_comp (I := I4) (w := z) (x := a) (y := b)
      (z := z) (v := ta.symmL ℝ z (e u)) ⟨⟨h0,haz⟩,h.2⟩
    rw [← hra, ← hrb] at ht
    rw [hDf]
    change e (e.symm (tangentCoordChange I4 a b z (e u))) =
      tb.continuousLinearMapAt ℝ z (ta.symmL ℝ z (e u))
    rw [e.apply_symm_apply]
    exact (congrArg (fun w : V4 => tangentCoordChange I4 a b z w) hleft.symm).trans ht
  let L := e.toContinuousLinearMap
  let Tb := GC02.chartTensorRepr I4 H b z
  let T : Coord 4 →L[ℝ] Coord 4 →L[ℝ] ℝ := (L.precomp ℝ).comp (Tb.comp L)
  change actualNormalExpMetricCoeff x d n S g a q =
    J.transpose * actualNormalExpMetricCoeff x d n S g b (F q) * J
  ext i j
  let u := fderiv ℝ F q (axisVector i)
  let v := fderiv ℝ F q (axisVector j)
  have hfirst : actualNormalExpMetricCoeff x d n S g a q i j = T u v := by
    change H z (ta.symmL ℝ z (e (axisVector i))) (ta.symmL ℝ z (e (axisVector j))) =
      H z (tb.symmL ℝ z (e u)) (tb.symmL ℝ z (e v))
    rw [lift_eq (axisVector i),lift_eq (axisVector j)]
  have hentry (k l : Fin 4) :
      T (axisVector k) (axisVector l) = actualNormalExpMetricCoeff x d n S g b (F q) k l := by
    change
      (GC02.chartTensorRepr I4 H b z) (e (axisVector k)) (e (axisVector l)) =
      (GC02.chartTensorRepr I4 H b (B.symm (e (F q)))) (e (axisVector k)) (e (axisVector l))
    rw [hB]
  calc
    actualNormalExpMetricCoeff x d n S g a q i j = T u v := hfirst
    _ = ∑ k : Fin 4, ∑ l : Fin 4, J k i *
        (actualNormalExpMetricCoeff x d n S g b (F q) k l) * J l j := by
          rw [ne01_actualBilinearExpand]
          simp only [hentry]
          rfl
    _ = (J.transpose * actualNormalExpMetricCoeff x d n S g b (F q) * J) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          exact Finset.sum_comm

/-- The literal nearby pullback field required by GC04.MetricOverlapAt. -/
theorem actualNormalExpMetricCongruence_eventually (a b : X) (q : Coord 4)
    (hq : q ∈ actualNormalExpMetricOverlapDomain x d n S a b) :
    let F := actualNormalExpOverlapChange x d n S a b
    actualNormalExpMetricCoeff x d n S g a =ᶠ[𝓝 q] fun r =>
      (jac F r).transpose * actualNormalExpMetricCoeff x d n S g b (F r) * jac F r := by
  intro F
  have near := (actualNormalExpMetricOverlapDomain_open x d n S a b).mem_nhds hq
  filter_upwards [near] with r hr
  exact actualNormalExpMetricCongruence x d n S g a b r hr

#print axioms actualNormalExpMetricOverlapDomain_open
#print axioms actualNormalExpMetricOverlapChange_inverse
#print axioms actualNormalExpMetricCongruence
#print axioms actualNormalExpMetricCongruence_eventually
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
