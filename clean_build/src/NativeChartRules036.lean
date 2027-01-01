import LocalPair
import ReadOperator
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

variable {M : Type*} [TopologicalSpace M] {A : NativeAtlasData M}
  (g : NativeMetricData A) (i : A.Chart)

theorem frame_oriented (z : A.Model) (hz : z ∈ A.domain i) :
    let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    0 < (b.toMatrix (fun k =>
      unitFrameField (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i) b k z)).det := by
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  have hj : (fun k => unitFrameField (A.domain i) (g.tensor i) (g.symmetric i)
      (g.positive i) b k z) = ⇑(actualTangentBasis g i z) := by
    funext k
    exact (coframeField_inverse_basis (A.domain i) (g.tensor i) (g.symmetric i)
      (g.positive i) b z hz k).symm
  dsimp only
  rw [hj]
  exact actualTangentFrameCLE_det_pos g i z hz

variable [T2Space M] {V : A.Chart → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (D : LocalConnectionCoefficients A V) (H : NativeHodgeTwoData A V)
local notation "O" => NativeOrdered A.dimension 1 (V i)

theorem read_zero_product (S : A.Model → Fibre →L[ℝ] O)
    (hS : ContDiffOn ℝ ∞ S (A.domain i)) (z : A.Model) (hz : z ∈ A.domain i)
    (ξ : A.Model →L[ℝ] ℝ) (v : Fibre) :
    orderedCovariantTensor D i (fun y => S y (ξ (y - z) • v)) z =
      firstProduct ξ (S z v) := by
  let χ (y : A.Model) := ξ (y - z)
  have hχ : HasFDerivAt χ ξ z := by
    have h : HasFDerivAt (fun y : A.Model => ξ y - ξ z) ξ z := ξ.hasFDerivAt.sub_const (ξ z)
    simpa only [χ, map_sub] using h
  have hs : DifferentiableAt ℝ (fun y => S y v) z :=
    ((hS.clm_apply contDiffOn_const).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt
      (by simp)
  have h := covariant_product D i hχ.differentiableAt hs
  have hzero : χ z = 0 := by simp [χ]
  rw [hzero,zero_smul,zero_add,hχ.fderiv] at h
  simp only [map_smul]
  exact h

theorem trace_first (z : A.Model) (hz : z ∈ A.domain i) (e : Fin A.dimension → A.Model)
    (he : ∀ j k, g.tensor i z (e j) (e k) = if j = k then 1 else 0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ξ : A.Model →L[ℝ] ℝ) (a : NativeOrdered A.dimension 1 W) :
    metricTrace g i z (firstProduct ξ a) = ∑ j, ξ (e j) • a ![e j] := by
  refine (frameTrace_eq_metricTrace g i z hz e he (firstProduct ξ a)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [firstProduct_apply]
  exact congrArg (fun p => ξ (e j) • a p) (show (fun _ : Fin 1 => e j) = ![e j] by
    funext k; fin_cases k; rfl)

theorem native_chart_rules
    (S : A.Model → Fibre →L[ℝ] O)
    (T : A.Model → (V i × NativeAlternating A.dimension 2 (V i)) →L[ℝ] Fibre)
    (hS : ContDiffOn ℝ ∞ S (A.domain i)) (hT : ContDiffOn ℝ ∞ T (A.domain i))
    (hC : ContDiffOn ℝ ∞ (D.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (D.christoffel i) (A.domain i)) :
    let L := readOperator A V g D H i S T
    let U := A.domain i
    (∀ f, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (L f) U) ∧
    (∀ f k, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ k U →
      ∀ (c : ℝ) z, z ∈ U → L (fun y => f y + c • k y) z = L f z + c • L k z) ∧
    (∀ f k, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ k U →
      ∀ z, z ∈ U → f z = k z → fderiv ℝ f z = fderiv ℝ k z → L f z = L k z) ∧
    ∀ z ∈ U, ∀ (ξ : A.Model →L[ℝ] ℝ) (v : Fibre),
      L (fun y => ξ (y-z) • v) z = T z (sym g H i z ξ (S z v)) := by
  refine ⟨readOperator_smooth A V g D H i S T hS hT hC hΓ,
    readOperator_linear A V g D H i S T hS, readOperator_local A V g D H i S T hS, ?_⟩
  intro z hz ξ v
  unfold readOperator sym
  rw [read_zero_product i D S hS z hz ξ v]

#print axioms frame_oriented
#print axioms read_zero_product
#print axioms trace_first
#print axioms native_chart_rules
end Knot036.Tail
end
