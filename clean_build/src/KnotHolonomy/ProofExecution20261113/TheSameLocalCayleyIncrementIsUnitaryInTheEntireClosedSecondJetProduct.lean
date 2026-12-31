import KnotHolonomy.ProofExecution20261113.TheLocalCayleyGaugeHasAnActualInverseInTheClosedScalarGraphAndIdentityLinearPart
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.ProofExecution20261113.TheLocalCayleyGaugeHasAnActualInverseInTheClosedScalarGraphAndIdentityLinearPart

namespace KnotHolonomy.ProofExecution20261113.TheSameLocalCayleyIncrementIsUnitaryInTheEntireClosedSecondJetProduct

universe u

section

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Associativity moves the two copies of d past one coordinate. Every
commutation and reassociation uses elements of the closed scalar submodule. -/
private theorem square_sum_in_submodule
    (S : Submodule ℝ Y) (P : Y →L[ℝ] Y →L[ℝ] Y)
    (hprod : ∀ x ∈ S, ∀ y ∈ S, P x y ∈ S)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, P x y = P y x)
    (hassoc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, P (P x y) z = P x (P y z))
    (d : Y) (hd : d ∈ S) (x : Fin 3 → Y) (hx : ∀ i, x i ∈ S) :
    (∑ i, P (P d (x i)) (P d (x i))) = P d (P d (∑ i, P (x i) (x i))) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    P (P d (x i)) (P d (x i)) = P d (P (x i) (P d (x i))) :=
      hassoc d hd (x i) (hx i) (P d (x i)) (hprod d hd (x i) (hx i))
    _ = P d (P (P (x i) d) (x i)) :=
      congrArg (P d) (hassoc (x i) (hx i) d hd (x i) (hx i)).symm
    _ = P d (P (P d (x i)) (x i)) := by rw [hcomm (x i) (hx i) d hd]
    _ = P d (P d (P (x i) (x i))) :=
      congrArg (P d) (hassoc d hd (x i) (hx i) (x i) (hx i))

/-- The denominator equation expresses the vector-slot square sum in terms of
the two scalar values d and d squared. -/
private theorem vector_square_sum
    (S : Submodule ℝ Y) (e : Y) (P : Y →L[ℝ] Y →L[ℝ] Y)
    (he : e ∈ S) (hleft : ∀ y, P e y = y)
    (hprod : ∀ x ∈ S, ∀ y ∈ S, P x y ∈ S)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, P x y = P y x)
    (hassoc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, P (P x y) z = P x (P y z))
    (d : Y) (hd : d ∈ S) (x : Fin 3 → Y) (hx : ∀ i, x i ∈ S)
    (hden : d + P ((1 / 4 : ℝ) • ∑ i, P (x i) (x i)) d = e) :
    (∑ i, P (P d (x i)) (P d (x i))) = (4 : ℝ) • (d - P d d) := by
  let t := (1 / 4 : ℝ) • ∑ i, P (x i) (x i)
  change d + P t d = e at hden
  have ht : t ∈ S :=
    S.smul_mem _ (Submodule.sum_mem S fun i _ => hprod (x i) (hx i) (x i) (hx i))
  have hright : P d e = d := (hcomm d hd e he).trans (hleft d)
  have hdt : P d t = e - d := by
    rw [hcomm d hd t ht]
    exact eq_sub_of_add_eq (by simpa only [add_comm] using hden)
  have hscale : (4 : ℝ) • t = ∑ i, P (x i) (x i) := by
    dsimp only [t]
    rw [smul_smul]
    norm_num
  rw [square_sum_in_submodule S P hprod hcomm hassoc d hd x hx, ← hscale]
  simp only [map_smul, hdt, map_sub, hright]

/-- Expand the scalar slot and cancel the vector-slot square sum. -/
private theorem four_slot_square_sum
    (e d : Y) (P : Y →L[ℝ] Y →L[ℝ] Y)
    (hleft : ∀ y, P e y = y) (hright : P d e = d)
    (x : Fin 3 → Y)
    (hvector : (∑ i, P (P d (x i)) (P d (x i))) = (4 : ℝ) • (d - P d d)) :
    let g := Fin.cases (motive := fun _ : Fin 4 => Y) ((2 : ℝ) • d - e)
      (fun i => P d (x i))
    (∑ j, P (g j) (g j)) = e := by
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [hvector]
  simp only [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply,
    hleft, hright]
  have hfour : (2 : ℝ) • ((2 : ℝ) • P d d) = (4 : ℝ) • P d d := by
    rw [smul_smul]
    norm_num
  have hdouble : (4 : ℝ) • d = (2 : ℝ) • d + (2 : ℝ) • d := by
    rw [← add_smul]
    norm_num
  simp only [smul_sub, hfour, hdouble]
  abel

end

theorem the_cayley_correction_is_unitary_in_the_full_scalar_graph_with_its_true_three_slot_differential :
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    ∀ (S : Submodule ℝ Y) (e : Y) (P : Y →L[ℝ] Y →L[ℝ] Y),
      IsClosed (S : Set Y) → e ∈ S → (∀ y, P e y = y) →
      (∀ x ∈ S, ∀ y ∈ S, P x y ∈ S) →
      (∀ x ∈ S, ∀ y ∈ S, P x y = P y x) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, P (P x y) z = P x (P y z)) →
      let t := fun (x : Fin 3 → Y) => (1 / 4 : ℝ) • ∑ i, P (x i) (x i)
      let D := fun (x : Fin 3 → Y) =>
        ((ContinuousLinearMap.id ℝ Y) + P (t x)).inverse e
      let g := fun (x : Fin 3 → Y) =>
        Fin.cases (motive := fun _ : Fin 4 => Y) ((2 : ℝ) • D x - e)
          (fun i => P (D x) (x i))
      D 0 = e ∧ ContDiffAt ℝ 1 D 0 ∧ fderiv ℝ D 0 = 0 ∧
      g 0 = Fin.cases (motive := fun _ : Fin 4 => Y) e (fun _ => 0) ∧
      ContDiffAt ℝ 1 g 0 ∧
      (∀ x, fderiv ℝ g 0 x = Fin.cases (motive := fun _ : Fin 4 => Y) 0 x) ∧
      ∀ᶠ x in 𝓝 (0 : Fin 3 → Y),
        ((ContinuousLinearMap.id ℝ Y) + P (t x)).IsInvertible ∧
        D x + P (t x) (D x) = e ∧
        ((∀ i, x i ∈ S) → D x ∈ S ∧ (∀ j, g x j ∈ S) ∧ (∑ j, P (g x j) (g x j)) = e) := by
  intro Y _ _ _ S e P hS he hleft hprod hcomm hassoc
  dsimp only
  let t := fun (x : Fin 3 → Y) => (1 / 4 : ℝ) • ∑ i, P (x i) (x i)
  let D := fun (x : Fin 3 → Y) => (ContinuousLinearMap.id ℝ Y + P (t x)).inverse e
  obtain ⟨hD0, hD, hD', hg0, hg, hg', hnear⟩ :=
    KnotHolonomy.ProofExecution20261113.TheLocalCayleyGaugeHasAnActualInverseInTheClosedScalarGraphAndIdentityLinearPart.the_local_cayley_denominator_lies_in_the_closed_product_and_gives_the_exact_increment_differential
      Y S e P hS he hleft hprod
  refine ⟨hD0, hD, hD', hg0, hg, hg', ?_⟩
  filter_upwards [hnear] with x hx
  obtain ⟨hinv, hden, hmem⟩ := hx
  refine ⟨hinv, hden, ?_⟩
  intro hxs
  obtain ⟨hDs, hgs⟩ := hmem hxs
  refine ⟨hDs, hgs, ?_⟩
  exact four_slot_square_sum e (D x) P hleft ((hcomm _ hDs e he).trans (hleft _)) x
    (vector_square_sum S e P he hleft hprod hcomm hassoc (D x) hDs x hxs hden)


end KnotHolonomy.ProofExecution20261113.TheSameLocalCayleyIncrementIsUnitaryInTheEntireClosedSecondJetProduct
