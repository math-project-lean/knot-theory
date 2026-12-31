import KnotHolonomy.ProofExecution20261113.TheFourActualTransformedJetRowsArePureAndDetermineTheTrueThreeCurvatureSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.TheTrueQuaternionGaugeJetEquationForcesCurvatureConjugacyAndRetainsTheUnitTangent
import KnotHolonomy.ProofExecution20261113.TheActualProductRuleForGaugeRowsCarriesCurvatureNormsAndTwoConsecutiveFrameChanges
import KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot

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
open KnotHolonomy.ProofExecution20261113.TheFourActualTransformedJetRowsArePureAndDetermineTheTrueThreeCurvatureSlots
open KnotHolonomy.ProofExecution20261113.TheTrueQuaternionGaugeJetEquationForcesCurvatureConjugacyAndRetainsTheUnitTangent
open KnotHolonomy.ProofExecution20261113.TheActualProductRuleForGaugeRowsCarriesCurvatureNormsAndTwoConsecutiveFrameChanges
open KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot

namespace KnotHolonomy.ProofExecution20261113.TheSameClosedGaugeJetEquationCarriesTheOriginalOrderedCommutatorAndEveryCurvatureNorm

universe u

theorem faithfulness_and_the_true_product_derivative_make_the_closed_ball_gauge_transform_pure_and_curvature_covariant :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (p : E) => if h : p ∈ K then u ⟨p,h⟩ else 0
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let d := fun (x : Fin 4 → Y₀) (k : Fin 4) => (x k).2
    let inj := fun (a : Fin 3 → H) =>
      Fin.cases (motive := fun _ : Fin 4 => H) 0 a
    let im := fun (z : Fin 4 → H) (i : Fin 3) => z i.succ
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    let curv := fun (a : Fin 3 → H) (p : E) (i j : Fin 3) =>
      A a p i.succ j - A a p j.succ i + (A a p 0 i * A a p 0 j - A a p 0 j * A a p 0 i)
    ∀ (x : Fin 4 → Y₀) (a : Fin 3 → H) (z : Fin 4 → H), z 0 ∈ closure Z →
      (∀ᵐ p ∂μ, Quaternion.normSq (val x p) = 1 ∧
        (∀ i, (dx x p i * star (val x p)).re = 0) ∧
        (∀ i j : Fin 3, slot (d x) p i.succ j = slot (d x) p j.succ i)) →
      (∀ᵐ p ∂μ, ∀ j : Fin 3,
        slot z p 0 j = (val x p * slot (inj a) p 0 j - dx x p j) * star (val x p) ∧
        ∀ i : Fin 3, slot z p i.succ j =
          (dx x p i * slot (inj a) p 0 j + val x p * slot (inj a) p i.succ j -
            slot (d x) p i.succ j) * star (val x p) +
          (val x p * slot (inj a) p 0 j - dx x p j) * star (dx x p i)) →
      z 0 = 0 ∧ z = inj (im z) ∧
      ∀ᵐ p ∂μ, ∀ j : Fin 3,
        A (im z) p 0 j = (val x p * A a p 0 j - dx x p j) * star (val x p) ∧
        dx x p j = val x p * A a p 0 j - A (im z) p 0 j * val x p ∧
        ∀ i : Fin 3, curv (im z) p i j = val x p * curv a p i j * star (val x p) ∧
          ‖curv (im z) p i j‖ = ‖curv a p i j‖ := by
  intro E e V jet B μ H K X ext Z Q₀ quat Y₀ val slot dx d inj im A curv
    x a z hz hunit hrows
  refine
    TheFourActualTransformedJetRowsArePureAndDetermineTheTrueThreeCurvatureSlots.the_actual_zeroth_row_vanishes_and_the_three_imaginary_jets_satisfy_the_ordered_curvature_equation
      ?_ ?_ x a z hz hunit hrows
  · have hz₀ : (0 : H) ∈ closure Z := by
      apply subset_closure
      refine ⟨fun _ : E => (0 : E), contDiff_const, ?_⟩
      filter_upwards [Lp.coeFn_zero V 2 μ] with p hp
      change (0 : H) p = jet (fun _ : E => (0 : E)) p
      rw [hp]
      apply PiLp.ext
      intro k
      refine Fin.cases
        (motive := fun k => (0 : V) k = jet (fun _ : E => (0 : E)) p k)
        rfl ?_ k
      intro i
      change 0 = fderiv ℝ (fun _ : E => (0 : E)) p (e i)
      simp
    intro w hw hvalue
    apply (the_true_compactly_supported_weak_derivative_recovers_every_free_first_jet_from_its_value
      w hw 0 hz₀).2.mpr
    filter_upwards [hvalue, Lp.coeFn_zero V 2 μ] with p hp hp₀
    exact hp.trans (congrArg (fun v : V => v 0) hp₀).symm
  · intro V₁ F act₀ u du a₀ ddu da₀ hu htangent hpure hsymmetry
    have h :=
      TheActualProductRuleForGaugeRowsCarriesCurvatureNormsAndTwoConsecutiveFrameChanges.the_explicit_inverse_product_derivative_realizes_the_same_equations_and_composes_two_gauge_frames
        u du a₀ ddu da₀ hu htangent hpure hsymmetry
    exact ⟨h.2.1, h.2.2.1⟩

end KnotHolonomy.ProofExecution20261113.TheSameClosedGaugeJetEquationCarriesTheOriginalOrderedCommutatorAndEveryCurvatureNorm

