import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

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

namespace KnotHolonomy.ProofExecution20261113.TheTrueQuaternionGaugeJetEquationForcesCurvatureConjugacyAndRetainsTheUnitTangent

universe u

private theorem realPartMulComm (p q : Quaternion ℝ) :
    (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem unitTangentEquations (q x : Quaternion ℝ)
    (hunit : star q * q = 1) (htangent : (x * star q).re = 0) :
    x * star q + q * star x = 0 ∧
      star x * q + star q * x = 0 := by
  have hright : x * star q + q * star x = 0 := by
    calc
      x * star q + q * star x =
          x * star q + star (x * star q) := by
            rw [star_mul, star_star]
      _ = 0 := by
        rw [Quaternion.self_add_star', htangent, mul_zero, Quaternion.coe_zero]
  have hfirst : (star q * (x * star q)) * q = star q * x := by
    calc
      (star q * (x * star q)) * q = star q * (x * (star q * q)) := by
        simp only [mul_assoc]
      _ = star q * x := by rw [hunit, mul_one]
  have hsecond : (star q * (q * star x)) * q = star x * q := by
    calc
      (star q * (q * star x)) * q = (star q * q) * (star x * q) := by
        simp only [mul_assoc]
      _ = star x * q := by rw [hunit, one_mul]
  refine ⟨hright, ?_⟩
  calc
    star x * q + star q * x = star q * x + star x * q :=
      add_comm _ _
    _ = star q * (x * star q + q * star x) * q := by
      rw [mul_add, add_mul, hfirst, hsecond]
    _ = 0 := by rw [hright, mul_zero, zero_mul]

private theorem gaugeRowEquations (q x A : Quaternion ℝ)
    (hunit : star q * q = 1) (htangent : (x * star q).re = 0)
    (hA : A.re = 0) :
    let a := (q * A - x) * star q
    a.re = 0 ∧ x = q * A - a * q := by
  let a := (q * A - x) * star q
  change a.re = 0 ∧ x = q * A - a * q
  have hre : ((q * A) * star q).re = A.re := by
    calc
      ((q * A) * star q).re = (star q * (q * A)).re :=
        realPartMulComm _ _
      _ = A.re := by rw [← mul_assoc, hunit, one_mul]
  have hrow : a * q = q * A - x := by
    calc
      a * q = (q * A - x) * (star q * q) :=
        mul_assoc _ _ _
      _ = q * A - x := by rw [hunit, mul_one]
  constructor
  · change ((q * A - x) * star q).re = 0
    rw [sub_mul, Quaternion.re_sub, hre, hA, htangent, sub_zero]
  · calc
      x = q * A - (q * A - x) := by abel
      _ = q * A - a * q := by rw [hrow]

private theorem curvatureIntertwines
    (q : Quaternion ℝ) (du A a : Fin 3 → Quaternion ℝ)
    (ddu dA da : Fin 3 → Fin 3 → Quaternion ℝ)
    (hsymm : ∀ i j, ddu i j = ddu j i)
    (hgauge : ∀ i, du i = q * A i - a i * q)
    (hjet : ∀ i j,
      ddu i j = du i * A j + q * dA i j - da i j * q - a j * du i)
    (i j : Fin 3) :
    (da i j - da j i + (a i * a j - a j * a i)) * q =
      q * (dA i j - dA j i + (A i * A j - A j * A i)) := by
  have hrow (k l : Fin 3) :
      da k l * q = du k * A l + q * dA k l - a l * du k - ddu k l := by
    rw [hjet k l]
    abel

  -- The symmetric second derivative cancels in the alternating derivative.
  have halternating :
      (da i j - da j i) * q =
        q * (dA i j - dA j i) +
          (du i * A j - du j * A i - (a j * du i - a i * du j)) := by
    rw [sub_mul, hrow i j, hrow j i, hsymm i j, mul_sub]
    abel

  -- The two first-order gauge equations turn the remaining terms into brackets.
  have hbracket :
      du i * A j - du j * A i - (a j * du i - a i * du j) +
          (a i * a j - a j * a i) * q =
        q * (A i * A j - A j * A i) := by
    rw [hgauge i, hgauge j]
    noncomm_ring

  calc
    (da i j - da j i + (a i * a j - a j * a i)) * q =
        (da i j - da j i) * q + (a i * a j - a j * a i) * q :=
          add_mul _ _ _
    _ = q * (dA i j - dA j i) +
        (du i * A j - du j * A i - (a j * du i - a i * du j) +
          (a i * a j - a j * a i) * q) := by
            rw [halternating, add_assoc]
    _ = q * (dA i j - dA j i) + q * (A i * A j - A j * A i) := by
      rw [hbracket]
    _ = q * (dA i j - dA j i + (A i * A j - A j * A i)) :=
      (mul_add _ _ _).symm

private theorem unitConjugationPreservesNorms (q b c : Quaternion ℝ)
    (hunit : Quaternion.normSq q = 1) (hright : q * star q = 1)
    (hintertwines : b * q = q * c) :
    b = q * c * star q ∧
      Quaternion.normSq b = Quaternion.normSq c ∧ ‖b‖ = ‖c‖ := by
  have hconjugate : b = q * c * star q := by
    calc
      b = b * (q * star q) := by rw [hright, mul_one]
      _ = (b * q) * star q := (mul_assoc _ _ _).symm
      _ = q * c * star q := by rw [hintertwines]
  have hnormSq : Quaternion.normSq b = Quaternion.normSq c := by
    calc
      Quaternion.normSq b = Quaternion.normSq ((q * c) * star q) :=
        congrArg Quaternion.normSq hconjugate
      _ = (Quaternion.normSq q * Quaternion.normSq c) *
          Quaternion.normSq (star q) := by
            rw [map_mul, map_mul]
      _ = Quaternion.normSq c := by
        rw [Quaternion.normSq_star, hunit, one_mul, mul_one]
  have hnorm : ‖b‖ = ‖c‖ := by
    simpa only [norm_eq_sqrt_real_inner, Quaternion.inner_self] using
      congrArg Real.sqrt hnormSq
  exact ⟨hconjugate, hnormSq, hnorm⟩

theorem the_unit_tangent_and_gauge_equations_cancel_the_entire_second_derivative_and_preserve_curvature :
  let V := Fin 3 → Quaternion ℝ
    let F := fun (A : V) (dA : Fin 3 → V) (i j : Fin 3) =>
      dA i j - dA j i + (A i * A j - A j * A i)
    let act₀ := fun (u : Quaternion ℝ) (du A : V) (i : Fin 3) =>
      (u * A i - du i) * star u
    ∀ (u : Quaternion ℝ) (du A : V) (ddu dA : Fin 3 → V),
      Quaternion.normSq u = 1 →
      (∀ i, (du i * star u).re = 0) →
      (∀ i, (A i).re = 0) →
      (∀ i j, ddu i j = ddu j i) →
      let a := act₀ u du A
      (∀ i, du i * star u + u * star (du i) = 0 ∧
        star (du i) * u + star u * du i = 0) ∧
      ∀ da : Fin 3 → V,
      (∀ i j, ddu i j = du i * A j + u * dA i j - da i j * u - a j * du i) →
      (∀ i, (a i).re = 0 ∧ du i = u * A i - a i * u) ∧
      (∀ i j, F a da i j * u = u * F A dA i j ∧
        F a da i j = u * F A dA i j * star u ∧
        Quaternion.normSq (F a da i j) = Quaternion.normSq (F A dA i j) ∧
        ‖F a da i j‖ = ‖F A dA i j‖) := by
  dsimp only
  intro q du A ddu dA hunit htangent hA hsymm
  let a := fun i : Fin 3 => (q * A i - du i) * star q
  have hleft : star q * q = 1 := by
    rw [Quaternion.star_mul_self, hunit, Quaternion.coe_one]
  have hright : q * star q = 1 := by
    rw [Quaternion.self_mul_star, hunit, Quaternion.coe_one]

  constructor
  · intro i
    exact unitTangentEquations q (du i) hleft (htangent i)
  · intro da hjet
    have hgauge (i : Fin 3) : (a i).re = 0 ∧ du i = q * A i - a i * q :=
      gaugeRowEquations q (du i) (A i) hleft (htangent i) (hA i)
    refine ⟨hgauge, ?_⟩
    intro i j
    let before := dA i j - dA j i + (A i * A j - A j * A i)
    let after := da i j - da j i + (a i * a j - a j * a i)
    have hcurvature : after * q = q * before :=
      curvatureIntertwines q du A a ddu dA da hsymm
        (fun k => (hgauge k).2) hjet i j
    exact ⟨hcurvature, unitConjugationPreservesNorms q after before hunit hright hcurvature⟩

end KnotHolonomy.ProofExecution20261113.TheTrueQuaternionGaugeJetEquationForcesCurvatureConjugacyAndRetainsTheUnitTangent

