import KnotHolonomy.ProofExecution20261113.TheTrueQuaternionGaugeJetEquationForcesCurvatureConjugacyAndRetainsTheUnitTangent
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
open KnotHolonomy.ProofExecution20261113.TheTrueQuaternionGaugeJetEquationForcesCurvatureConjugacyAndRetainsTheUnitTangent

namespace KnotHolonomy.ProofExecution20261113.TheActualProductRuleForGaugeRowsCarriesCurvatureNormsAndTwoConsecutiveFrameChanges

universe u

private theorem productDerivativeEquation (q x y A A' q'' : Quaternion ℝ)
    (hunit : star q * q = 1)
    (hstar : star x * q + star q * x = 0) :
    let a := (q * A - y) * star q
    let da := (x * A + q * A' - q'') * star q + (q * A - y) * star x
    q'' = x * A + q * A' - da * q - a * x := by
  let a := (q * A - y) * star q
  let da := (x * A + q * A' - q'') * star q + (q * A - y) * star x
  change q'' = x * A + q * A' - da * q - a * x
  have hstar' : star x * q = -(star q * x) := by
    calc
      star x * q = (star x * q + star q * x) - star q * x := by abel
      _ = -(star q * x) := by rw [hstar, zero_sub]
  have hderivative : da * q = x * A + q * A' - q'' - a * x := by
    calc
      da * q =
          (x * A + q * A' - q'') * (star q * q) +
            (q * A - y) * (star x * q) := by
              dsimp only [da]
              rw [add_mul, mul_assoc, mul_assoc]
      _ = x * A + q * A' - q'' - a * x := by
        simp only [hunit, mul_one, hstar', mul_neg, sub_eq_add_neg, a, mul_assoc]
  rw [hderivative]
  abel

private theorem composedUnitTangent (u v x y : Quaternion ℝ)
    (hu : u * star u = 1) (hv : star v * v = 1)
    (hx : (x * star u).re = 0) (hy : (y * star v).re = 0) :
    ((y * u + v * x) * star (v * u)).re = 0 := by
  have hfirst : (y * u) * (star u * star v) = y * star v := by
    calc
      (y * u) * (star u * star v) = (y * (u * star u)) * star v := by
        simp only [mul_assoc]
      _ = y * star v := by rw [hu, mul_one]
  have hsecond : ((v * x) * (star u * star v)).re = (x * star u).re := by
    calc
      ((v * x) * (star u * star v)).re = ((v * (x * star u)) * star v).re := by
        simp only [mul_assoc]
      _ = (star v * (v * (x * star u))).re := by
        simp only [Quaternion.re_mul]
        ring
      _ = (x * star u).re := by rw [← mul_assoc, hv, one_mul]
  rw [star_mul, add_mul, Quaternion.re_add, hfirst, hsecond, hy, hx, add_zero]

private theorem composedGaugeRow (u v x y A a : Quaternion ℝ)
    (hu : u * star u = 1) (hgauge : x = u * A - a * u) :
    (v * a - y) * star v = ((v * u) * A - (y * u + v * x)) * star (v * u) := by
  have hrow : (v * u) * A - (y * u + v * x) = (v * a - y) * u := by
    rw [hgauge]
    noncomm_ring
  calc
    (v * a - y) * star v = ((v * a - y) * (u * star u)) * star v := by
      rw [hu, mul_one]
    _ = ((v * a - y) * u) * (star u * star v) := by
      simp only [mul_assoc]
    _ = ((v * u) * A - (y * u + v * x)) * star (v * u) := by
      rw [hrow, star_mul]

theorem the_explicit_inverse_product_derivative_realizes_the_same_equations_and_composes_two_gauge_frames :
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
      let da := fun i j =>
        (du i * A j + u * dA i j - ddu i j) * star u + (u * A j - du j) * star (du i)
      (∀ i j, ddu i j = du i * A j + u * dA i j - da i j * u - a j * du i) ∧
      (∀ i, (a i).re = 0 ∧ du i = u * A i - a i * u) ∧
      (∀ i j, F a da i j * u = u * F A dA i j ∧
        F a da i j = u * F A dA i j * star u ∧
        Quaternion.normSq (F a da i j) = Quaternion.normSq (F A dA i j) ∧
        ‖F a da i j‖ = ‖F A dA i j‖) ∧
      ∀ (v : Quaternion ℝ) (dv : V), Quaternion.normSq v = 1 →
        (∀ i, (dv i * star v).re = 0) →
        let d := fun i => dv i * u + v * du i
        Quaternion.normSq (v * u) = 1 ∧ (∀ i, (d i * star (v * u)).re = 0) ∧
        act₀ v dv a = act₀ (v * u) d A := by
  dsimp only
  intro u du A ddu dA hu htangent hA hsymm
  let a := fun j : Fin 3 => (u * A j - du j) * star u
  let da := fun i j : Fin 3 =>
    (du i * A j + u * dA i j - ddu i j) * star u + (u * A j - du j) * star (du i)
  have hleft : star u * u = 1 := by
    rw [Quaternion.star_mul_self, hu, Quaternion.coe_one]
  have hright : u * star u = 1 := by
    rw [Quaternion.self_mul_star, hu, Quaternion.coe_one]
  have hjet :=
    the_unit_tangent_and_gauge_equations_cancel_the_entire_second_derivative_and_preserve_curvature
      u du A ddu dA hu htangent hA hsymm
  have hd (i j : Fin 3) :
      ddu i j = du i * A j + u * dA i j - da i j * u - a j * du i :=
    productDerivativeEquation u (du i) (du j) (A j) (dA i j) (ddu i j)
      hleft (hjet.1 i).2
  have htransport := hjet.2 da hd
  refine ⟨hd, htransport.1, htransport.2, ?_⟩
  intro v dv hv hvtangent
  have hvleft : star v * v = 1 := by
    rw [Quaternion.star_mul_self, hv, Quaternion.coe_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul, hv, hu, mul_one]
  · intro i
    exact composedUnitTangent u v (du i) (dv i) hright hvleft (htangent i) (hvtangent i)
  · funext i
    exact composedGaugeRow u v (du i) (dv i) (A i) (a i) hright (htransport.1 i).2

end KnotHolonomy.ProofExecution20261113.TheActualProductRuleForGaugeRowsCarriesCurvatureNormsAndTwoConsecutiveFrameChanges

