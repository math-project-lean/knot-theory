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

namespace KnotHolonomy.ProofExecution20261113.TheAlternatingNineSlotsAndHamiltonCommutatorDefineTheTrueContinuousThreeComponentCurvature

universe u

private def cyclicLeft : Fin 3 → Fin 3 := ![1, 2, 0]

private def cyclicRight : Fin 3 → Fin 3 := ![2, 0, 1]

section Operator

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Evaluating each argument costs at most its norm in the product estimate. -/
private theorem bilinearNorm
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : H →L[ℝ] U →L[ℝ] V) (x : H) (y : U) :
    ‖D x y‖ ≤ ‖D‖ * ‖x‖ * ‖y‖ := by
  calc
    ‖D x y‖ ≤ ‖D x‖ * ‖y‖ := (D x).le_opNorm y
    _ ≤ ‖D‖ * ‖x‖ * ‖y‖ :=
      mul_le_mul_of_nonneg_right (D.le_opNorm x) (norm_nonneg y)

/-- The finite product carries the sup norm, so the bound is uniform over the three slots. -/
private theorem cyclicOperator (D : H →L[ℝ] H →L[ℝ] Y) :
    ∃ Q : (Fin 3 → H) →L[ℝ] (Fin 3 → H) →L[ℝ] (Fin 3 → Y),
      (∀ a b k, Q a b k = (2 : ℝ) • D (a (cyclicLeft k)) (b (cyclicRight k))) ∧
      ‖Q‖ ≤ 2 * ‖D‖ := by
  let q : (Fin 3 → H) → (Fin 3 → H) → (Fin 3 → Y) :=
    fun a b k => (2 : ℝ) • D (a (cyclicLeft k)) (b (cyclicRight k))
  let qLinear : (Fin 3 → H) →ₗ[ℝ] (Fin 3 → H) →ₗ[ℝ] (Fin 3 → Y) :=
    LinearMap.mk₂ ℝ q
      (fun a a' b => by
        funext k
        simp only [q, Pi.add_apply, map_add, add_apply, smul_add])
      (fun r a b => by
        funext k
        simp only [q, Pi.smul_apply, map_smul, smul_apply, smul_comm (2 : ℝ) r])
      (fun a b b' => by
        funext k
        simp only [q, Pi.add_apply, map_add, smul_add])
      (fun r a b => by
        funext k
        simp only [q, Pi.smul_apply, map_smul, smul_comm (2 : ℝ) r])
  have hbound (a b : Fin 3 → H) : ‖qLinear a b‖ ≤ (2 * ‖D‖) * ‖a‖ * ‖b‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro k
    change ‖(2 : ℝ) • D (a (cyclicLeft k)) (b (cyclicRight k))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (‖D‖ * ‖a (cyclicLeft k)‖ * ‖b (cyclicRight k)‖) :=
        mul_le_mul_of_nonneg_left (bilinearNorm D _ _) (by norm_num)
      _ ≤ 2 * (‖D‖ * ‖a‖ * ‖b‖) := by
        gcongr
        · exact norm_le_pi_norm a _
        · exact norm_le_pi_norm b _
      _ = (2 * ‖D‖) * ‖a‖ * ‖b‖ := by ring
  exact ⟨qLinear.mkContinuous₂ _ hbound, fun _ _ _ => rfl,
    LinearMap.mkContinuous₂_norm_le _ (by positivity) hbound⟩

/-- Vary the two inputs of the diagonal expression separately. -/
private theorem diagonalCurvature
    (C : H →L[ℝ] Y)
    (Q : (Fin 3 → H) →L[ℝ] (Fin 3 → H) →L[ℝ] (Fin 3 → Y)) :
    let F := fun (x : Fin 3 → H) k => C (x k) + Q x x k
    Continuous F ∧
      ∀ a b, ‖F a - F b‖ ≤ (‖C‖ + ‖Q‖ * (‖a‖ + ‖b‖)) * ‖a - b‖ := by
  let L : (Fin 3 → H) →L[ℝ] (Fin 3 → Y) :=
    ContinuousLinearMap.pi fun k => C.comp (ContinuousLinearMap.proj k)
  have hL (x : Fin 3 → H) : ‖L x‖ ≤ ‖C‖ * ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro k
    change ‖C (x k)‖ ≤ ‖C‖ * ‖x‖
    exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x k) (norm_nonneg C))
  change Continuous (fun x => L x + Q x x) ∧
    ∀ a b, ‖(L a + Q a a) - (L b + Q b b)‖ ≤ _
  refine ⟨L.continuous.add (Q.continuous₂.comp (continuous_id.prodMk continuous_id)), ?_⟩
  intro a b
  have hsplit :
      (L a + Q a a) - (L b + Q b b) =
        L (a - b) + (Q (a - b) a + Q b (a - b)) := by
    rw [L.map_sub, Q.map_sub, sub_apply, (Q b).map_sub]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖L (a - b)‖ + ‖Q (a - b) a + Q b (a - b)‖ := norm_add_le _ _
    _ ≤ ‖L (a - b)‖ + (‖Q (a - b) a‖ + ‖Q b (a - b)‖) :=
      add_le_add_right (norm_add_le _ _) _
    _ ≤ ‖C‖ * ‖a - b‖ + (‖Q‖ * ‖a - b‖ * ‖a‖ + ‖Q‖ * ‖b‖ * ‖a - b‖) :=
      add_le_add (hL _) (add_le_add (bilinearNorm Q _ _) (bilinearNorm Q _ _))
    _ = (‖C‖ + ‖Q‖ * (‖a‖ + ‖b‖)) * ‖a - b‖ := by ring

end Operator

/-- Pure imaginary quaternion commutators have exactly twice the cyclic wedge. -/
private theorem quaternionCurvature (s t x y : Fin 3 → ℝ) :
    (⟨0,
      s 0 - t 0 + 2 * (x 1 * y 2 - y 1 * x 2),
      s 1 - t 1 + 2 * (x 2 * y 0 - y 2 * x 0),
      s 2 - t 2 + 2 * (x 0 * y 1 - y 0 * x 1)⟩ : Quaternion ℝ) =
      (⟨0, s 0, s 1, s 2⟩ : Quaternion ℝ) - ⟨0, t 0, t 1, t 2⟩ +
        ((⟨0, x 0, x 1, x 2⟩ : Quaternion ℝ) * ⟨0, y 0, y 1, y 2⟩ -
          ⟨0, y 0, y 1, y 2⟩ * ⟨0, x 0, x 1, x 2⟩) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    ring

theorem the_three_cyclic_wedges_and_the_same_weak_skew_jet_realize_the_full_ordered_quaternion_curvature :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    let Y₂ := Lp Y 2 μ
    let wedge := fun (v w : E) => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      v ij.1 * w ij.2 - v ij.2 * w ij.1) : Y)
    let Q₀ := Quaternion ℝ
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    let curv := fun (a : Fin 3 → H) (p : E) (i j : Fin 3) =>
      A a p i.succ j - A a p j.succ i + (A a p 0 i * A a p 0 j - A a p 0 j * A a p 0 i)
    let U := Fin 3 → H
    let V₀ := Fin 3 → Y₂
    let read := fun (f : V₀) (p : E) (i j : Fin 3) =>
      (⟨0, f 0 p (i,j), f 1 p (i,j), f 2 p (i,j)⟩ : Q₀)
    ∀ (W : Submodule ℝ H) (C : H →L[ℝ] Y₂) (D : H →L[ℝ] H →L[ℝ] Y₂),
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ∀ w ∈ closure (W : Set H),
        ⇑(D z w) =ᵐ[μ] fun p => wedge (z p 0) (w p 0)) →
      ∃ Q : U →L[ℝ] U →L[ℝ] V₀,
        (∀ a b : U, Q a b = ![(2 : ℝ) • D (a 1) (b 2), (2 : ℝ) • D (a 2) (b 0),
          (2 : ℝ) • D (a 0) (b 1)]) ∧ ‖Q‖ ≤ 2 * ‖D‖ ∧
        let F := fun (x : U) i => C (x i) + Q x x i
        Continuous F ∧
        (∀ a b, ‖F a - F b‖ ≤ (‖C‖ + ‖Q‖ * (‖a‖ + ‖b‖)) * ‖a - b‖) ∧
        (∀ a : U, (∀ k, a k ∈ closure (W : Set H)) →
          ∀ᵐ p ∂μ, ∀ i j, read (F a) p i j = curv a p i j) := by
  intro E V B μ H Y sk Y₂ wedge Q₀ A curv U V₀ read W C D hC hD
  obtain ⟨Q, hQ, hQnorm⟩ := cyclicOperator D
  obtain ⟨hContinuous, hDifference⟩ := diagonalCurvature C Q
  refine ⟨Q, ?_, hQnorm, hContinuous, hDifference, ?_⟩
  · intro a b
    funext k
    rw [hQ]
    fin_cases k <;> rfl
  · intro a ha
    have hskew : ∀ᵐ p ∂μ, ∀ k : Fin 3, C (a k) p = sk (a k p) :=
      ae_all_iff.mpr fun k => hC (a k)
    have hwedge : ∀ᵐ p ∂μ, ∀ k : Fin 3,
        D (a (cyclicLeft k)) (a (cyclicRight k)) p =
          wedge (a (cyclicLeft k) p 0) (a (cyclicRight k) p 0) :=
      ae_all_iff.mpr fun k => hD _ (ha _) _ (ha _)
    have hscale : ∀ᵐ p ∂μ, ∀ k : Fin 3,
        Q a a k p = (2 : ℝ) • D (a (cyclicLeft k)) (a (cyclicRight k)) p := by
      apply ae_all_iff.mpr
      intro k
      rw [hQ]
      exact Lp.coeFn_smul _ _
    have hsum : ∀ᵐ p ∂μ, ∀ k : Fin 3,
        (C (a k) + Q a a k) p = C (a k) p + Q a a k p :=
      ae_all_iff.mpr fun k => Lp.coeFn_add _ _
    filter_upwards [hskew, hwedge, hscale, hsum] with p hc hd hr hs
    intro i j
    have hslot (k : Fin 3) :
        (C (a k) + Q a a k) p (i, j) =
          a k p i.succ j - a k p j.succ i +
            2 * (a (cyclicLeft k) p 0 i * a (cyclicRight k) p 0 j -
              a (cyclicLeft k) p 0 j * a (cyclicRight k) p 0 i) := by
      rw [hs k, hr k, hc k, hd k]
      rfl
    change (⟨0, (C (a 0) + Q a a 0) p (i,j), (C (a 1) + Q a a 1) p (i,j),
      (C (a 2) + Q a a 2) p (i,j)⟩ : Quaternion ℝ) = curv a p i j
    rw [hslot 0, hslot 1, hslot 2]
    exact quaternionCurvature
      (fun k => a k p i.succ j) (fun k => a k p j.succ i)
      (fun k => a k p 0 i) (fun k => a k p 0 j)

end KnotHolonomy.ProofExecution20261113.TheAlternatingNineSlotsAndHamiltonCommutatorDefineTheTrueContinuousThreeComponentCurvature
