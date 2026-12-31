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

namespace KnotHolonomy.ProofExecution20261113.OneBoundedFourByFourCoefficientOperatorEncodesTheTrueQuaternionGaugeEquation

universe u

section CoefficientRows

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

private def prependZero : (Fin 3 → H) →L[ℝ] (Fin 4 → H) :=
  ContinuousLinearMap.pi fun j =>
    Fin.cases (motive := fun _ : Fin 4 => (Fin 3 → H) →L[ℝ] H)
      0 (fun i => ContinuousLinearMap.proj i) j

private theorem prependZero_apply (a : Fin 3 → H) :
    prependZero a = Fin.cases (motive := fun _ : Fin 4 => H) 0 a := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [prependZero]
  · simp [prependZero]

private def coefficientBlock (d : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (Fin 3 → H) →L[ℝ] (Fin 4 → Fin 4 → H) :=
  ContinuousLinearMap.pi fun k =>
    ContinuousLinearMap.pi fun i =>
      ∑ j, d k i j • (ContinuousLinearMap.proj j).comp prependZero

private theorem subtractProductRows (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (m : Fin 4 → H →L[ℝ] H) (u v : Fin 4 → H) (k : Fin 4) :
    (∑ i, ∑ j, c k i j • m i (u j)) - (∑ i, ∑ j, c k j i • m i (v j)) =
      ∑ i, m i ((∑ j, c k i j • u j) - (∑ j, c k j i • v j)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [map_sub, map_sum, map_smul]

end CoefficientRows

private theorem readQuaternionCoordinates (f g : Fin 4 → ℝ)
    (h : (⟨f 0, f 1, f 2, f 3⟩ : Quaternion ℝ) =
      (⟨g 0, g 1, g 2, g 3⟩ : Quaternion ℝ)) : f = g := by
  funext k
  fin_cases k
  · exact congrArg (fun q : Quaternion ℝ => q.re) h
  · exact congrArg (fun q : Quaternion ℝ => q.imI) h
  · exact congrArg (fun q : Quaternion ℝ => q.imJ) h
  · exact congrArg (fun q : Quaternion ℝ => q.imK) h

theorem one_fixed_coefficient_operator_on_pairs_of_connections_recovers_all_four_gauge_derivative_rows :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let read := fun (q : Q₀) => ![q.re, q.imI, q.imJ, q.imK]
    let basis := fun (i : Fin 4) => quat (Pi.single i 1)
    let c := fun (k i j : Fin 4) => read (basis i * basis j) k
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let inj := fun (a : Fin 3 → H) =>
      Fin.cases (motive := fun _ : Fin 4 => H) 0 a
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    ∀ (T : Set Y₀) (W : Submodule ℝ H) (M : Y₀ →L[ℝ] H →L[ℝ] H),
      (∀ q ∈ T, q.2 ∈ W) → (∀ q ∈ T, ∀ w ∈ W, M q w ∈ W) →
      (∀ z ∈ W, ∀ w ∈ W, (∀ᵐ p ∂μ, z p 0 = w p 0) → z = w) →
      ∀ L R : (Fin 4 → Y₀) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H),
        (∀ x y k, L x y k = ∑ i, ∑ j, c k i j • M (x i) (y j)) →
        (∀ x y k, R x y k = ∑ i, ∑ j, c k j i • M (x i) (y j)) →
      (∀ (x : Fin 4 → Y₀) (y : Fin 4 → H),
        (∀ k, x k ∈ T) → (∀ k, y k ∈ W) → ∀ᵐ p ∂μ, ∀ j : Fin 3,
          slot (L x y) p 0 j = val x p * slot y p 0 j ∧
          slot (R x y) p 0 j = slot y p 0 j * val x p) →
      ∃ D : (Fin 3 → H) × (Fin 3 → H) →L[ℝ] (Fin 4 → Fin 4 → H),
        (∀ a b k i, D (a,b) k i =
          (∑ j, c k i j • inj a j) - (∑ j, c k j i • inj b j)) ∧
        (∀ a b k i, ‖D (a,b) k i‖ ≤ ‖D‖ * max ‖a‖ ‖b‖) ∧
        ∀ a b : Fin 3 → H, (∀ j, a j ∈ W) → (∀ j, b j ∈ W) →
          (∀ k i, D (a,b) k i ∈ W) ∧
          ∀ x : Fin 4 → Y₀, (∀ k, x k ∈ T) →
            ((∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j =
                val x p * A a p 0 j - A b p 0 j * val x p) ↔
              ∀ k, (x k).2 = ∑ i, M (x i) (D (a,b) k i)) := by
  intro E V B μ H K X ext Q₀ quat read basis c Y₀ val slot dx inj A T W M hderiv hmul hfaith L R hL hR hread
  let leftRows : (Fin 3 → H) →L[ℝ] (Fin 4 → Fin 4 → H) := coefficientBlock c
  let rightRows : (Fin 3 → H) →L[ℝ] (Fin 4 → Fin 4 → H) :=
    coefficientBlock (fun k i j => c k j i)
  let D : (Fin 3 → H) × (Fin 3 → H) →L[ℝ] (Fin 4 → Fin 4 → H) :=
    leftRows.comp (ContinuousLinearMap.fst ℝ (Fin 3 → H) (Fin 3 → H)) -
      rightRows.comp (ContinuousLinearMap.snd ℝ (Fin 3 → H) (Fin 3 → H))
  have hD (a b : Fin 3 → H) (k i : Fin 4) :
      D (a,b) k i = (∑ j, c k i j • inj a j) - (∑ j, c k j i • inj b j) := by
    simp only [D, leftRows, rightRows, coefficientBlock, sub_apply, Pi.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.pi_apply, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply,
      prependZero_apply]
    rfl
  refine ⟨D, hD, ?_, ?_⟩
  · intro a b k i
    calc
      ‖D (a,b) k i‖ ≤ ‖D (a,b) k‖ := norm_le_pi_norm _ i
      _ ≤ ‖D (a,b)‖ := norm_le_pi_norm _ k
      _ ≤ ‖D‖ * max ‖a‖ ‖b‖ := by
        simpa only [Prod.norm_def] using D.le_opNorm (a,b)
  intro a b ha hb
  have hInj (u : Fin 3 → H) (hu : ∀ j, u j ∈ W) (j : Fin 4) : inj u j ∈ W := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact W.zero_mem
    · simpa only [inj, Fin.cases_succ] using hu i
  have hDW (k i : Fin 4) : D (a,b) k i ∈ W := by
    rw [hD]
    exact W.sub_mem
      (W.sum_mem fun j _ => W.smul_mem _ (hInj a ha j))
      (W.sum_mem fun j _ => W.smul_mem _ (hInj b hb j))
  refine ⟨hDW, ?_⟩
  intro x hx
  let s : Fin 4 → H := fun k => L x (inj a) k - R x (inj b) k
  have hRows (k : Fin 4) : s k = ∑ i, M (x i) (D (a,b) k i) := by
    simp only [s, hL, hR, hD]
    exact subtractProductRows c (fun i => M (x i)) (inj a) (inj b) k
  have hsW (k : Fin 4) : s k ∈ W := by
    rw [hRows]
    exact W.sum_mem fun i _ => hmul (x i) (hx i) _ (hDW k i)

  -- The inserted zero is interpreted through the representative of zero in Lp.
  have hPure (u : Fin 3 → H) :
      ∀ᵐ p ∂μ, ∀ j : Fin 3, slot (inj u) p 0 j = A u p 0 j := by
    filter_upwards [Lp.coeFn_zero V 2 μ] with p hp j
    apply Quaternion.ext
    · exact congrArg (fun v : V => v 0 j) hp
    · rfl
    · rfl
    · rfl
  have hSub : ∀ᵐ p ∂μ, ∀ j : Fin 3,
      slot s p 0 j = slot (L x (inj a)) p 0 j - slot (R x (inj b)) p 0 j := by
    have h : ∀ᵐ p ∂μ, ∀ k : Fin 4,
        s k p = L x (inj a) k p - R x (inj b) k p :=
      ae_all_iff.mpr fun k => Lp.coeFn_sub (L x (inj a) k) (R x (inj b) k)
    filter_upwards [h] with p hp j
    have hCoord (k : Fin 4) :
        s k p 0 j = L x (inj a) k p 0 j - R x (inj b) k p 0 j :=
      congrArg (fun v : V => v 0 j) (hp k)
    apply Quaternion.ext
    · exact hCoord 0
    · exact hCoord 1
    · exact hCoord 2
    · exact hCoord 3

  -- Both Hamilton products are read at the same points as the coefficient rows.
  have hProducts : ∀ᵐ p ∂μ, ∀ j : Fin 3,
      slot s p 0 j = val x p * A a p 0 j - A b p 0 j * val x p := by
    filter_upwards [hSub, hPure a, hPure b,
      hread x (inj a) hx (hInj a ha), hread x (inj b) hx (hInj b hb)]
      with p hsub hra hrb hl hr j
    rw [hsub j, (hl j).1, (hr j).2, hra j, hrb j]

  constructor
  · intro hGauge k
    rw [← hRows k]
    apply hfaith _ (hderiv _ (hx k)) _ (hsW k)
    filter_upwards [hGauge, hProducts] with p hg hp
    ext j
    have hq : dx x p j = slot s p 0 j := (hg j).trans (hp j).symm
    exact congrFun (readQuaternionCoordinates (fun i => (x i).2 p 0 j)
      (fun i => s i p 0 j) hq) k
  · intro hCoeff
    have hS : (fun k => (x k).2) = s :=
      funext fun k => (hCoeff k).trans (hRows k).symm
    filter_upwards [hProducts] with p hp j
    change slot (fun k => (x k).2) p 0 j = _
    rw [hS]
    exact hp j

end KnotHolonomy.ProofExecution20261113.OneBoundedFourByFourCoefficientOperatorEncodesTheTrueQuaternionGaugeEquation
