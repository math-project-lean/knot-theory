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

namespace KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading

universe u

private def packQuaternion : (Fin 4 → ℝ) →ₗ[ℝ] Quaternion ℝ where
  toFun v := ⟨v 0, v 1, v 2, v 3⟩
  map_add' v w := by apply Quaternion.ext <;> rfl
  map_smul' r v := by apply Quaternion.ext <;> rfl

private def readQuaternion : Quaternion ℝ →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  map_add' q r := by ext i; fin_cases i <;> rfl
  map_smul' r q := by ext i; fin_cases i <;> rfl

private def unitCoordinate (i : Fin 4) : Quaternion ℝ :=
  packQuaternion (Pi.single i 1)

private def structureConstant (k i j : Fin 4) : ℝ :=
  readQuaternion (unitCoordinate i * unitCoordinate j) k

private theorem quaternionBasis (v : Fin 4 → ℝ) :
    packQuaternion v = ∑ i, v i • unitCoordinate i := by
  have hv : v = ∑ i : Fin 4, Pi.single i (v i) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Pi.single_eq_of_ne (Ne.symm hik)]
    · simp
  have hsingle (i : Fin 4) :
      Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
    funext k
    by_cases hik : i = k
    · subst k
      simp
    · simp [Pi.single_eq_of_ne (Ne.symm hik)]
  calc
    packQuaternion v = packQuaternion (∑ i : Fin 4, Pi.single i (v i)) :=
      congrArg packQuaternion hv
    _ = ∑ i, v i • unitCoordinate i := by
      simp only [map_sum, hsingle, map_smul, unitCoordinate]

private theorem productRead (a b : Fin 4 → ℝ) (k : Fin 4) :
    readQuaternion (packQuaternion a * packQuaternion b) k =
      ∑ i, ∑ j, (a i * b j) * structureConstant k i j := by
  have hprod :
      packQuaternion a * packQuaternion b =
        ∑ i, ∑ j, (a i * b j) • (unitCoordinate i * unitCoordinate j) := by
    rw [quaternionBasis a, quaternionBasis b, Finset.sum_mul]
    simp only [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_comm (b j) (a i)]
  rw [hprod]
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, structureConstant]

private theorem orderedRead (a b s t : Fin 4 → ℝ) :
    packQuaternion (fun k => ∑ i, ∑ j, structureConstant k i j *
      (a i * b j + s i * t j)) = packQuaternion a * packQuaternion b +
      packQuaternion s * packQuaternion t ∧
    packQuaternion (fun k => ∑ i, ∑ j, structureConstant k j i *
      (a i * b j + s i * t j)) = packQuaternion b * packQuaternion a +
      packQuaternion t * packQuaternion s := by
  have hleft (a' b' s' t' : Fin 4 → ℝ) :
      packQuaternion (fun k => ∑ i, ∑ j, structureConstant k i j *
        (a' i * b' j + s' i * t' j)) =
        packQuaternion a' * packQuaternion b' + packQuaternion s' * packQuaternion t' := by
    have hread (v : Fin 4 → ℝ) : readQuaternion (packQuaternion v) = v := by
      funext k
      fin_cases k <;> rfl
    have hpack (q : Quaternion ℝ) : packQuaternion (readQuaternion q) = q := by
      apply Quaternion.ext <;> rfl
    apply_fun readQuaternion
    · rw [hread, map_add]
      funext k
      simp only [Pi.add_apply, productRead, mul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _)
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _)
    · intro q r hr
      simpa only [hpack] using congrArg packQuaternion hr
  refine ⟨hleft a b s t, ?_⟩
  rw [← hleft b a t s]
  congr 1
  funext k
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (a j) (b i), mul_comm (s j) (t i)]

section Lift

variable {Y H : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private def liftCoefficients (d : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (M : Y →L[ℝ] H →L[ℝ] H) :
    (Fin 4 → Y) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H) :=
  ∑ i, ∑ j,
    let output : H →L[ℝ] (Fin 4 → H) :=
      ContinuousLinearMap.pi fun k => d k i j • ContinuousLinearMap.id ℝ H
    ((ContinuousLinearMap.compL ℝ (Fin 4 → H) H (Fin 4 → H)) output).comp
      (M.bilinearComp (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj j))

private theorem liftCoefficients_apply (d : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (M : Y →L[ℝ] H →L[ℝ] H) (x : Fin 4 → Y) (y : Fin 4 → H) (k : Fin 4) :
    liftCoefficients d M x y k = ∑ i, ∑ j, d k i j • M (x i) (y j) := by
  simp only [liftCoefficients, sum_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.id_apply]

private theorem liftCoefficients_laws (d : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (M : Y →L[ℝ] H →L[ℝ] H)
    (hd : ∀ k j, d k 0 j = (Pi.single j (1 : ℝ) : Fin 4 → ℝ) k) :
    (∀ e : Y, (∀ w, M e w = w) → ∀ y, liftCoefficients d M (Pi.single 0 e) y = y) ∧
    (∀ (S : Submodule ℝ H) x y, (∀ i j, M (x i) (y j) ∈ S) →
      ∀ k, liftCoefficients d M x y k ∈ S) := by
  constructor
  · intro e he y
    funext k
    rw [liftCoefficients_apply, Finset.sum_eq_single 0]
    · simp only [Pi.single_eq_same, he, hd]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  · intro S x y h k
    rw [liftCoefficients_apply]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (h i j)

end Lift

private theorem eventuallyWeightedRead {H Ω : Type u} [AddCommMonoid H] [Module ℝ H]
    (l : Filter Ω) (θ : H → Ω → ℝ)
    (ha : ∀ z w, ∀ᶠ p in l, θ (z + w) p = θ z p + θ w p)
    (hs : ∀ (r : ℝ) z, ∀ᶠ p in l, θ (r • z) p = r * θ z p) :
    ∀ (d : Fin 4 → Fin 4 → Fin 4 → ℝ) (w : Fin 4 → Fin 4 → H),
    ∀ᶠ p in l, ∀ k,
      θ (∑ i, ∑ j, d k i j • w i j) p = ∑ i, ∑ j, d k i j * θ (w i j) p := by
  have hzero : ∀ᶠ p in l, θ 0 p = 0 := by
    simpa only [zero_smul, zero_mul] using hs 0 (0 : H)
  have hsum (f : Fin 4 → H) (s : Finset (Fin 4)) :
      ∀ᶠ p in l, θ (∑ i ∈ s, f i) p = ∑ i ∈ s, θ (f i) p := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hzero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [ha (f i) (∑ j ∈ s, f j), ih] with p hadd hrest
      rw [hadd, hrest]
  intro d w
  apply eventually_all.mpr
  intro k
  have hinner (i : Fin 4) :
      ∀ᶠ p in l, θ (∑ j, d k i j • w i j) p = ∑ j, d k i j * θ (w i j) p := by
    filter_upwards [hsum (fun j => d k i j • w i j) Finset.univ,
      eventually_all.mpr (fun j => hs (d k i j) (w i j))]
      with p ht hsmul
    rw [ht]
    exact Finset.sum_congr rfl fun j _ => hsmul j
  filter_upwards [hsum (fun i => ∑ j, d k i j • w i j) Finset.univ,
    eventually_all.mpr hinner] with p ht hi
  rw [ht]
  exact Finset.sum_congr rfl fun i _ => hi i


theorem the_ordered_hamilton_products_lift_bilinearly_and_each_two_term_almost_linear_reading_is_exact :
  ∀ (Y₀ H : Type u) [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup H] [NormedSpace ℝ H],
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let read := fun (q : Q₀) => ![q.re, q.imI, q.imJ, q.imK]
    let basis := fun (i : Fin 4) => quat (Pi.single i 1)
    let c := fun (k i j : Fin 4) => read (basis i * basis j) k
    ∀ M : Y₀ →L[ℝ] H →L[ℝ] H,
      ∃ L R : (Fin 4 → Y₀) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H),
        (∀ x y k, L x y k = ∑ i, ∑ j, c k i j • M (x i) (y j)) ∧
        (∀ x y k, R x y k = ∑ i, ∑ j, c k j i • M (x i) (y j)) ∧
        (∀ e : Y₀, (∀ w, M e w = w) → ∀ y, L (Pi.single 0 e) y = y ∧ R (Pi.single 0 e) y = y) ∧
        (∀ (S : Submodule ℝ H) x y, (∀ i j, M (x i) (y j) ∈ S) →
          ∀ k, L x y k ∈ S ∧ R x y k ∈ S) ∧
        ∀ (Ω : Type u) (l : Filter Ω) (θ : H → Ω → ℝ),
          (∀ z w, ∀ᶠ p in l, θ (z + w) p = θ z p + θ w p) →
          (∀ (r : ℝ) z, ∀ᶠ p in l, θ (r • z) p = r * θ z p) →
          ∀ (x : Fin 4 → Y₀) (y : Fin 4 → H) (a b s t : Ω → Fin 4 → ℝ),
            (∀ i j, ∀ᶠ p in l, θ (M (x i) (y j)) p = a p i * b p j + s p i * t p j) →
            ∀ᶠ p in l,
              quat (fun k => θ (L x y k) p) = quat (a p) * quat (b p) + quat (s p) * quat (t p) ∧
              quat (fun k => θ (R x y k) p) = quat (b p) * quat (a p) + quat (t p) * quat (s p) := by

  intro Y H _ _ _ _ Q₀ quat read basis c M
  let dₗ := structureConstant
  let dᵣ := fun k i j => structureConstant k j i
  let L := liftCoefficients dₗ M
  let R := liftCoefficients dᵣ M
  have hL := liftCoefficients_apply dₗ M
  have hR := liftCoefficients_apply dᵣ M
  have hunit : unitCoordinate 0 = (1 : Quaternion ℝ) := by
    apply Quaternion.ext <;> norm_num [unitCoordinate, packQuaternion, Pi.single_apply]
  have hcoord (j : Fin 4) : readQuaternion (unitCoordinate j) = Pi.single j 1 := by
    funext k
    fin_cases k <;> rfl
  have hdₗ (k j : Fin 4) : dₗ k 0 j = (Pi.single j (1 : ℝ) : Fin 4 → ℝ) k := by
    change readQuaternion (unitCoordinate 0 * unitCoordinate j) k = _
    rw [hunit, one_mul, hcoord]
  have hdᵣ (k j : Fin 4) : dᵣ k 0 j = (Pi.single j (1 : ℝ) : Fin 4 → ℝ) k := by
    change readQuaternion (unitCoordinate j * unitCoordinate 0) k = _
    rw [hunit, mul_one, hcoord]
  obtain ⟨huL, hsL⟩ := liftCoefficients_laws dₗ M hdₗ
  obtain ⟨huR, hsR⟩ := liftCoefficients_laws dᵣ M hdᵣ
  refine ⟨L, R, hL, hR, fun e h y => ⟨huL e h y, huR e h y⟩,
    fun S x y h k => ⟨hsL S x y h k, hsR S x y h k⟩, ?_⟩
  intro Ω l θ hAdd hSMul x y a b s t hPair
  let w := fun i j => M (x i) (y j)
  filter_upwards [eventuallyWeightedRead l θ hAdd hSMul dₗ w,
    eventuallyWeightedRead l θ hAdd hSMul dᵣ w,
    eventually_all.mpr (fun i => eventually_all.mpr (hPair i))] with p hLeft hRight hp
  obtain ⟨hprodL, hprodR⟩ := orderedRead (a p) (b p) (s p) (t p)
  have hsum (d : Fin 4 → Fin 4 → Fin 4 → ℝ)
      (hd : ∀ k, θ (∑ i, ∑ j, d k i j • w i j) p =
        ∑ i, ∑ j, d k i j * θ (w i j) p) (k : Fin 4) :
      θ (∑ i, ∑ j, d k i j • w i j) p =
        ∑ i, ∑ j, d k i j * (a p i * b p j + s p i * t p j) := by
    rw [hd k]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => congrArg (d k i j * ·) (hp i j)
  have hl (k : Fin 4) : θ (L x y k) p =
      ∑ i, ∑ j, dₗ k i j * (a p i * b p j + s p i * t p j) := by
    rw [hL x y k]
    exact hsum dₗ hLeft k
  have hr (k : Fin 4) : θ (R x y k) p =
      ∑ i, ∑ j, dᵣ k i j * (a p i * b p j + s p i * t p j) := by
    rw [hR x y k]
    exact hsum dᵣ hRight k
  constructor
  · change packQuaternion (fun k => θ (L x y k) p) = _
    rw [funext hl]
    exact hprodL
  · change packQuaternion (fun k => θ (R x y k) p) = _
    rw [funext hr]
    exact hprodR

end KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
