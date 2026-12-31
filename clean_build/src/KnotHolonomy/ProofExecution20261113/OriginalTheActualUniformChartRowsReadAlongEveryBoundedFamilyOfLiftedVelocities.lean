import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualUniformChartRowsReadAlongEveryBoundedFamilyOfLiftedVelocities

universe u

/-- Use the actual matrix entries of the real endomorphism inclusion. -/
private theorem matrix_reading_is_bounded :
    ∃ L : V →L[ℝ] Matrix2, ∀ x, L x = matrixRead x := by
  let R := ASDAdjoint.AdjointFiber.endInclusion ASDSectors.SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let T : V →ₗ[ℝ] Matrix2 :=
    { toFun := matrixRead
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add R x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul R r x) }
  exact ⟨T.toContinuousLinearMap, fun _ => rfl⟩

/-- Resolve the four chart equations on one velocity. The two multiplications
remain on their original sides when taking the real linear combination. -/
private theorem gauge_equation_in_direction
    (F : E4 →L[ℝ] Matrix2) (P : Matrix2)
    (A B : Fin 4 → V)
    (hrow : ∀ j,
      F (S4StereographicMetric.basis j) + matrixRead (B j) * P =
        P * matrixRead (A j))
    (v : E4) :
    F v =
      P * (∑ j : Fin 4, v j • matrixRead (A j)) -
        (∑ j : Fin 4, v j • matrixRead (B j)) * P := by
  let e := S4StereographicMetric.basis
  have hexpand : (∑ j : Fin 4, v j • e j) = v := by
    let basis := EuclideanSpace.basisFun (Fin 4) ℝ
    have hsame (j : Fin 4) : basis j = e j :=
      EuclideanSpace.basisFun_apply _ _ j
    have hcoord (j : Fin 4) : basis.repr v j = v j :=
      EuclideanSpace.basisFun_repr (Fin 4) ℝ v j
    simpa only [hsame, hcoord] using basis.sum_repr v
  have hcomponent (j : Fin 4) :
      F (v j • e j) =
        P * (v j • matrixRead (A j)) -
          (v j • matrixRead (B j)) * P := by
    have hj : F (e j) = P * matrixRead (A j) - matrixRead (B j) * P :=
      eq_sub_of_add_eq (hrow j)
    rw [map_smul, hj, smul_sub, mul_smul_comm, smul_mul_assoc]
  calc
    F v = F (∑ j : Fin 4, v j • e j) :=
      congrArg F hexpand.symm
    _ = ∑ j : Fin 4, F (v j • e j) := map_sum F _ _
    _ = ∑ j : Fin 4,
        (P * (v j • matrixRead (A j)) -
          (v j • matrixRead (B j)) * P) :=
      Finset.sum_congr rfl fun j _ => hcomponent j
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]

/-- The outer derivative is unrestricted at the evaluation point, so the
lift only needs its given derivative within the parameter set. -/
private theorem derivative_on_one_lift
    (X : Set E4) (Q : E4 → Matrix2)
    (A B : Fin 4 → E4 → V)
    (hopen : IsOpen X)
    (hsmooth : ContDiffOn ℝ 1 Q X)
    (hrow : ∀ j x, x ∈ X →
      fderiv ℝ Q x (S4StereographicMetric.basis j) +
        matrixRead (B j x) * Q x = Q x * matrixRead (A j x))
    (I : Set ℝ) (t : ℝ) (z : ℝ → E4) (v : E4)
    (hx : z t ∈ X) (hz : HasDerivWithinAt z v I t) :
    HasDerivWithinAt (fun s => Q (z s))
      (Q (z t) * (∑ j : Fin 4, v j • matrixRead (A j (z t))) -
        (∑ j : Fin 4, v j • matrixRead (B j (z t))) * Q (z t)) I t := by
  have hlocal : ContDiffAt ℝ 1 Q (z t) :=
    hsmooth.contDiffAt (hopen.mem_nhds hx)
  have hd : DifferentiableAt ℝ Q (z t) :=
    hlocal.differentiableAt (by simp)
  have hcomp : HasDerivWithinAt (fun s => Q (z s))
      (fderiv ℝ Q (z t) v) I t :=
    hd.hasFDerivAt.comp_hasDerivWithinAt t hz
  have hvalue := gauge_equation_in_direction
    (fderiv ℝ Q (z t)) (Q (z t))
    (fun j => A j (z t)) (fun j => B j (z t))
    (fun j => hrow j (z t) hx) v
  rw [hvalue] at hcomp
  exact hcomp

/-- Finite intersections take place before any chart or base point is
selected. Empty charts contribute vacuous conditions. -/
private theorem simultaneous_row_modulus
    (W : Type u) [Finite W] (X : W → Set E4)
    (B : W → ℕ → Fin 4 → E4 → V) (C : W → Fin 4 → E4 → V)
    (hlim : ∀ w j,
      TendstoUniformlyOn (fun n => B w n j) (C w j) atTop (X w))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ w j x, x ∈ X w →
      ‖B w m j x - B w n j x‖ ≤ δ := by
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hall :
      ∀ᶠ n : ℕ in atTop, ∀ w j, ∀ x ∈ X w,
        dist (C w j x) (B w n j x) < δ / 2 := by
    refine Filter.eventually_all.mpr fun w => ?_
    refine Filter.eventually_all.mpr fun j => ?_
    exact Metric.tendstoUniformlyOn_iff.mp (hlim w j) (δ / 2) hhalf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hall
  refine ⟨N, ?_⟩
  intro m hm n hn w j x hx
  have hm' : dist (B w m j x) (C w j x) < δ / 2 := by
    rw [dist_comm]
    exact hN m hm w j x hx
  have hn' : dist (C w j x) (B w n j x) < δ / 2 :=
    hN n hn w j x hx
  calc
    ‖B w m j x - B w n j x‖ =
        dist (B w m j x) (B w n j x) := (dist_eq_norm _ _).symm
    _ ≤ dist (B w m j x) (C w j x) +
        dist (C w j x) (B w n j x) := dist_triangle _ _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hm'.le hn'.le
    _ = δ := add_halves δ

/-- Bound the actual difference of the two readings using the same velocity
in both sums, without a submultiplicative matrix norm assumption. -/
private theorem four_row_difference
    (L : V →L[ℝ] Matrix2) (hL : ∀ x, L x = matrixRead x)
    (D δ : ℝ) (hD : 0 ≤ D)
    (v : E4) (hv : ∀ j, ‖v j‖ ≤ D)
    (U T : Fin 4 → V)
    (hclose : ∀ j, ‖U j - T j‖ ≤ δ) :
    ‖(∑ j : Fin 4, v j • matrixRead (U j)) -
      (∑ j : Fin 4, v j • matrixRead (T j))‖ ≤
      (4 * D * ‖L‖) * δ := by
  let diff := fun j : Fin 4 =>
    v j • matrixRead (U j) - v j • matrixRead (T j)
  have hdiff (j : Fin 4) : diff j = v j • L (U j - T j) := by
    unfold diff
    rw [map_sub, hL, hL, smul_sub]
  have hread (j : Fin 4) : ‖L (U j - T j)‖ ≤ ‖L‖ * δ := by
    calc
      ‖L (U j - T j)‖ ≤ ‖L‖ * ‖U j - T j‖ :=
        L.le_opNorm _
      _ ≤ ‖L‖ * δ :=
        mul_le_mul_of_nonneg_left (hclose j) (norm_nonneg L)
  have hterm (j : Fin 4) : ‖diff j‖ ≤ D * (‖L‖ * δ) := by
    rw [hdiff, norm_smul]
    calc
      ‖v j‖ * ‖L (U j - T j)‖ ≤ D * ‖L (U j - T j)‖ :=
        mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)
      _ ≤ D * (‖L‖ * δ) :=
        mul_le_mul_of_nonneg_left (hread j) hD
  rw [← Finset.sum_sub_distrib]
  change ‖∑ j : Fin 4, diff j‖ ≤ _
  calc
    ‖∑ j : Fin 4, diff j‖ ≤ ∑ j : Fin 4, ‖diff j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 4, D * (‖L‖ * δ) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = 4 * (D * (‖L‖ * δ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (4 * D * ‖L‖) * δ := by ring

theorem the_same_classical_gauge_equations_along_the_chosen_lifts_have_uniformly_cauchy_corrected_velocity_coefficients :
  ∀ (W Y : Type u) [Finite W]
    (X : W → Set E4) (Q : W → ℕ → E4 → Matrix2)
    (A B : W → ℕ → Fin 4 → E4 → V) (C : W → Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    (∀ w, IsOpen (X w)) →
    (∀ w n, ContDiffOn ℝ 1 (Q w n) (X w)) →
    (∀ w n j z, z ∈ X w →
      fderiv ℝ (Q w n) z (e j) + matrixRead (B w n j z) * Q w n z =
        Q w n z * matrixRead (A w n j z)) →
    (∀ w j, TendstoUniformlyOn (fun n => B w n j) (C w j) atTop (X w)) →
    ∀ (σ : Y → W) (τ : Y → ℝ) (z : Y → ℝ → E4) (v : Y → E4),
    let I₀ := Icc (0 : ℝ) 1
    let a := fun n y => ∑ j : Fin 4, v y j • matrixRead (A (σ y) n j (z y (τ y)))
    let b := fun n y => ∑ j : Fin 4, v y j • matrixRead (B (σ y) n j (z y (τ y)))
    let q := fun n y s => Q (σ y) n (z y s)
    (∀ y, z y (τ y) ∈ X (σ y)) →
    (∀ y, HasDerivWithinAt (z y) (v y) I₀ (τ y)) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ y j, ‖v y j‖ ≤ D) →
    (∀ n y, HasDerivWithinAt (q n y)
      (q n y (τ y) * a n y - b n y * q n y (τ y)) I₀ (τ y)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
      ‖b m y - b n y‖ < ε) := by
  intro W Y _ X Q A B C e hopen hsmooth hrow hlim
    σ τ z v I₀ a b q hx hz hbound
  constructor
  · intro n y
    exact derivative_on_one_lift
      (X (σ y)) (Q (σ y) n) (A (σ y) n) (B (σ y) n)
      (hopen (σ y)) (hsmooth (σ y) n) (hrow (σ y) n)
      I₀ (τ y) (z y) (v y) (hx y) (hz y)
  · obtain ⟨D, hD, hv⟩ := hbound
    obtain ⟨L, hL⟩ := matrix_reading_is_bounded
    let K : ℝ := 4 * D * ‖L‖
    have hK : 0 ≤ K := by
      unfold K
      positivity
    intro ε hε
    -- The added unit leaves strict slack even for zero velocities.
    have hden : 0 < K + 1 := by positivity
    let δ := ε / (K + 1)
    have hδ : 0 < δ := div_pos hε hden
    have hbudget : K * δ < ε := by
      calc
        K * δ < (K + 1) * δ :=
          mul_lt_mul_of_pos_right (lt_add_one K) hδ
        _ = ε := mul_div_cancel₀ ε hden.ne'
    obtain ⟨N, hN⟩ :=
      simultaneous_row_modulus W X B C hlim δ hδ
    refine ⟨N, ?_⟩
    intro m hm n hn y
    let x := z y (τ y)
    let w := σ y
    have hmem : x ∈ X w := hx y
    have hclose (j : Fin 4) :
        ‖B w m j x - B w n j x‖ ≤ δ :=
      hN m hm n hn w j x hmem
    have hb : ‖b m y - b n y‖ ≤ K * δ :=
      four_row_difference L hL D δ hD (v y) (hv y)
        (fun j => B w m j x) (fun j => B w n j x) hclose
    exact lt_of_le_of_lt hb hbudget

end KnotHolonomy.ProofExecution20261113.OriginalTheActualUniformChartRowsReadAlongEveryBoundedFamilyOfLiftedVelocities
