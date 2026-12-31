import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open private dx_smooth from KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
open MeasureTheory
open scoped InnerProductSpace ContDiff Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionTestReadsTheSignedPrincipalAndItsLowerTerm

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q4" => Quaternion ℝ

private def dir (j : Fin 4) (v : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))

private def connection (B C : Fin 4 → E4 → Q4) (j : Fin 4)
    (q : Q4) (x : E4) : Q4 := B j x * q - q * C j x

private def cov (B C : Fin 4 → E4 → Q4) (j : Fin 4)
    (φ : E4 → Q4) (x : E4) : Q4 :=
  fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) + B j x * φ x - φ x * C j x

private def principal (r : E4 → Q4) (q : Q4) (t : E4 → ℝ)
    (j : Fin 4) (p : E4 → ℝ) (x : E4) : ℝ :=
  dir j (fun z => p z * t z) x * ⟪q, r x⟫_ℝ

private def lower (B C : Fin 4 → E4 → Q4) (r : E4 → Q4) (q : Q4)
    (t : E4 → ℝ) (δ : Bool) (j : Fin 4) (p : E4 → ℝ) (x : E4) : ℝ :=
  t x * (p x * ⟪r x, connection B C j q x⟫_ℝ -
    (if δ then dir j p x * ⟪q, r x⟫_ℝ else 0))

private def cell (B C : Fin 4 → E4 → Q4) (r : E4 → Q4) (q : Q4)
    (t : E4 → ℝ) (δ : Bool) (j : Fin 4) (p : E4 → ℝ) (x : E4) : ℝ :=
  principal r q t j p x + lower B C r q t δ j p x

variable {U : Set E4} {B C R : Fin 4 → E4 → Q4} {t p : E4 → ℝ} {r : E4 → Q4}

private theorem dir_continuous (ht : ContDiff ℝ ∞ t) (j : Fin 4) :
    Continuous (dir j t) :=
  (dx_smooth ht j).continuous

private theorem dir_product (hp : ContDiff ℝ ∞ p) (ht : ContDiff ℝ ∞ t)
    (j : Fin 4) (x : E4) :
    dir j (fun z => p z * t z) x = p x * dir j t x + t x * dir j p x := by
  unfold dir
  rw [fderiv_fun_mul (hp.differentiable (by simp) x) (ht.differentiable (by simp) x)]
  rfl

-- The test vector, including its scalar weight, extends continuously by zero.
-- No derivative or global bound on the field paired with the test is needed.
private theorem weighted_pair (hU : IsOpen U) (hr : MemLp r 2 (volume.restrict U))
    (ht : Continuous t) (hK : HasCompactSupport t) (hs : tsupport t ⊆ U)
    (v : E4 → Q4) (hv : ContinuousOn v U) :
    Integrable (fun x => t x * ⟪r x, v x⟫_ℝ) volume := by
  let w := fun x => t x • v x
  have hw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact ht.continuousAt.smul (hv.continuousAt (hU.mem_nhds hx))
    · have hh : x ∉ tsupport w :=
        fun h => hx (hs (tsupport_smul_subset_left t v h))
      exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hh).symm
  have hw₂ : MemLp w 2 (volume.restrict U) :=
    hw.memLp_of_hasCompactSupport (hK.smul_right (f' := v))
  have hi : IntegrableOn (fun x => ⟪r x, w x⟫_ℝ) U volume := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hr.toLp r) (hw₂.toLp w)).congr
    filter_upwards [hr.coeFn_toLp, hw₂.coeFn_toLp] with x hrx hwx
    rw [hrx, hwx]
  have hz (x : E4) (hx : x ∉ U) : ⟪r x, w x⟫_ℝ = 0 := by
    have he : t x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    simp [w, he]
  simpa only [w, real_inner_smul_right] using hi.integrable_of_forall_notMem_eq_zero hz

private theorem principal_int (hU : IsOpen U) (hr : MemLp r 2 (volume.restrict U))
    (ht : ContDiff ℝ ∞ t) (hK : HasCompactSupport t) (hs : tsupport t ⊆ U)
    (q : Q4) (j : Fin 4) (hp : ContDiff ℝ ∞ p) :
    Integrable (principal r q t j p) volume := by
  have hk' : HasCompactSupport (fun z => p z * t z) := hK.mul_left (f := p)
  have hs' : tsupport (fun z => p z * t z) ⊆ U := tsupport_mul_subset_right.trans hs
  have hi := weighted_pair hU hr (dir_continuous (hp.mul ht) j)
    (hk'.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs')
    (fun _ => q) continuousOn_const
  simp only [real_inner_comm q] at hi
  exact hi

private theorem lower_int (hU : IsOpen U) (hr : MemLp r 2 (volume.restrict U))
    (hB : ∀ j, ContinuousOn (B j) U) (hC : ∀ j, ContinuousOn (C j) U)
    (ht : ContDiff ℝ ∞ t) (hK : HasCompactSupport t) (hs : tsupport t ⊆ U)
    (q : Q4) (δ : Bool) (j : Fin 4) (hp : ContDiff ℝ ∞ p) :
    Integrable (lower B C r q t δ j p) volume := by
  have hL : ContinuousOn (connection B C j q) U :=
    ((hB j).mul continuousOn_const).sub (continuousOn_const.mul (hC j))
  have h₁ := weighted_pair hU hr ht.continuous hK hs
    (fun x => p x • connection B C j q x) (hp.continuous.continuousOn.smul hL)
  have h₂ := weighted_pair hU hr ht.continuous hK hs
    (fun x => dir j p x • q) ((dir_continuous hp j).continuousOn.smul continuousOn_const)
  change Integrable (fun x => t x * (p x * ⟪r x, connection B C j q x⟫_ℝ -
    (if δ then dir j p x * ⟪q, r x⟫_ℝ else 0))) volume
  cases δ
  · simpa [real_inner_smul_right] using h₁
  · simpa [real_inner_smul_right, mul_sub, real_inner_comm q] using h₁.sub' h₂

private theorem cell_int (hU : IsOpen U) (hr : MemLp r 2 (volume.restrict U))
    (hB : ∀ j, ContinuousOn (B j) U) (hC : ∀ j, ContinuousOn (C j) U)
    (ht : ContDiff ℝ ∞ t) (hK : HasCompactSupport t) (hs : tsupport t ⊆ U)
    (q : Q4) (δ : Bool) (j : Fin 4) (hp : ContDiff ℝ ∞ p) :
    Integrable (cell B C r q t δ j p) volume :=
  (principal_int hU hr ht hK hs q j hp).add (lower_int hU hr hB hC ht hK hs q δ j hp)

private theorem cell_restrict (hs : tsupport t ⊆ U)
    (B C : Fin 4 → E4 → Q4) (r : E4 → Q4) (q : Q4) (δ : Bool)
    (j : Fin 4) (p : E4 → ℝ) :
    (∫ x in U, cell B C r q t δ j p x) = ∫ x, cell B C r q t δ j p x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : x ∉ tsupport t := fun h => hx (hs h)
  have hz' : x ∉ tsupport (fun z => p z * t z) := fun h => hz (tsupport_mul_subset_right h)
  simp [cell, principal, dir, lower, image_eq_zero_of_notMem_tsupport hz,
    fderiv_of_notMem_tsupport ℝ hz']

-- First expand the quaternion derivative only in the scalar test slot.
private theorem cov_pair (B C : Fin 4 → E4 → Q4) (r : E4 → Q4) (q : Q4)
    (ht : ContDiff ℝ ∞ t) (j : Fin 4) (x : E4) :
    ⟪r x, cov B C j (fun z => t z • q) x⟫_ℝ =
      dir j t x * ⟪q, r x⟫_ℝ + t x * ⟪r x, connection B C j q x⟫_ℝ := by
  unfold cov connection dir
  rw [fderiv_smul_const (ht.differentiable (by simp) x) q,
    ContinuousLinearMap.smulRight_apply, mul_smul_comm, smul_mul_assoc,
    add_sub_assoc, ← smul_sub, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm q (r x)]

private theorem div_cell (B C : Fin 4 → E4 → Q4) (r : E4 → Q4) (q : Q4)
    (ht : ContDiff ℝ ∞ t) (j : Fin 4) (hp : ContDiff ℝ ∞ p) (x : E4) :
    cell B C r q t true j (fun z => -p z) x =
      -(p x * ⟪r x, cov B C j (fun z => t z • q) x⟫_ℝ) := by
  unfold cell principal lower
  have hneg : ContDiff ℝ ∞ (fun z => -p z) := hp.neg
  rw [dir_product hneg ht, cov_pair B C r q ht, ite_eq_left rfl]
  ring

private theorem positive_cell (B C : Fin 4 → E4 → Q4) (r : E4 → Q4) (q : Q4)
    (ht : ContDiff ℝ ∞ t) (j : Fin 4) (hp : ContDiff ℝ ∞ p) (x : E4) :
    cell B C r q t false j p x =
      ⟪r x, cov B C j (fun z => p z • t z • q) x⟫_ℝ := by
  have he : (fun z => p z • t z • q) = fun z => (p z * t z) • q :=
    funext fun _ => (mul_smul _ _ _).symm
  rw [he, cov_pair B C r q (hp.mul ht)]
  simp only [cell, principal, lower, Bool.false_eq_true, ite_false, sub_zero]
  ring

private theorem cell_sub (B C : Fin 4 → E4 → Q4) (r : E4 → Q4) (q : Q4)
    (ht : ContDiff ℝ ∞ t) (j : Fin 4) {u : E4 → ℝ}
    (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u) (x : E4) :
    cell B C r q t false j (fun z => p z - u z) x =
      cell B C r q t false j p x - cell B C r q t false j u x := by
  unfold cell principal lower
  have hsub : ContDiff ℝ ∞ (fun z => p z - u z) := hp.sub hu
  rw [dir_product hsub ht, dir_product hp ht, dir_product hu ht]
  have he : dir j (fun z => p z - u z) x = dir j p x - dir j u x := by
    unfold dir
    rw [fderiv_fun_sub (hp.differentiable (by simp) x) (hu.differentiable (by simp) x)]
    rfl
  rw [he]
  simp only [Bool.false_eq_true, ite_false]
  ring

private theorem double_integral (μ : Measure E4) (f : Fin 4 → Fin 4 → E4 → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) :
    Integrable (fun x => ∑ i, ∑ j, f i j x) μ ∧
    (∫ x, ∑ i, ∑ j, f i j x ∂μ) = ∑ i, ∑ j, ∫ x, f i j x ∂μ := by
  have h (i : Fin 4) : Integrable (fun x => ∑ j, f i j x) μ :=
    integrable_finsetSum _ (fun j _ => hf i j)
  refine ⟨integrable_finsetSum _ (fun i _ => h i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => h i)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hf i j)

private theorem read_row (hU : IsOpen U) (hR : ∀ i, MemLp (R i) 2 (volume.restrict U))
    (hB : ∀ j, ContinuousOn (B j) U) (hC : ∀ j, ContinuousOn (C j) U)
    (ht : ContDiff ℝ ∞ t) (hK : HasCompactSupport t) (hs : tsupport t ⊆ U)
    (q : Q4) (δ : Bool) (P : Fin 4 → Fin 4 → E4 → ℝ)
    (hP : ∀ j i, ContDiff ℝ ∞ (P j i))
    (hz : (∑ i, ∑ j, ∫ x in U, cell B C (R i) q t δ j (P j i) x) = 0) :
    let F := fun x => ∑ i, ((∑ j, P j i x * ⟪R i x, connection B C j q x⟫_ℝ) -
      (if δ then (∑ j, dir j (P j i) x) * ⟪q, R i x⟫_ℝ else 0))
    Integrable (fun x => t x * F x) volume ∧
    (∀ j i, Integrable (principal (R i) q t j (P j i)) volume) ∧
    (∫ x, t x * F x) = -(∑ j, ∑ i, ∫ x, principal (R i) q t j (P j i) x) := by
  intro F
  let A := fun i j => principal (R i) q t j (P j i)
  let H := fun i j => lower B C (R i) q t δ j (P j i)
  have hA (i j) : Integrable (A i j) volume :=
    principal_int hU (hR i) ht hK hs q j (hP j i)
  have hH (i j) : Integrable (H i j) volume :=
    lower_int hU (hR i) hB hC ht hK hs q δ j (hP j i)
  have he : (fun x => t x * F x) = fun x => ∑ i, ∑ j, H i j x := by
    funext x
    dsimp only [F, H, lower]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    cases δ <;> simp [Finset.sum_sub_distrib, Finset.sum_mul]
  have hc (i j) : (∫ x in U, cell B C (R i) q t δ j (P j i) x) =
      (∫ x, A i j x) + (∫ x, H i j x) := by
    rw [cell_restrict hs]
    exact integral_add (hA i j) (hH i j)
  simp_rw [hc, Finset.sum_add_distrib] at hz
  obtain ⟨hint, hsum⟩ := double_integral volume H hH
  rw [he]
  refine ⟨hint, fun j i => hA i j, ?_⟩
  rw [hsum]
  rw [Finset.sum_comm (f := fun i j => ∫ x, A i j x)] at hz
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)

private theorem read_divergence (hU : IsOpen U) (hR : ∀ i, MemLp (R i) 2 (volume.restrict U))
    (hB : ∀ j, ContinuousOn (B j) U) (hC : ∀ j, ContinuousOn (C j) U)
    (ht : ContDiff ℝ ∞ t) (hK : HasCompactSupport t) (hs : tsupport t ⊆ U)
    (q : Q4) (g : Fin 4 → Fin 4 → E4 → ℝ) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hz : (∫ x in U, ∑ i, ∑ j,
      g i j x * ⟪R i x, cov B C j (fun z => t z • q) x⟫_ℝ) = 0) :
    (∑ i, ∑ j, ∫ x in U, cell B C (R i) q t true j (fun z => -g i j z) x) = 0 := by
  let f := fun i j => cell B C (R i) q t true j (fun z => -g i j z)
  have hf (i j) : Integrable (f i j) (volume.restrict U) :=
    (cell_int hU (hR i) hB hC ht hK hs q true j (hg i j).neg).integrableOn
  change (∑ i, ∑ j, ∫ x in U, f i j x) = 0
  rw [← (double_integral _ f hf).2]
  have he (x : E4) : (∑ i, ∑ j, f i j x) =
      -(∑ i, ∑ j, g i j x * ⟪R i x, cov B C j (fun z => t z • q) x⟫_ℝ) := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      div_cell B C (R i) q ht j (hg i j) x
  simp_rw [he]
  rw [integral_neg, hz, neg_zero]

-- Reindex the second integral before taking the difference. Both scalar
-- weights stay inside the derivative throughout this step.
private theorem read_positive (hU : IsOpen U) (hR : ∀ i, MemLp (R i) 2 (volume.restrict U))
    (hB : ∀ j, ContinuousOn (B j) U) (hC : ∀ j, ContinuousOn (C j) U)
    (ht : ContDiff ℝ ∞ t) (hK : HasCompactSupport t) (hs : tsupport t ⊆ U)
    (q : Q4) (c : Fin 4 → Fin 4 → E4 → ℝ) (hc : ∀ i j, ContDiff ℝ ∞ (c i j))
    (hz : (∑ i, ∑ j, ((∫ x in U, ⟪R i x, cov B C j (fun z => c i j z • t z • q) x⟫_ℝ) -
        ∫ x in U, ⟪R j x, cov B C i (fun z => c i j z • t z • q) x⟫_ℝ)) = 0) :
    (∑ i, ∑ j, ∫ x in U, cell B C (R i) q t false j (fun z => c i j z - c j i z) x) = 0 := by
  let G := fun i j (p : E4 → ℝ) =>
    ∫ x in U, ⟪R i x, cov B C j (fun z => p z • t z • q) x⟫_ℝ
  have hG (i j) (p : E4 → ℝ) (hp : ContDiff ℝ ∞ p) :
      (∫ x in U, cell B C (R i) q t false j p x) = G i j p :=
    integral_congr_ae (Filter.Eventually.of_forall (positive_cell B C (R i) q ht j hp))
  have hint (i j) (p : E4 → ℝ) (hp : ContDiff ℝ ∞ p) :
      Integrable (cell B C (R i) q t false j p) (volume.restrict U) :=
    (cell_int hU (hR i) hB hC ht hK hs q false j hp).integrableOn
  have he (i j) :
      (∫ x in U, cell B C (R i) q t false j (fun z => c i j z - c j i z) x) =
        G i j (c i j) - G i j (c j i) := by
    simp_rw [cell_sub B C (R i) q ht j (hc i j) (hc j i)]
    rw [integral_sub (hint i j _ (hc i j)) (hint i j _ (hc j i)),
      hG i j _ (hc i j), hG i j _ (hc j i)]
  change (∑ i, ∑ j, (G i j (c i j) - G j i (c i j))) = 0 at hz
  simp only [he, Finset.sum_sub_distrib]
  simp only [Finset.sum_sub_distrib] at hz
  rw [Finset.sum_comm (f := fun i j => G j i (c i j))] at hz
  exact hz

theorem read_scalar_test :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ (R B C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 ν) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
    ∀ (g c : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ i j, ContDiff ℝ ∞ (c i j)) →
    let d := fun (j : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → ℝ) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    ∀ (q : (Quaternion ℝ)) (t : (EuclideanSpace ℝ (Fin 4)) → ℝ), ContDiff ℝ ∞ t → HasCompactSupport t → tsupport t ⊆ U →
    let φ := fun x => t x • q
    let row := fun (δ : Bool) (P : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ) =>
      let F := fun x => ∑ i, ((∑ j, P j i x * ⟪R i x, L j x q⟫_ℝ) -
        (if δ then (∑ j, d j (P j i) x) * ⟪q, R i x⟫_ℝ else 0))
      Integrable (fun x => t x * F x) volume ∧
      (∀ j i, Integrable (fun x => d j (fun z => P j i z * t z) x * ⟪q, R i x⟫_ℝ) volume) ∧
      (∫ x, t x * F x) =
        -(∑ j, ∑ i, ∫ x, d j (fun z => P j i z * t z) x * ⟪q, R i x⟫_ℝ)
    (((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) →
      row true (fun j i x => -g i j x)) ∧
    ((∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c i j z • φ z) x⟫_ℝ ∂ν) = 0) →
      row false (fun j i x => c i j x - c j i x)) := by
  intro U hU R B C ν hR hB hC g c hg hc d L D q t ht hK hs φ row
  constructor
  · intro h
    exact read_row hU hR hB hC ht hK hs q true (fun j i x => -g i j x)
      (fun j i => (hg i j).neg) (read_divergence hU hR hB hC ht hK hs q g hg h)
  · intro h
    exact read_row hU hR hB hC ht hK hs q false (fun j i x => c i j x - c j i x)
      (fun j i => (hc i j).sub (hc j i)) (read_positive hU hR hB hC ht hK hs q c hc h)

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ (R B C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 ν) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
    ∀ (g c : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ i j, ContDiff ℝ ∞ (c i j)) →
    let d := fun (j : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → ℝ) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    ∀ (q : (Quaternion ℝ)) (t : (EuclideanSpace ℝ (Fin 4)) → ℝ), ContDiff ℝ ∞ t → HasCompactSupport t → tsupport t ⊆ U →
    let φ := fun x => t x • q
    let row := fun (δ : Bool) (P : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ) =>
      let F := fun x => ∑ i, ((∑ j, P j i x * ⟪R i x, L j x q⟫_ℝ) -
        (if δ then (∑ j, d j (P j i) x) * ⟪q, R i x⟫_ℝ else 0))
      Integrable (fun x => t x * F x) volume ∧
      (∀ j i, Integrable (fun x => d j (fun z => P j i z * t z) x * ⟪q, R i x⟫_ℝ) volume) ∧
      (∫ x, t x * F x) =
        -(∑ j, ∑ i, ∫ x, d j (fun z => P j i z * t z) x * ⟪q, R i x⟫_ℝ)
    (((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) →
      row true (fun j i x => -g i j x)) ∧
    ((∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c i j z • φ z) x⟫_ℝ ∂ν) = 0) →
      row false (fun j i x => c i j x - c j i x)) := read_scalar_test

end KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionTestReadsTheSignedPrincipalAndItsLowerTerm
