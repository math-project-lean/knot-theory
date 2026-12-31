import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CompactStokes
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Pi

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open scoped Matrix
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
set_option maxHeartbeats 23500000
set_option maxRecDepth 15400

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeCoordinatePiolaIdentityNeedsSmoothnessOnlyOnTheTestDomain

private abbrev Space3 := Fin 3 → ℝ

private def unit3 (j : Fin 3) : Space3 := Pi.single j 1

private def minorPair (a b : Fin 3 → Space3 → ℝ) (i j : Fin 3) (x : Space3) : ℝ :=
  a i x * b j x - a j x * b i x

private def column3 (a b : Fin 3 → Space3 → ℝ) : Fin 3 → Space3 → ℝ :=
  ![minorPair a b 1 2, minorPair a b 2 0, minorPair a b 0 1]

private theorem column3_local (a b : Fin 3 → Space3 → ℝ) (x : Space3)
    (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x) (hb : ∀ i, ContDiffAt ℝ ∞ (b i) x)
    (sa : ∀ i j, fderiv ℝ (a i) x (unit3 j) = fderiv ℝ (a j) x (unit3 i))
    (sb : ∀ i j, fderiv ℝ (b i) x (unit3 j) = fderiv ℝ (b j) x (unit3 i)) :
    (∀ i, ContDiffAt ℝ ∞ (column3 a b i) x) ∧
    (∑ i, fderiv ℝ (column3 a b i) x (unit3 i)) = 0 := by
  have hminor (i j : Fin 3) : ContDiffAt ℝ ∞ (minorPair a b i j) x :=
    ((ha i).mul (hb j)).sub ((ha j).mul (hb i))
  have da (i : Fin 3) := (ha i).differentiableAt (by simp)
  have db (i : Fin 3) := (hb i).differentiableAt (by simp)
  have hd (i j k : Fin 3) :
      fderiv ℝ (minorPair a b i j) x (unit3 k) =
        (a i x * fderiv ℝ (b j) x (unit3 k) + b j x * fderiv ℝ (a i) x (unit3 k)) -
        (a j x * fderiv ℝ (b i) x (unit3 k) + b i x * fderiv ℝ (a j) x (unit3 k)) := by
    change fderiv ℝ (a i * b j - a j * b i) x (unit3 k) = _
    rw [fderiv_sub ((da i).mul (db j)) ((da j).mul (db i)),
      fderiv_mul (da i) (db j), fderiv_mul (da j) (db i)]
    rfl
  constructor
  · intro i
    fin_cases i
    · exact hminor 1 2
    · exact hminor 2 0
    · exact hminor 0 1
  · rw [Fin.sum_univ_three]
    change fderiv ℝ (minorPair a b 1 2) x (unit3 0) +
      fderiv ℝ (minorPair a b 2 0) x (unit3 1) +
      fderiv ℝ (minorPair a b 0 1) x (unit3 2) = 0
    rw [hd, hd, hd, sa 2 1, sa 2 0, sa 1 0, sb 2 1, sb 2 0, sb 1 0]
    ring

private theorem integrate_column3 (W : Set Space3) (hW : IsOpen W)
    (H : Space3 → ℝ) (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hs : tsupport H ⊆ W) (u : Fin 3 → Space3 → ℝ)
    (hu : ∀ x ∈ W, (∀ i, ContDiffAt ℝ ∞ (u i) x) ∧
      (∑ i, fderiv ℝ (u i) x (unit3 i)) = 0) :
    let G := fun x => ∑ i, fderiv ℝ H x (unit3 i) * u i x
    IntegrableOn G W ∧ (∫ x in W, G x) = 0 := by
  intro G
  let A := fun i x => H x * u i x
  have hA (i : Fin 3) : ContDiff ℝ ∞ (A i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ W
    · exact hH.contDiffAt.mul ((hu x hx).1 i)
    · have hz : x ∉ tsupport (A i) := fun h => hx (hs (tsupport_mul_subset_left
        (f := H) (g := u i) h))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hz)
  have hAc (i : Fin 3) : HasCompactSupport (A i) := hc.mul_right (f' := u i)
  let B := fun i x => fderiv ℝ (A i) x (unit3 i)
  have hB (i : Fin 3) : Integrable (B i) :=
    compactDirectionalDerivative_integrable (hA i) (hAc i) (unit3 i)
  have hBzero (i : Fin 3) : (∫ x in W, B i x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_compactDirectionalDerivative_eq_zero (hA i) (hAc i) (unit3 i)
    · intro x hx
      have hz : x ∉ tsupport (A i) := fun h => hx (hs (tsupport_mul_subset_left
        (f := H) (g := u i) h))
      unfold B
      rw [fderiv_of_notMem_tsupport ℝ hz]
      rfl
  have he : EqOn (fun x => ∑ i, B i x) G W := by
    intro x hx
    have hp (i : Fin 3) : B i x =
        H x * fderiv ℝ (u i) x (unit3 i) + u i x * fderiv ℝ H x (unit3 i) := by
      unfold B A
      rw [fderiv_fun_mul (hH.differentiable (by simp) x)
        (((hu x hx).1 i).differentiableAt (by simp))]
      rfl
    change (∑ i, B i x) = ∑ i, fderiv ℝ H x (unit3 i) * u i x
    simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, (hu x hx).2, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (B i) (volume.restrict W) :=
    (hB i).integrableOn
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ hi) he hW.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hW.measurableSet he, integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun i _ => hBzero i

private def row3 (F : Space3 → Space3) (i j : Fin 3) (y : Space3) : ℝ :=
  fderiv ℝ F y (unit3 j) i

private theorem row3_local (F : Space3 → Space3) (x : Space3)
    (hf : ContDiffAt ℝ ∞ F x) (i : Fin 3) :
    (∀ j, ContDiffAt ℝ ∞ (row3 F i j) x) ∧
    ∀ j k, fderiv ℝ (row3 F i j) x (unit3 k) = fderiv ℝ (row3 F i k) x (unit3 j) := by
  have hdf := hf.fderiv_right (m := ∞) (by simp)
  have hv (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ F y (unit3 j)) x :=
    hdf.clm_apply contDiffAt_const
  have hd (j k : Fin 3) : fderiv ℝ (row3 F i j) x (unit3 k) =
      fderiv ℝ (fderiv ℝ F) x (unit3 k) (unit3 j) i := by
    unfold row3
    rw [fderiv_apply ((hv j).differentiableAt (by simp)) i,
      fderiv_clm_apply (hdf.differentiableAt (by simp))
        (differentiableAt_const (unit3 j))]
    simp
  refine ⟨fun j => contDiffAt_pi.mp (hv j) i, ?_⟩
  intro j k
  rw [hd, hd, (hf.isSymmSndFDerivAt (by simp)).eq (unit3 k) (unit3 j)]

theorem the_actual_three_coordinate_adjugate_has_zero_weak_divergence_against_every_compact_test_inside_the_true_smooth_locus :
  let E := Fin 3 → ℝ
    ∀ (W : Set E) (F : E → E), IsOpen W → ContDiffOn ℝ ∞ F W →
    let e : Fin 3 → E := fun j => Pi.single j 1
    let D := fun x => Matrix.of fun (i j : Fin 3) => fderiv ℝ F x (e j) i
    (∀ x, (D x).det = (fderiv ℝ F x).det) ∧
    ∀ (H : E → ℝ), ContDiff ℝ ∞ H → HasCompactSupport H → tsupport H ⊆ W →
      ∀ v : E,
      let g := fun x => ∑ j, fderiv ℝ H x (e j) * ((D x).adjugate.mulVec v) j
      IntegrableOn g W ∧ (∫ x in W, g x) = 0 := by
  intro E W F hW hF e D
  constructor
  · intro x
    exact LinearMap.det_toMatrix' (fderiv ℝ F x).toLinearMap
  intro H hH hc hs v g
  let col := fun (i j : Fin 3) (x : E) => (D x).adjugate j i
  let p : Fin 3 → Fin 3 := ![1, 2, 0]
  let q : Fin 3 → Fin 3 := ![2, 0, 1]
  have hcol (i : Fin 3) : col i = column3 (row3 F (p i)) (row3 F (q i)) := by
    funext j x
    fin_cases i <;> fin_cases j <;>
      simp [col, Matrix.adjugate_fin_three, D, column3, minorPair, row3, p, q, e, unit3] <;> ring
  let G := fun (i : Fin 3) (x : E) => ∑ j, fderiv ℝ H x (e j) * col i j x
  have hG (i : Fin 3) : IntegrableOn (G i) W ∧ (∫ x in W, G i x) = 0 := by
    apply integrate_column3 W hW H hH hc hs (col i)
    intro x hx
    have hf := hF.contDiffAt (hW.mem_nhds hx)
    obtain ⟨ha, sa⟩ := row3_local F x hf (p i)
    obtain ⟨hb, sb⟩ := row3_local F x hf (q i)
    rw [hcol]
    exact column3_local _ _ x ha hb sa sb
  let T := fun (i : Fin 3) (x : E) => G i x * v i
  have ht (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (T i) (volume.restrict W) :=
    Integrable.mul_const (hG i).1 (v i)
  have he : g = fun x => ∑ i, T i x := by
    funext x
    simp only [g, Matrix.mulVec, dotProduct, T, G, col, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]
  rw [he]
  refine ⟨integrable_finsetSum _ ht, ?_⟩
  rw [integral_finsetSum _ ht]
  apply Finset.sum_eq_zero
  intro i _
  unfold T
  rw [integral_mul_const, (hG i).2, zero_mul]

end KnotHolonomy.ProofExecution20261113.OriginalThreeCoordinatePiolaIdentityNeedsSmoothnessOnlyOnTheTestDomain
