import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakCurlDivKillsItsActualLaplacianTests

def ExpectedWholeB2407 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (φ : E → ℝ) (z : E) => fderiv ℝ φ z (basis i)
  ∀ (O : Set E), IsOpen O → IsCompact (closure O) →
    let ν := (volume : Measure E).restrict O
    ∀ u : Lp E 2 ν,
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        (∀ i j : Fin 3, (∫ z, (u z j * D i φ z - u z i * D j φ z) ∂ν) = 0) ∧
        (∫ z, ∑ i : Fin 3, u z i * D i φ z ∂ν) = 0) →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ j : Fin 3, (∫ z, u z j * (∑ i : Fin 3, D i (D i φ) z) ∂ν) = 0) ∧
      ∀ κ : E → ℝ, ContDiff ℝ ∞ κ → HasCompactSupport κ →
        ∀ x : E, tsupport (fun y => κ (x - y)) ⊆ O →
          (∀ i j : Fin 3,
            (∫ y, (u y j * D i κ (x - y) - u y i * D j κ (x - y)) ∂ν) = 0) ∧
          ((∫ y, ∑ i : Fin 3, u y i * D i κ (x - y) ∂ν) = 0) ∧
          ∀ j : Fin 3,
            (∫ y, u y j * (∑ i : Fin 3, D i (D i κ) (x - y)) ∂ν) = 0

set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev directional (i : Fin 3) (φ : E3 → ℝ) (z : E3) := fderiv ℝ φ z (basis3 i)

private theorem partial_smooth {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (directional i φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partial_twice {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) (z : E3) :
    directional i (directional j φ) z = fderiv ℝ (fderiv ℝ φ) z (basis3 i) (basis3 j) := by
  let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis3 j)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have h := (ev.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h (basis3 i)

private theorem partial_comm {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) (z : E3) :
    directional i (directional j φ) z = directional j (directional i φ) z := by
  rw [partial_twice hφ, partial_twice hφ]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem test_pair_integrable {ν : Measure E3} [IsFiniteMeasure ν] (u : Lp E3 2 ν)
    (j : Fin 3) {ψ : E3 → ℝ} (hψ : Continuous ψ) (hψK : HasCompactSupport ψ) :
    Integrable (fun z => u z j * ψ z) ν := by
  have hu : MemLp (fun z => u z j) 2 ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp u
  obtain ⟨B, hB⟩ := hψK.exists_bound_of_continuous hψ
  exact (hu.integrable (by norm_num)).mul_bdd hψ.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)

private theorem reflect_compact {κ : E3 → ℝ} (hκ : HasCompactSupport κ) (x : E3) :
    HasCompactSupport (fun y => κ (x - y)) := by
  have hc : Continuous (fun y : E3 => x - y) := continuous_const.sub continuous_id
  have hK : IsCompact ((fun y : E3 => x - y) '' tsupport κ) := IsCompact.image hκ hc
  apply HasCompactSupport.intro hK
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact hy ⟨x - y, h, sub_sub_cancel x y⟩

private theorem partial_reflect {κ : E3 → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (x y : E3) (i : Fin 3) : directional i (fun z => κ (x - z)) y = -directional i κ (x - y) := by
  have harg : DifferentiableAt ℝ (fun z : E3 => x - z) y :=
    (contDiff_const.sub contDiff_id : ContDiff ℝ ∞ (fun z : E3 => x - z)).differentiable (by simp) y
  change fderiv ℝ (κ ∘ fun z : E3 => x - z) y (basis3 i) =
    -fderiv ℝ κ (x - y) (basis3 i)
  rw [fderiv_comp y (hκ.differentiable (by simp) (x - y)) harg, fderiv_const_sub]
  change (fderiv ℝ κ (x - y) ∘L (-fderiv ℝ id y)) (basis3 i) = _
  rw [fderiv_id, ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

private theorem partial_reflect_twice {κ : E3 → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (x y : E3) (i j : Fin 3) :
    directional i (directional j (fun z => κ (x - z))) y = directional i (directional j κ) (x - y) := by
  have hFirst : directional j (fun z => κ (x - z)) = fun z => -directional j κ (x - z) :=
    funext fun z => partial_reflect hκ x z j
  rw [hFirst]
  change fderiv ℝ (fun z => -directional j κ (x - z)) y (basis3 i) = _
  rw [fderiv_fun_neg, _root_.neg_apply]
  change -(directional i (fun z => directional j κ (x - z)) y) = _
  rw [partial_reflect (partial_smooth hκ j), neg_neg]

set_option maxHeartbeats 3500000 in
theorem spatial_weak_curl_div_kills_its_actual_laplacian_tests :
    ExpectedWholeB2407 := by
  intro O _hO hCO ν u hWeak
  let E := E3
  let basis := basis3
  let D := directional
  have hνFinite : (volume : Measure E) O < (∞ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hCO.measure_lt_top
  let instν : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hνFinite.ne
  have hHarmonic (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ)
      (hφO : tsupport φ ⊆ O) (j : Fin 3) :
      (∫ z, u z j * (∑ i : Fin 3, D i (D i φ) z) ∂ν) = 0 := by
    have hSmooth (i : Fin 3) : ContDiff ℝ ∞ (D i φ) := partial_smooth hφ i
    have hCompact (i : Fin 3) : HasCompactSupport (D i φ) := hφK.fderiv_apply ℝ (basis i)
    have hSupport (i : Fin 3) : tsupport (D i φ) ⊆ O :=
      (tsupport_fderiv_apply_subset ℝ (basis i)).trans hφO
    have hInt (a i k : Fin 3) : Integrable (fun z => u z a * D i (D k φ) z) ν :=
      test_pair_integrable u a (partial_smooth (hSmooth k) i).continuous
        ((hCompact k).fderiv_apply ℝ (basis i))
    have hCurl (i : Fin 3) :
        (∫ z, u z j * D i (D i φ) z ∂ν) = ∫ z, u z i * D j (D i φ) z ∂ν := by
      have h := (hWeak (D i φ) (hSmooth i) (hCompact i) (hSupport i)).1 i j
      rw [integral_sub (hInt j i i) (hInt i j i)] at h
      exact sub_eq_zero.mp h
    calc
      _ = ∑ i : Fin 3, ∫ z, u z j * D i (D i φ) z ∂ν := by
        simp only [Finset.mul_sum]
        exact integral_finsetSum _ (fun i _ => hInt j i i)
      _ = ∑ i : Fin 3, ∫ z, u z i * D j (D i φ) z ∂ν :=
        Finset.sum_congr rfl (fun i _ => hCurl i)
      _ = ∑ i : Fin 3, ∫ z, u z i * D i (D j φ) z ∂ν := by
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => congrArg (u z i * ·) (partial_comm hφ j i z))
      _ = ∫ z, ∑ i : Fin 3, u z i * D i (D j φ) z ∂ν :=
        (integral_finsetSum _ (fun i _ => hInt i i j)).symm
      _ = 0 := (hWeak (D j φ) (hSmooth j) (hCompact j) (hSupport j)).2
  refine ⟨hHarmonic, ?_⟩
  intro κ hκ hκK x hκO
  let ψ := fun y : E => κ (x - y)
  have hψ : ContDiff ℝ ∞ ψ := hκ.comp (contDiff_const.sub contDiff_id)
  have hψK : HasCompactSupport ψ := reflect_compact hκK x
  have hFirst (i : Fin 3) (y : E) : D i ψ y = -D i κ (x - y) :=
    partial_reflect hκ x y i
  have hSecond (i : Fin 3) (y : E) : D i (D i ψ) y = D i (D i κ) (x - y) :=
    partial_reflect_twice hκ x y i i
  obtain ⟨hCurl, hDiv⟩ := hWeak ψ hψ hψK hκO
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hSign : (∫ y, u y j * D i ψ y - u y i * D j ψ y ∂ν) =
        -(∫ y, u y j * D i κ (x - y) - u y i * D j κ (x - y) ∂ν) := by
      rw [← integral_neg]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro y
      change u y j * D i ψ y - u y i * D j ψ y =
        -(u y j * D i κ (x - y) - u y i * D j κ (x - y))
      rw [hFirst i y, hFirst j y]
      ring
    exact neg_eq_zero.mp (hSign.symm.trans (hCurl i j))
  · have hSign : (∫ y, ∑ i : Fin 3, u y i * D i ψ y ∂ν) =
        -(∫ y, ∑ i : Fin 3, u y i * D i κ (x - y) ∂ν) := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        simp only [hFirst, mul_neg, Finset.sum_neg_distrib])
    exact neg_eq_zero.mp (hSign.symm.trans hDiv)
  · intro j
    simpa only [hSecond] using hHarmonic ψ hψ hψK hκO j

end KnotHolonomy.ProofExecution20261113.SpatialWeakCurlDivKillsItsActualLaplacianTests
