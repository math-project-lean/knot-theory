import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace
open scoped BoundedContinuousFunction NNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracDifferentiatedEquation

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B391:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F :=
  fderiv ℝ f x (basis i)

private theorem direction_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (direction i f) :=
  (ContinuousLinearMap.apply ℝ F (basis i)).contDiff.comp (h.fderiv_right (by simp))

private theorem direction_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (h : HasCompactSupport f) : HasCompactSupport (direction i f) :=
  HasCompactSupport.fderiv_apply ℝ h (basis i)

private theorem direction_commute (f : E4 → Coordinates) (hf : ContDiff ℝ ∞ f)
    (i j : Fin 4) (x : E4) :
    direction j (direction i f) x = direction i (direction j f) x := by
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hEval (k l : Fin 4) :
      direction l (direction k f) x = fderiv ℝ (fderiv ℝ f) x (basis l) (basis k) := by
    let eval := ContinuousLinearMap.apply ℝ Coordinates (basis k)
    have hChain := eval.hasFDerivAt.comp x (hD x).hasFDerivAt
    exact congrArg (fun L : E4 →L[ℝ] Coordinates => L (basis l)) hChain.fderiv
  have hSymm : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hEval i j, hEval j i]
  exact hSymm.eq (basis j) (basis i)

private theorem direction_add (k : Fin 4) {v w : E4 → Coordinates}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : E4) :
    direction k (fun y => v y + w y) x = direction k v x + direction k w x := by
  change fderiv ℝ (fun y => v y + w y) x (basis k) = _
  rw [fderiv_fun_add (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)]
  rfl

private def adjointReal : Operator →L[ℝ] (Coordinates →L[ℝ] Coordinates) :=
  (ContinuousLinearMap.restrictScalarsL ℂ Coordinates Coordinates ℝ ℝ).comp
    (starL' ℝ : Operator ≃L[ℝ] Operator).toContinuousLinearMap

private abbrev adjointApply (T : E4 → Operator) (φ : E4 → Coordinates) (x : E4) : Coordinates :=
  (T x).adjoint (φ x)

private theorem adjoint_apply_smooth {T : E4 → Operator} {φ : E4 → Coordinates}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (adjointApply T φ) :=
  (adjointReal.contDiff.comp hT).clm_apply hφ

private theorem adjoint_apply_support (T : E4 → Operator) (φ : E4 → Coordinates) :
    tsupport (adjointApply T φ) ⊆ tsupport φ := by
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro x hx
  by_contra hNot
  exact hx (by
    change (T x).adjoint (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hNot, map_zero])

private theorem adjoint_apply_compact (T : E4 → Operator) {φ : E4 → Coordinates}
    (hφ : HasCompactSupport φ) : HasCompactSupport (adjointApply T φ) :=
  hφ.of_isClosed_subset (isClosed_tsupport _) (adjoint_apply_support T φ)

private theorem adjoint_apply_direction (k : Fin 4) {T : E4 → Operator} {φ : E4 → Coordinates}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    direction k (adjointApply T φ) x =
      adjointApply (direction k T) φ x + adjointApply T (direction k φ) x := by
  have hLine :
      HasFDerivAt (fun y => adjointReal (T y)) (adjointReal.comp (fderiv ℝ T x)) x :=
    adjointReal.hasFDerivAt.comp x (hT.differentiable (by simp) x).hasFDerivAt
  have hProduct := hLine.clm_apply (hφ.differentiable (by simp) x).hasFDerivAt
  have hRead := congrArg (fun L : E4 →L[ℝ] Coordinates => L (basis k)) hProduct.fderiv
  change direction k (adjointApply T φ) x =
    adjointApply T (direction k φ) x + adjointApply (direction k T) φ x at hRead
  exact hRead.trans (add_comm _ _)

private abbrev adjointTest (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (φ : E4 → Coordinates) (x : E4) : Coordinates :=
  -(∑ j : Fin 4, direction j (adjointApply (A j) φ) x) + adjointApply B φ x

private theorem adjoint_test_smooth_compact
    (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hB : ContDiff ℝ ∞ B)
    (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    ContDiff ℝ ∞ (adjointTest A B φ) ∧ HasCompactSupport (adjointTest A B φ) := by
  have hD (j : Fin 4) : ContDiff ℝ ∞ (direction j (adjointApply (A j) φ)) :=
    direction_smooth j (adjoint_apply_smooth (hA j) hφ)
  have hSum : ContDiff ℝ ∞ (fun x : E4 => ∑ j : Fin 4, direction j (adjointApply (A j) φ) x) :=
    ContDiff.sum (fun j _ => hD j)
  refine ⟨hSum.neg.add (adjoint_apply_smooth hB hφ), ?_⟩
  apply hφC.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro x hx
  by_contra hx'
  have hBase : adjointApply B φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx' (adjoint_apply_support B φ h))
  have hTerm (i : Fin 4) : direction i (adjointApply (A i) φ) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx' (adjoint_apply_support (A i) φ ((tsupport_fderiv_apply_subset ℝ (basis i)) h))
  exact hx (by simp only [adjointTest, hBase, hTerm, Finset.sum_const_zero, neg_zero, add_zero])

private theorem adjoint_test_direction
    (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hB : ContDiff ℝ ∞ B)
    (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ) (k : Fin 4) (x : E4) :
    direction k (adjointTest A B φ) x =
      adjointTest A B (direction k φ) x +
        adjointTest (fun j => direction k (A j)) (direction k B) φ x := by
  let a (j : Fin 4) := direction j (adjointApply (A j) φ)
  let s (y : E4) := ∑ j : Fin 4, a j y
  have hAterm (j : Fin 4) : ContDiff ℝ ∞ (a j) :=
    direction_smooth j (adjoint_apply_smooth (hA j) hφ)
  have hSum : ContDiff ℝ ∞ s := ContDiff.sum (fun j _ => hAterm j)
  have hOuter : direction k (adjointTest A B φ) x =
      -(∑ j : Fin 4, direction k (a j) x) + direction k (adjointApply B φ) x := by
    change direction k (fun y => -s y + adjointApply B φ y) x = _
    rw [direction_add k hSum.neg (adjoint_apply_smooth hB hφ)]
    have hDSum : fderiv ℝ s x = ∑ j : Fin 4, fderiv ℝ (a j) x :=
      fderiv_fun_sum (fun j _ => (hAterm j).differentiable (by simp) x)
    simp only [direction, fderiv_fun_neg, hDSum, _root_.neg_apply,
      _root_.sum_apply]
  have hTerm (j : Fin 4) : direction k (a j) x =
      direction j (adjointApply (A j) (direction k φ)) x +
        direction j (adjointApply (direction k (A j)) φ) x := by
    change direction k (direction j (adjointApply (A j) φ)) x = _
    rw [direction_commute _ (adjoint_apply_smooth (hA j) hφ)]
    have hProd : direction k (adjointApply (A j) φ) =
        fun y => adjointApply (direction k (A j)) φ y + adjointApply (A j) (direction k φ) y :=
      funext (adjoint_apply_direction k (hA j) hφ)
    rw [hProd, direction_add j (adjoint_apply_smooth (direction_smooth k (hA j)) hφ)
      (adjoint_apply_smooth (hA j) (direction_smooth k hφ)), add_comm]
  rw [hOuter, adjoint_apply_direction k hB hφ]
  simp only [hTerm, Finset.sum_add_distrib, adjointTest]
  abel

run_cmd recordBoundary "ADJOINT_DIRECTION_AND_SMOOTH_COMPACT_TESTS_END"

private theorem compact_coefficient_memLp {a : E4 → Operator} (ha : ContDiff ℝ ∞ a)
    (haC : HasCompactSupport a) {u : E4 → Coordinates} (hu : MemLp u 2 volume4) :
    MemLp (fun x : E4 => a x (u x)) 2 volume4 := by
  obtain ⟨M, hM⟩ := haC.exists_bound_of_continuous ha.continuous
  have hApply : Continuous (fun p : Operator × Coordinates => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hMeas : AEStronglyMeasurable (fun x : E4 => a x (u x)) volume4 :=
    hApply.comp_aestronglyMeasurable
      (ha.continuous.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  apply hu.of_le_mul (c := M) hMeas
  exact Eventually.of_forall fun x =>
    ((a x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

private theorem inner_integrable {v u : E4 → Coordinates} (hv : MemLp v 2 volume4)
    (hu : MemLp u 2 volume4) :
    Integrable (fun x : E4 => inner ℂ (v x) (u x)) volume4 := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hv.toLp v) (hu.toLp u)).congr
  filter_upwards [hv.coeFn_toLp, hu.coeFn_toLp] with x hx hy
  change inner ℂ ((hv.toLp v) x) ((hu.toLp u) x) = _
  rw [hx, hy]

private abbrev WeakDerivative (j : Fin 4) (u v : E4 → Coordinates) : Prop :=
  ∀ φ : E4 → Coordinates, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => inner ℂ (φ x) (v x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (direction j φ x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (φ x) (v x) ∂volume4) =
      -(∫ x : E4, inner ℂ (direction j φ x) (u x) ∂volume4)

private theorem integrated_commutator
    (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (u : E4 → Coordinates) (g : Fin 4 → E4 → Coordinates)
    (hWeak : ∀ j, WeakDerivative j u (g j))
    (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hBInt : Integrable (fun x : E4 => inner ℂ (φ x) (B x (u x))) volume4) :
    (∫ x : E4, inner ℂ (adjointTest A B φ x) (u x) ∂volume4) =
      (∫ x : E4, inner ℂ (φ x) (∑ j : Fin 4, A j x (g j x)) ∂volume4) +
        ∫ x : E4, inner ℂ (φ x) (B x (u x)) ∂volume4 := by
  let a (j : Fin 4) (x : E4) := inner ℂ (direction j (adjointApply (A j) φ) x) (u x)
  let b (j : Fin 4) (x : E4) := inner ℂ (φ x) (A j x (g j x))
  have hTest (j : Fin 4) := hWeak j (adjointApply (A j) φ)
    (adjoint_apply_smooth (hA j) hφ) (adjoint_apply_compact (A j) hφC)
  have hPart (j : Fin 4) :
      (∫ x : E4, b j x ∂volume4) = -(∫ x : E4, a j x ∂volume4) := by
    calc
      _ = ∫ x : E4, inner ℂ (adjointApply (A j) φ x) (g j x) ∂volume4 :=
        integral_congr_ae (Eventually.of_forall fun x =>
          ((A j x).adjoint_inner_left (g j x) (φ x)).symm)
      _ = _ := (hTest j).2.2
  have hLeft (j : Fin 4) : Integrable (a j) volume4 := (hTest j).2.1
  have hRight (j : Fin 4) : Integrable (b j) volume4 :=
    (hTest j).1.congr (Eventually.of_forall fun x =>
      (A j x).adjoint_inner_left (g j x) (φ x))
  have hIntNeg : Integrable (fun x : E4 => -(∑ j : Fin 4, a j x)) volume4 := by
    exact (integrable_finsetSum Finset.univ (fun j _ => hLeft j)).neg
  have hSum :
      (∫ x : E4, -(∑ j : Fin 4, a j x) ∂volume4) =
        ∫ x : E4, inner ℂ (φ x) (∑ j : Fin 4, A j x (g j x)) ∂volume4 := by
    calc
      _ = -(∑ j : Fin 4, ∫ x : E4, a j x ∂volume4) := by
        rw [integral_neg, integral_finsetSum Finset.univ (fun j _ => hLeft j)]
      _ = ∑ j : Fin 4, ∫ x : E4, b j x ∂volume4 := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun j _ => (hPart j).symm)
      _ = ∫ x : E4, ∑ j : Fin 4, b j x ∂volume4 :=
        (integral_finsetSum Finset.univ (fun j _ => hRight j)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => by simp only [b, inner_sum])
  calc
    _ = ∫ x : E4, (-(∑ j : Fin 4, a j x)) + inner ℂ (φ x) (B x (u x)) ∂volume4 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [adjointTest, a, inner_add_left, inner_neg_left, sum_inner, adjointApply,
          ContinuousLinearMap.adjoint_inner_left]
    _ = (∫ x : E4, -(∑ j : Fin 4, a j x) ∂volume4) +
        ∫ x : E4, inner ℂ (φ x) (B x (u x)) ∂volume4 :=
      integral_add hIntNeg hBInt
    _ = _ := by rw [hSum]

run_cmd recordBoundary "COMPACT_COEFFICIENT_L2_AND_ACTUAL_WEAK_COMMUTATOR_END"

theorem original_four_coordinate_weak_dirac_directional_commutator :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let F := C →L[ℂ] C;
  let μ : Measure E4 := volume;
  let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
  let dF := fun (A : E4 → F) (i : Fin 4) (x : E4) => fderiv ℝ A x (basis i);
  let WD := fun (i : Fin 4) (u v : E4 → C) =>
    ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
  let adj := fun (A : Fin 4 → E4 → F) (B : E4 → F) (φ : E4 → C) (x : E4) =>
    -(∑ i : Fin 4, d (fun y : E4 => (A i y).adjoint (φ y)) i x) + (B x).adjoint (φ x);
  let Eqn := fun (A : Fin 4 → E4 → F) (B : E4 → F) (u f : E4 → C) =>
    ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => inner ℂ (φ x) (f x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (adj A B φ x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (f x) ∂μ) =
        ∫ x : E4, inner ℂ (adj A B φ x) (u x) ∂μ;
  ∀ (A : Fin 4 → E4 → F) (B : E4 → F),
    (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    ContDiff ℝ ∞ B → HasCompactSupport B →
    ∀ (u f : E4 → C) (g h : Fin 4 → E4 → C),
      MemLp u 2 μ → MemLp f 2 μ →
      (∀ i, MemLp (g i) 2 μ ∧ MemLp (h i) 2 μ) →
      (∀ i, WD i u (g i) ∧ WD i f (h i)) →
      Eqn A B u f →
      ∀ k : Fin 4,
        let fₖ := fun x : E4 => h k x -
          (∑ j : Fin 4, dF (A j) k x (g j x)) - dF B k x (u x);
        MemLp fₖ 2 μ ∧ Eqn A B (g k) fₖ ∧
        (∀ K : Set E4, Function.support u ⊆ K → Function.support (h k) ⊆ K →
          (∀ j, Function.support (g j) ⊆ K) → Function.support fₖ ⊆ K) := by
  intro C F μ d dF WD adj Eqn A B hA hB hBC u f g h hu hf hgh hWeak hEq k fₖ
  let Aₖ (j : Fin 4) := direction k (A j)
  let Bₖ := direction k B
  let z (x : E4) := ∑ j : Fin 4, Aₖ j x (g j x)
  let b (x : E4) := Bₖ x (u x)
  have hAₖ (j : Fin 4) : ContDiff ℝ ∞ (Aₖ j) := direction_smooth k (hA j).1
  have hBₖ : ContDiff ℝ ∞ Bₖ := direction_smooth k hB
  have hz : MemLp z 2 volume4 := by
    exact memLp_finsetSum Finset.univ (fun j _ =>
      compact_coefficient_memLp (hAₖ j) (direction_compact k (hA j).2) (hgh j).1)
  have hb : MemLp b 2 volume4 := compact_coefficient_memLp hBₖ (direction_compact k hBC) hu
  have hfₖ : MemLp fₖ 2 volume4 := ((hgh k).2.sub hz).sub hb
  refine ⟨hfₖ, ?_, ?_⟩
  · intro φ hφ hφC
    let a := adjointTest A B φ
    let a₁ := adjointTest A B (direction k φ)
    let a₂ := adjointTest Aₖ Bₖ φ
    have ha := adjoint_test_smooth_compact A B (fun j => (hA j).1) hB φ hφ hφC
    have ha₂ := adjoint_test_smooth_compact Aₖ Bₖ hAₖ hBₖ φ hφ hφC
    have hφLp : MemLp φ 2 volume4 := hφ.continuous.memLp_of_hasCompactSupport hφC
    have haLp : MemLp a 2 volume4 := ha.1.continuous.memLp_of_hasCompactSupport ha.2
    have ha₂Lp : MemLp a₂ 2 volume4 := ha₂.1.continuous.memLp_of_hasCompactSupport ha₂.2
    have hIntZ := inner_integrable hφLp hz
    have hIntB := inner_integrable hφLp hb
    have hIntH := inner_integrable hφLp (hgh k).2
    have hTestEq := hEq (direction k φ) (direction_smooth k hφ) (direction_compact k hφC)
    have hWDf := (hWeak k).2 φ hφ hφC
    have hWDu := (hWeak k).1 a ha.1 ha.2
    have hIntA₁ : Integrable (fun x : E4 => inner ℂ (a₁ x) (u x)) volume4 := hTestEq.2.1
    have hIntA₂ := inner_integrable ha₂Lp hu
    have hSplit :
        (∫ x : E4, inner ℂ (direction k a x) (u x) ∂volume4) =
          (∫ x : E4, inner ℂ (a₁ x) (u x) ∂volume4) +
            ∫ x : E4, inner ℂ (a₂ x) (u x) ∂volume4 := by
      calc
        _ = ∫ x : E4, inner ℂ (a₁ x) (u x) + inner ℂ (a₂ x) (u x) ∂volume4 := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            change inner ℂ (direction k (adjointTest A B φ) x) (u x) = _
            rw [adjoint_test_direction A B (fun j => (hA j).1) hB φ hφ k x, inner_add_left]
        _ = _ := integral_add hIntA₁ hIntA₂
    have hCorr :
        (∫ x : E4, inner ℂ (a₂ x) (u x) ∂volume4) =
          (∫ x : E4, inner ℂ (φ x) (z x) ∂volume4) +
            ∫ x : E4, inner ℂ (φ x) (b x) ∂volume4 :=
      integrated_commutator Aₖ Bₖ hAₖ u g (fun j => (hWeak j).1) φ hφ hφC hIntB
    refine ⟨inner_integrable hφLp hfₖ, inner_integrable haLp (hgh k).1, ?_⟩
    change (∫ x : E4, inner ℂ (φ x) (fₖ x) ∂volume4) =
      ∫ x : E4, inner ℂ (a x) (g k x) ∂volume4
    calc
      _ = (∫ x : E4, inner ℂ (φ x) (h k x) ∂volume4) -
          (∫ x : E4, inner ℂ (φ x) (z x) ∂volume4) -
            ∫ x : E4, inner ℂ (φ x) (b x) ∂volume4 := by
        calc
          _ = ∫ x : E4, inner ℂ (φ x) (h k x) - inner ℂ (φ x) (z x) -
              inner ℂ (φ x) (b x) ∂volume4 :=
            integral_congr_ae (Eventually.of_forall fun x => by
              change inner ℂ (φ x) (h k x - z x - b x) = _
              simp only [inner_sub_right])
          _ = _ := by
            have hDiff : Integrable (fun x : E4 => inner ℂ (φ x) (h k x) -
                inner ℂ (φ x) (z x)) volume4 := hIntH.sub hIntZ
            rw [integral_sub hDiff hIntB, integral_sub hIntH hIntZ]
      _ = -(∫ x : E4, inner ℂ (direction k φ x) (f x) ∂volume4) -
          (∫ x : E4, inner ℂ (a₂ x) (u x) ∂volume4) := by
        have hFD :
            (∫ x : E4, inner ℂ (φ x) (h k x) ∂volume4) =
              -(∫ x : E4, inner ℂ (direction k φ x) (f x) ∂volume4) := hWDf.2.2
        rw [hFD, hCorr]
        abel
      _ = -((∫ x : E4, inner ℂ (a₁ x) (u x) ∂volume4) +
          ∫ x : E4, inner ℂ (a₂ x) (u x) ∂volume4) := by
        have hE :
            (∫ x : E4, inner ℂ (direction k φ x) (f x) ∂volume4) =
              ∫ x : E4, inner ℂ (a₁ x) (u x) ∂volume4 := hTestEq.2.2
        rw [hE]
        abel
      _ = -(∫ x : E4, inner ℂ (direction k a x) (u x) ∂volume4) :=
        congrArg Neg.neg hSplit.symm
      _ = _ := hWDu.2.2.symm
  · intro K huK hhK hgK x hx
    by_contra hxK
    have hux : u x = 0 := Function.notMem_support.mp (fun hx' => hxK (huK hx'))
    have hhx : h k x = 0 := Function.notMem_support.mp (fun hx' => hxK (hhK hx'))
    have hgx (j : Fin 4) : g j x = 0 := Function.notMem_support.mp (fun hx' => hxK (hgK j hx'))
    exact hx (by simp only [fₖ, hhx, hgx, hux, map_zero, Finset.sum_const_zero, sub_zero])

run_cmd recordBoundary "EXACT_DIFFERENTIATED_WEAK_DIRAC_EQUATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracDifferentiatedEquation
