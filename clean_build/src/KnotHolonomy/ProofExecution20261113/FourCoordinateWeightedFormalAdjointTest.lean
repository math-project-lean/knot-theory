import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateDiracFormalAdjoint
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedFormalAdjointTest

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B332:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7bae7c484303_B332_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B332" then
    IO.FS.withFile "B332_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev μ : Measure E4 := volume

private abbrev direction (i : Fin 4) (f : E4 → Coordinates) (x : E4) : Coordinates :=
  fderiv ℝ f x (basis i)

private abbrev localOperator (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (f : E4 → Coordinates) (x : E4) : Coordinates :=
  (∑ i : Fin 4, A i x (direction i f x)) + B x (f x)

private abbrev adjointApply (T : E4 → Operator) (φ : E4 → Coordinates) (x : E4) :
    Coordinates :=
  (T x).adjoint (φ x)

private abbrev formalAdjoint (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (φ : E4 → Coordinates) (x : E4) : Coordinates :=
  -(∑ i : Fin 4, direction i (adjointApply (A i) φ) x) + adjointApply B φ x

private theorem support_subset_of_vanishing {F : Type*} [Zero F]
    {g : E4 → F} {K : Set E4} (hK : IsClosed K) (hZero : ∀ x ∉ K, g x = 0) :
    tsupport g ⊆ K :=
  closure_minimal (by
    intro x hx
    by_contra hm
    exact hx (hZero x hm)) hK

private theorem direction_zero (i : Fin 4) {f : E4 → Coordinates} {x : E4}
    (hx : x ∉ tsupport f) : direction i f x = 0 := by
  unfold direction
  rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]

private theorem direction_smooth (i : Fin 4) {f : E4 → Coordinates}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (direction i f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

private theorem apply_smooth {T : E4 → Operator} {φ : E4 → Coordinates}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x : E4 => T x (φ x)) := by
  let toReal := ContinuousLinearMap.restrictScalarsL ℂ Coordinates Coordinates ℝ ℝ
  exact (toReal.contDiff.comp hT).clm_apply hφ

private theorem adjoint_apply_smooth {T : E4 → Operator} {φ : E4 → Coordinates}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (adjointApply T φ) := by
  let adjointReal := (starL' ℝ : Operator ≃L[ℝ] Operator).toContinuousLinearMap
  exact apply_smooth (adjointReal.contDiff.comp hT) hφ

private theorem local_operator_smooth (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B)
    (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (localOperator A B φ) :=
  (ContDiff.sum (s := Finset.univ) (fun i _ => apply_smooth (hA i) (direction_smooth i hφ))).add
    (apply_smooth hB hφ)

private theorem formal_adjoint_smooth (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B)
    (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (formalAdjoint A B φ) :=
  (ContDiff.sum (s := Finset.univ)
    (fun i _ => direction_smooth i (adjoint_apply_smooth (hA i) hφ))).neg.add
      (adjoint_apply_smooth hB hφ)

private theorem local_operator_zero (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    {φ : E4 → Coordinates} {x : E4} (hx : x ∉ tsupport φ) :
    localOperator A B φ x = 0 := by
  have hD (i : Fin 4) : direction i φ x = 0 := direction_zero i hx
  simp only [localOperator, hD, image_eq_zero_of_notMem_tsupport hx,
    map_zero, Finset.sum_const_zero, add_zero]

private theorem formal_adjoint_zero (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    {φ : E4 → Coordinates} {x : E4} (hx : x ∉ tsupport φ) :
    formalAdjoint A B φ x = 0 := by
  have hSupport (i : Fin 4) : tsupport (adjointApply (A i) φ) ⊆ tsupport φ :=
    support_subset_of_vanishing (isClosed_tsupport φ) (fun y hy => by
      simp only [adjointApply, image_eq_zero_of_notMem_tsupport hy, map_zero])
  have hD (i : Fin 4) : direction i (adjointApply (A i) φ) x = 0 :=
    direction_zero i (fun hm => hx (hSupport i hm))
  change -(∑ i : Fin 4, direction i (adjointApply (A i) φ) x) +
    (B x).adjoint (φ x) = 0
  simp only [hD, image_eq_zero_of_notMem_tsupport hx,
    map_zero, Finset.sum_const_zero, neg_zero, add_zero]

run_cmd recordBoundary "TRUE_FORMAL_ADJOINT_SMOOTHNESS_AND_SUPPORT_END"

private theorem inner_real_left (r : ℝ) (v u : Coordinates) :
    inner ℂ (r • v) u = r • inner ℂ v u := by
  rw [← algebraMap_smul ℂ r v]
  exact inner_smul_real_left (𝕜 := ℂ) v u r

private theorem continuous_compact_eq_zero_of_inner_integral (d : E4 → Coordinates)
    (hd : Continuous d) (hCompact : HasCompactSupport d)
    (hIntegral : (∫ x : E4, inner ℂ (d x) (d x) ∂μ) = 0) : d = 0 := by
  let squared (x : E4) : ℝ := ‖d x‖ ^ 2
  have hSupport : tsupport squared ⊆ tsupport d :=
    support_subset_of_vanishing (isClosed_tsupport d) (fun x hx => by
      simp [squared, image_eq_zero_of_notMem_tsupport hx])
  have hInt : Integrable squared μ :=
    (hd.norm.pow 2).integrable_of_hasCompactSupport
      (hCompact.of_isClosed_subset (isClosed_tsupport squared) hSupport)
  have hCast : (∫ x : E4, (squared x : ℂ) ∂μ) = 0 :=
    (integral_congr_ae (Eventually.of_forall fun x => by
      change ((‖d x‖ ^ 2 : ℝ) : ℂ) = inner ℂ (d x) (d x)
      simpa only [Complex.ofReal_pow] using!
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (d x)).symm)).trans hIntegral
  rw [integral_complex_ofReal] at hCast
  have hZero : (∫ x : E4, squared x ∂μ) = 0 := Complex.ofReal_eq_zero.mp hCast
  have hAlmost : squared =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖d x‖) hInt).mp hZero
  have hAe : d =ᵐ[μ] 0 := by
    filter_upwards [hAlmost] with x hx
    change ‖d x‖ ^ 2 = 0 at hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact Measure.eq_of_ae_eq hAe hd continuous_zero

run_cmd recordBoundary "ZERO_SQUARED_NORM_FORCES_POINTWISE_ZERO_END"

theorem original_weighted_dirac_formal_adjoint_pointwise :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let μ : Measure E4 := volume;
    ∀ (O : Set E4) (A Q : Fin 4 → E4 → C →L[ℂ] C) (B N : E4 → C →L[ℂ] C),
      (∀ i : Fin 4, ContDiff ℝ ∞ (A i) ∧ ContDiff ℝ ∞ (Q i)) →
      ContDiff ℝ ∞ B → ContDiff ℝ ∞ N →
      ∀ w : E4 → ℝ, ContDiff ℝ ∞ w → (∀ x : E4, 0 < w x) →
      let P := fun (ψ : E4 → C) (x : E4) =>
        (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
      let R := fun (η : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Q i x (fderiv ℝ η x (basis i))) + N x (η x);
      let Pstar := fun (φ : E4 → C) (x : E4) =>
        -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
          (B x).adjoint (φ x);
      (∀ ψ η : E4 → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ O →
        (∫ x : E4, w x • inner ℂ (η x) (P ψ x) ∂μ) =
          ∫ x : E4, w x • inner ℂ (R η x) (ψ x) ∂μ) →
      ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ x : E4, Pstar φ x = w x • R (fun y : E4 => (w y)⁻¹ • φ y) x := by
  intro C measure O A Q B N hAQ hB hN w hw hwPos P R Pstar hGreen φ hφ hφCompact hφSupport
  let η (x : E4) : Coordinates := (w x)⁻¹ • φ x
  have hη : ContDiff ℝ ∞ η := (hw.inv (fun x => (hwPos x).ne')).smul hφ
  have hηSupport : tsupport η ⊆ tsupport φ :=
    support_subset_of_vanishing (isClosed_tsupport φ) (fun x hx => by
      simp only [η, image_eq_zero_of_notMem_tsupport hx, smul_zero])
  have hηCompact : HasCompactSupport η :=
    hφCompact.of_isClosed_subset (isClosed_tsupport η) hηSupport
  let RW (x : E4) : Coordinates := w x • R η x
  let d (x : E4) : Coordinates := Pstar φ x - RW x
  have hStar : ContDiff ℝ ∞ (Pstar φ) :=
    formal_adjoint_smooth A B (fun i => (hAQ i).1) hB φ hφ
  have hRW : ContDiff ℝ ∞ RW :=
    hw.smul (local_operator_smooth Q N (fun i => (hAQ i).2) hN η hη)
  have hd : ContDiff ℝ ∞ d := hStar.sub hRW
  have hdSupport : tsupport d ⊆ tsupport φ :=
    support_subset_of_vanishing (isClosed_tsupport φ) (fun x hx => by
      have hxη : x ∉ tsupport η := fun hm => hx (hηSupport hm)
      change formalAdjoint A B φ x - w x • localOperator Q N η x = 0
      rw [formal_adjoint_zero A B hx, local_operator_zero Q N hxη, smul_zero, sub_zero])
  have hdCompact : HasCompactSupport d :=
    hφCompact.of_isClosed_subset (isClosed_tsupport d) hdSupport
  have hWeighted := hGreen d η hd hdCompact (hdSupport.trans hφSupport) hη hηCompact
    (hηSupport.trans hφSupport)
  have hLeft : (fun x : E4 => w x • inner ℂ (η x) (P d x)) =
      fun x : E4 => inner ℂ (φ x) (P d x) := by
    funext x
    calc
      _ = inner ℂ (w x • η x) (P d x) := (inner_real_left (w x) (η x) (P d x)).symm
      _ = _ := by
        change inner ℂ (w x • ((w x)⁻¹ • φ x)) (P d x) = _
        rw [smul_smul, mul_inv_cancel₀ (hwPos x).ne', one_smul]
  have hRight : (fun x : E4 => w x • inner ℂ (R η x) (d x)) =
      fun x : E4 => inner ℂ (RW x) (d x) :=
    funext (fun x => (inner_real_left (w x) (R η x) (d x)).symm)
  rw [hLeft, hRight] at hWeighted
  obtain ⟨_, hStarInt, hUnweighted⟩ :=
    FourCoordinateDiracFormalAdjoint.original_euclidean_dirac_formal_adjoint
      A B (fun i => (hAQ i).1) hB d φ hd hφ hφCompact
  have hTesting : (∫ x : E4, inner ℂ (Pstar φ x) (d x) ∂μ) =
      ∫ x : E4, inner ℂ (RW x) (d x) ∂μ :=
    hUnweighted.symm.trans hWeighted
  have hRWInt : Integrable (fun x : E4 => inner ℂ (RW x) (d x)) μ := by
    refine (hRW.continuous.inner hd.continuous).integrable_of_hasCompactSupport ?_
    refine hdCompact.of_isClosed_subset (isClosed_tsupport _) ?_
    exact support_subset_of_vanishing (isClosed_tsupport d) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right])
  have hSelf : (∫ x : E4, inner ℂ (d x) (d x) ∂μ) = 0 := by
    calc
      _ = ∫ x : E4, (inner ℂ (Pstar φ x) (d x) - inner ℂ (RW x) (d x)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => inner_sub_left (Pstar φ x) (RW x) (d x))
      _ = (∫ x : E4, inner ℂ (Pstar φ x) (d x) ∂μ) -
          ∫ x : E4, inner ℂ (RW x) (d x) ∂μ := integral_sub hStarInt hRWInt
      _ = 0 := sub_eq_zero.mpr hTesting
  have hVanishing := continuous_compact_eq_zero_of_inner_integral d hd.continuous hdCompact hSelf
  intro x
  have hx : Pstar φ x - RW x = 0 := congrFun hVanishing x
  exact sub_eq_zero.mp hx

run_cmd recordBoundary "POINTWISE_WEIGHTED_FORMAL_ADJOINT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedFormalAdjointTest

set_option linter.ambiguousOpen false
