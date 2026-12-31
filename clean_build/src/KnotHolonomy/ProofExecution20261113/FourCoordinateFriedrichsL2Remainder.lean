import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsRemainderBound
import KnotHolonomy.ProofExecution20261113.FourCoordinateBochnerL2Pointwise
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsL2Remainder

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped Topology
open scoped MeasureTheory
open scoped ENNReal
open scoped BigOperators
open scoped BoundedContinuousFunction
open scoped NNReal
open scoped ContDiff

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev volume4 : Measure E4 := volume
local notation "L2Coeffs" => Lp Fiber 2 volume4
private abbrev Coefficient := BoundedContinuousFunction E4 (Fiber →L[ℂ] Fiber)
private abbrev Multiplier := Coefficient →L[ℂ] (L2Coeffs →L[ℂ] L2Coeffs)
private abbrev Translation := E4 → L2Coeffs →ₗᵢ[ℝ] L2Coeffs

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B334:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private def difference (a : Coefficient) (w : E4) : Coefficient :=
  a - a.compContinuous ⟨fun x : E4 => x - w, continuous_id.sub continuous_const⟩

private theorem difference_apply (a : Coefficient) (w x : E4) :
    difference a w x = a x - a (x - w) := rfl

private abbrev realMultiplier (M : Multiplier) (a : Coefficient) :
    L2Coeffs →ₗ[ℝ] L2Coeffs :=
  ((M a).restrictScalars ℝ).toLinearMap

private def principalSlice (M : Multiplier) (T : Translation)
    (a b : Coefficient) (k : E4 → ℝ) (i : Fin 4) (ε : ℝ) (z : E4) :
    L2Coeffs →ₗ[ℝ] L2Coeffs :=
  (fderiv ℝ k z (basis i) / ε) •
      ((realMultiplier M (difference a (ε • z))).comp (T (ε • z)).toLinearMap) +
    k z • ((T (ε • z)).toLinearMap.comp (realMultiplier M b))

private def lowerSlice (M : Multiplier) (T : Translation)
    (c : Coefficient) (k : E4 → ℝ) (ε : ℝ) (z : E4) :
    L2Coeffs →ₗ[ℝ] L2Coeffs :=
  k z • ((realMultiplier M c).comp (T (ε • z)).toLinearMap -
    (T (ε • z)).toLinearMap.comp (realMultiplier M c))

private theorem lower_slice_integrable_bound (M : Multiplier)
    (hM : ∀ (a : Coefficient) (u : L2Coeffs),
      (fun x : E4 => (M a u) x) =ᵐ[volume4] fun x => a x (u x))
    (T : Translation) (hT : ∀ u : L2Coeffs, Continuous (fun z : E4 => T z u))
    (c : Coefficient) (k : E4 → ℝ) (hk : Continuous k) (hkc : HasCompactSupport k)
    (ε : ℝ) (u : L2Coeffs) :
    Integrable (fun z : E4 => lowerSlice M T c k ε z u) volume4 ∧
    ‖∫ z : E4, lowerSlice M T c k ε z u ∂volume4‖ ≤
      ((2 * ‖c‖) * ∫ z : E4, |k z| ∂volume4) * ‖u‖ := by
  let P := fun z : E4 => k z • (M c (T (ε • z) u) - T (ε • z) (M c u))
  change Integrable P volume4 ∧
    ‖∫ z : E4, P z ∂volume4‖ ≤ ((2 * ‖c‖) * ∫ z : E4, |k z| ∂volume4) * ‖u‖
  have hScale : Continuous (fun z : E4 => ε • z) :=
    (continuous_const : Continuous (fun _ : E4 => ε)).smul continuous_id
  have hp : Continuous P := hk.smul
    (((M c).continuous.comp ((hT u).comp hScale)).sub ((hT (M c u)).comp hScale))
  have hPCompact : HasCompactSupport P := hkc.smul_right
  have hInt : Integrable P volume4 := hp.integrable_of_hasCompactSupport hPCompact
  have hAbs : Integrable (fun z => |k z|) volume4 :=
    hk.abs.integrable_of_hasCompactSupport hkc.abs
  have hMBound (v : L2Coeffs) : ‖M c v‖ ≤ ‖c‖ * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hM c v] with x hx
    change (M c v) x = c x (v x) at hx
    rw [hx]
    exact ((c x).le_opNorm (v x)).trans
      (mul_le_mul_of_nonneg_right (c.norm_coe_le_norm x) (norm_nonneg _))
  have hNorm (z : E4) : ‖P z‖ ≤ ((2 * ‖c‖) * ‖u‖) * |k z| := by
    have hLeft : ‖M c (T (ε • z) u)‖ ≤ ‖c‖ * ‖u‖ := by
      simpa only [(T (ε • z)).norm_map] using hMBound (T (ε • z) u)
    have hRight : ‖T (ε • z) (M c u)‖ ≤ ‖c‖ * ‖u‖ := by
      simpa only [(T (ε • z)).norm_map] using hMBound u
    have hDiff : ‖M c (T (ε • z) u) - T (ε • z) (M c u)‖ ≤ (2 * ‖c‖) * ‖u‖ := by
      calc
        _ ≤ ‖M c (T (ε • z) u)‖ + ‖T (ε • z) (M c u)‖ := norm_sub_le _ _
        _ ≤ ‖c‖ * ‖u‖ + ‖c‖ * ‖u‖ := add_le_add hLeft hRight
        _ = _ := by ring
    calc
      ‖P z‖ = |k z| * ‖M c (T (ε • z) u) - T (ε • z) (M c u)‖ := by
        dsimp only [P]
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |k z| * ((2 * ‖c‖) * ‖u‖) := mul_le_mul_of_nonneg_left hDiff (abs_nonneg _)
      _ = _ := mul_comm _ _
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ z : E4, ‖P z‖ ∂volume4 := norm_integral_le_integral_norm _
    _ ≤ ∫ z : E4, ((2 * ‖c‖) * ‖u‖) * |k z| ∂volume4 :=
      integral_mono hInt.norm (hAbs.const_mul _) hNorm
    _ = _ := by rw [integral_const_mul]; ring

private def integrateSlices (P : E4 → L2Coeffs →ₗ[ℝ] L2Coeffs)
    (hP : ∀ u : L2Coeffs, Integrable (fun z : E4 => P z u) volume4) :
    L2Coeffs →ₗ[ℝ] L2Coeffs where
  toFun u := ∫ z : E4, P z u ∂volume4
  map_add' := by
    intro u v
    simp only [map_add]
    exact integral_add (hP u) (hP v)
  map_smul' := by
    intro t u
    simp only [map_smul, RingHom.id_apply, integral_smul]

run_cmd recordBoundary "ACTUAL_LINEAR_SLICES_AND_LOWER_BOUND_END"

private def shift (ε : ℝ) (p : E4 × E4) : E4 :=
  p.2 - ε • p.1

private theorem continuous_shift (ε : ℝ) : Continuous (shift ε) :=
  continuous_snd.sub ((continuous_const : Continuous (fun _ : E4 × E4 => ε)).smul continuous_fst)

private theorem joint_shift_ae (ε : ℝ) (u : L2Coeffs) :
    AEStronglyMeasurable (fun p : E4 × E4 => u (shift ε p)) (volume4.prod volume4) :=
  (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
    (QuasiMeasurePreserving.prod_of_right (continuous_shift ε).measurable
      (ae_of_all volume4 fun z => (measurePreserving_sub_right volume4 (ε • z)).quasiMeasurePreserving))

private theorem joint_coefficient_apply {f : E4 × E4 → Fiber →L[ℂ] Fiber}
    (hf : Continuous f) (ε : ℝ) (u : L2Coeffs) :
    AEStronglyMeasurable (fun p => f p (u (shift ε p))) (volume4.prod volume4) := by
  have hApply : Continuous (fun p : (Fiber →L[ℂ] Fiber) × Fiber => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hApply.comp_aestronglyMeasurable₂ hf.aestronglyMeasurable (joint_shift_ae ε u)

private theorem joint_real_smul {f : E4 × E4 → ℝ} {g : E4 × E4 → Fiber}
    (hf : Continuous f) (hg : AEStronglyMeasurable g (volume4.prod volume4)) :
    AEStronglyMeasurable (fun p => f p • g p) (volume4.prod volume4) := by
  have hSmul : Continuous (fun p : ℝ × Fiber => p.1 • p.2) := continuous_fst.smul continuous_snd
  exact hSmul.comp_aestronglyMeasurable₂ hf.aestronglyMeasurable hg

private def principalPoint (a b : Coefficient) (k : E4 → ℝ)
    (i : Fin 4) (ε : ℝ) (u : L2Coeffs) (z x : E4) : Fiber :=
  (fderiv ℝ k z (basis i) / ε) • (a x - a (x - ε • z)) (u (x - ε • z)) +
    k z • b (x - ε • z) (u (x - ε • z))

private def lowerPoint (c : Coefficient) (k : E4 → ℝ) (ε : ℝ)
    (u : L2Coeffs) (z x : E4) : Fiber :=
  k z • (c x - c (x - ε • z)) (u (x - ε • z))

private theorem principal_joint_ae (a b : Coefficient) (k : E4 → ℝ)
    (hk : ContDiff ℝ ∞ k) (i : Fin 4) (ε : ℝ) (u : L2Coeffs) :
    AEStronglyMeasurable (Function.uncurry (principalPoint a b k i ε u)) (volume4.prod volume4) := by
  have hDk : Continuous (fun z : E4 => fderiv ℝ k z (basis i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (basis i)).continuous.comp (hk.continuous_fderiv (by simp))
  have hFirst : Continuous (fun p : E4 × E4 => a p.2 - a (shift ε p)) :=
    (a.continuous.comp continuous_snd).sub (a.continuous.comp (continuous_shift ε))
  have hSecond : Continuous (fun p : E4 × E4 => b (shift ε p)) :=
    b.continuous.comp (continuous_shift ε)
  exact (joint_real_smul ((hDk.comp continuous_fst).div_const ε)
    (joint_coefficient_apply hFirst ε u)).add
      (joint_real_smul (hk.continuous.comp continuous_fst) (joint_coefficient_apply hSecond ε u))

private theorem lower_joint_ae (c : Coefficient) (k : E4 → ℝ)
    (hk : Continuous k) (ε : ℝ) (u : L2Coeffs) :
    AEStronglyMeasurable (Function.uncurry (lowerPoint c k ε u)) (volume4.prod volume4) :=
  joint_real_smul (hk.comp continuous_fst) (joint_coefficient_apply
    ((c.continuous.comp continuous_snd).sub (c.continuous.comp (continuous_shift ε))) ε u)

run_cmd recordBoundary "ACTUAL_HAAR_JOINT_POINTWISE_MEASURABILITY_END"

private def Represents (u : L2Coeffs) (f : E4 → Fiber) : Prop :=
  (fun x : E4 => u x) =ᵐ[volume4] f

private theorem represents_add {u v : L2Coeffs} {f g : E4 → Fiber}
    (hu : Represents u f) (hv : Represents v g) :
    Represents (u + v) (fun x => f x + g x) := by
  unfold Represents at *
  filter_upwards [Lp.coeFn_add u v, hu, hv] with x hx hux hvx
  exact hx.trans (congrArg₂ (· + ·) hux hvx)

private theorem represents_sub {u v : L2Coeffs} {f g : E4 → Fiber}
    (hu : Represents u f) (hv : Represents v g) :
    Represents (u - v) (fun x => f x - g x) := by
  unfold Represents at *
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with x hx hux hvx
  exact hx.trans (congrArg₂ (· - ·) hux hvx)

private theorem represents_smul (t : ℝ) {u : L2Coeffs} {f : E4 → Fiber}
    (hu : Represents u f) : Represents (t • u) (fun x => t • f x) := by
  unfold Represents at *
  filter_upwards [Lp.coeFn_smul t u, hu] with x hx hux
  exact hx.trans (congrArg (fun w => t • w) hux)

private theorem represents_mul_translate (M : Multiplier) (T : Translation)
    (hM : ∀ (a : Coefficient) (u : L2Coeffs), Represents (M a u) (fun x => a x (u x)))
    (hT : ∀ (z : E4) (u : L2Coeffs), Represents (T z u) (fun x => u (x - z)))
    (a : Coefficient) (w : E4) (u : L2Coeffs) :
    Represents (T w (M a u)) (fun x => a (x - w) (u (x - w))) :=
  (hT w (M a u)).trans ((measurePreserving_sub_right volume4 w).quasiMeasurePreserving.ae_eq_comp (hM a u))

private theorem represents_multiplier_after_translate (M : Multiplier) (T : Translation)
    (hM : ∀ (a : Coefficient) (u : L2Coeffs), Represents (M a u) (fun x => a x (u x)))
    (hT : ∀ (z : E4) (u : L2Coeffs), Represents (T z u) (fun x => u (x - z)))
    (a : Coefficient) (w : E4) (u : L2Coeffs) :
    Represents (M a (T w u)) (fun x => a x (u (x - w))) :=
  (hM a (T w u)).trans ((hT w u).mono fun x hx => congrArg (a x) hx)

private theorem principal_slice_ae (M : Multiplier) (T : Translation)
    (hM : ∀ (a : Coefficient) (u : L2Coeffs), Represents (M a u) (fun x => a x (u x)))
    (hT : ∀ (z : E4) (u : L2Coeffs), Represents (T z u) (fun x => u (x - z)))
    (a b : Coefficient) (k : E4 → ℝ) (i : Fin 4) (ε : ℝ) (u : L2Coeffs) (z : E4) :
    Represents (principalSlice M T a b k i ε z u) (principalPoint a b k i ε u z) := by
  have hFirst := represents_multiplier_after_translate M T hM hT (difference a (ε • z)) (ε • z) u
  have hSecond := represents_mul_translate M T hM hT b (ε • z) u
  have h := represents_add (represents_smul (fderiv ℝ k z (basis i) / ε) hFirst)
    (represents_smul (k z) hSecond)
  change Represents ((fderiv ℝ k z (basis i) / ε) • M (difference a (ε • z))
      (T (ε • z) u) + k z • T (ε • z) (M b u))
    (fun x => (fderiv ℝ k z (basis i) / ε) • (a x - a (x - ε • z)) (u (x - ε • z)) +
      k z • b (x - ε • z) (u (x - ε • z)))
  simpa only [difference_apply] using h

private theorem lower_slice_ae (M : Multiplier) (T : Translation)
    (hM : ∀ (a : Coefficient) (u : L2Coeffs), Represents (M a u) (fun x => a x (u x)))
    (hT : ∀ (z : E4) (u : L2Coeffs), Represents (T z u) (fun x => u (x - z)))
    (c : Coefficient) (k : E4 → ℝ) (ε : ℝ) (u : L2Coeffs) (z : E4) :
    Represents (lowerSlice M T c k ε z u) (lowerPoint c k ε u z) := by
  have hFirst := represents_multiplier_after_translate M T hM hT c (ε • z) u
  have hSecond := represents_mul_translate M T hM hT c (ε • z) u
  exact represents_smul (k z) (represents_sub hFirst hSecond)

run_cmd recordBoundary "ACTUAL_B317_TRANSLATED_SLICE_REPRESENTATIVES_END"

theorem original_friedrichs_full_remainder_l2 :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      let H := Lp C 2 μ;
      let A := BoundedContinuousFunction E4 (C →L[ℂ] C);
      ∀ (T : E4 → H →ₗᵢ[ℝ] H),
        (∀ (z : E4) (u : H), (fun x : E4 => T z u x) =ᵐ[μ] fun x : E4 => u (x - z)) →
        (∀ u : H, Continuous (fun z : E4 => T z u)) →
      ∀ (a b : Fin 4 → A) (c : A) (L : Fin 4 → ℝ≥0),
        (∀ i : Fin 4, LipschitzWith (L i) (a i)) →
        (∀ i : Fin 4, ContDiff ℝ ∞ (a i)) → ContDiff ℝ ∞ c →
        (∀ (i : Fin 4) (x : E4), b i x = fderiv ℝ (a i) x (basis i)) →
      ∀ (k : E4 → ℝ), ContDiff ℝ ∞ k → HasCompactSupport k → ∀ ε : ℝ, 0 < ε →
        let Dk := fun (i : Fin 4) (z : E4) => fderiv ℝ k z (basis i);
        let r := fun (u : H) (i : Fin 4) (x z : E4) =>
          (Dk i z / ε) • (a i x - a i (x - ε • z)) (u (x - ε • z)) +
            k z • b i (x - ε • z) (u (x - ε • z));
        let r0 := fun (u : H) (x z : E4) =>
          k z • (c x - c (x - ε • z)) (u (x - ε • z));
        let K := (∑ i : Fin 4, ((L i : ℝ) * (∫ z : E4, ‖z‖ * |Dk i z| ∂μ) +
          ‖b i‖ * (∫ z : E4, |k z| ∂μ))) + (2 * ‖c‖) * (∫ z : E4, |k z| ∂μ);
        ∃ R : H →ₗ[ℝ] H, (∀ u : H, ‖R u‖ ≤ K * ‖u‖) ∧
          ∀ u : H, ∀ᵐ x ∂μ, (∀ i : Fin 4, Integrable (r u i x) μ) ∧
            Integrable (r0 u x) μ ∧
            R u x = (∑ i : Fin 4, ∫ z : E4, r u i x z ∂μ) +
              ∫ z : E4, r0 u x z ∂μ := by
  intro C μ H A T hT hTC a b c L ha _ _ _ k hk hkc ε hε Dk r r0 K
  obtain ⟨M, _, hMPoint, hMPrincipal⟩ :=
    FourCoordinateFriedrichsRemainderBound.original_friedrichs_principal_remainder_l2_bound
  let P (i : Fin 4) := principalSlice M T (a i) (b i) k i ε
  let P₀ := lowerSlice M T c k ε
  let Kp (i : Fin 4) := (L i : ℝ) * (∫ z : E4, ‖z‖ * |Dk i z| ∂volume4) +
    ‖b i‖ * (∫ z : E4, |k z| ∂volume4)
  let K₀ := (2 * ‖c‖) * (∫ z : E4, |k z| ∂volume4)
  have hP (i : Fin 4) (u : L2Coeffs) :
      Integrable (fun z : E4 => P i z u) volume4 ∧
        ‖∫ z : E4, P i z u ∂volume4‖ ≤ Kp i * ‖u‖ :=
    hMPrincipal T hTC (a i) (b i) (L i) (ha i) k hk hkc i ε hε u
  have hP₀ (u : L2Coeffs) :
      Integrable (fun z : E4 => P₀ z u) volume4 ∧
        ‖∫ z : E4, P₀ z u ∂volume4‖ ≤ K₀ * ‖u‖ :=
    lower_slice_integrable_bound M hMPoint T hTC c k hk.continuous hkc ε u
  let Rp (i : Fin 4) := integrateSlices (P i) (fun u => (hP i u).1)
  let R₀ := integrateSlices P₀ (fun u => (hP₀ u).1)
  let R : L2Coeffs →ₗ[ℝ] L2Coeffs := (∑ i : Fin 4, Rp i) + R₀
  have hRApply (u : L2Coeffs) : R u = (∑ i : Fin 4, Rp i u) + R₀ u := by
    simp only [R, LinearMap.add_apply, LinearMap.sum_apply]
  refine ⟨R, ?_, ?_⟩
  · intro u
    have hp (i : Fin 4) : ‖Rp i u‖ ≤ Kp i * ‖u‖ := (hP i u).2
    have h₀ : ‖R₀ u‖ ≤ K₀ * ‖u‖ := (hP₀ u).2
    rw [hRApply]
    calc
      _ ≤ ‖∑ i : Fin 4, Rp i u‖ + ‖R₀ u‖ := norm_add_le _ _
      _ ≤ (∑ i : Fin 4, (Kp i * ‖u‖)) + K₀ * ‖u‖ :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hp i)) h₀
      _ = _ := by
        change (∑ i : Fin 4, Kp i * ‖u‖) + K₀ * ‖u‖ = ((∑ i : Fin 4, Kp i) + K₀) * ‖u‖
        rw [add_mul, Finset.sum_mul]
  · intro u
    have hPrincipal (i : Fin 4) :
        (∀ᵐ x ∂volume4, Integrable (r u i x) volume4) ∧
          Represents (Rp i u) (fun x => ∫ z : E4, r u i x z ∂volume4) :=
      FourCoordinateBochnerL2Pointwise.original_bochner_l2_pointwise_representation
        (fun z => P i z u) (principalPoint (a i) (b i) k i ε u) (hP i u).1
        (principal_joint_ae (a i) (b i) k hk i ε u)
        (ae_of_all _ (principal_slice_ae M T hMPoint hT (a i) (b i) k i ε u))
    have hLower :
        (∀ᵐ x ∂volume4, Integrable (r0 u x) volume4) ∧
          Represents (R₀ u) (fun x => ∫ z : E4, r0 u x z ∂volume4) :=
      FourCoordinateBochnerL2Pointwise.original_bochner_l2_pointwise_representation
        (fun z => P₀ z u) (lowerPoint c k ε u) (hP₀ u).1 (lower_joint_ae c k hk.continuous ε u)
        (ae_of_all _ (lower_slice_ae M T hMPoint hT c k ε u))
    have hPInt : ∀ᵐ x ∂volume4, ∀ i : Fin 4, Integrable (r u i x) volume4 :=
      ae_all_iff.2 fun i => (hPrincipal i).1
    have hPointP : ∀ᵐ x ∂volume4, ∀ i : Fin 4, Rp i u x = ∫ z : E4, r u i x z ∂volume4 :=
      ae_all_iff.2 fun i => (hPrincipal i).2
    have hSumStart :
        Represents (∑ i : Fin 4, Rp i u) (fun x => ∑ i : Fin 4, Rp i u x) :=
      Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 4 => Rp i u)
    have hSum :
        Represents (∑ i : Fin 4, Rp i u) (fun x => ∑ i : Fin 4, ∫ z : E4, r u i x z ∂volume4) :=
      hSumStart.trans (hPointP.mono fun _ hx => Finset.sum_congr rfl fun i _ => hx i)
    have hRep : Represents (R u) (fun x => (∑ i : Fin 4, ∫ z : E4, r u i x z ∂volume4) +
        ∫ z : E4, r0 u x z ∂volume4) := by
      rw [hRApply]
      exact represents_add hSum hLower.2
    filter_upwards [hPInt, hLower.1, hRep] with x hxi hx₀ hx
    exact ⟨hxi, hx₀, hx⟩

run_cmd recordBoundary "ACTUAL_B330_FINITE_SUM_AND_FULL_L2_REMAINDER_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsL2Remainder
