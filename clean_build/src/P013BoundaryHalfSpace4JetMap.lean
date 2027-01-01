import P013BoundaryHalfSpace4Dilation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Set Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4

def dilationJetMap (k : ℕ) (b : ℝ) : (E [×k]→L[ℝ] E) →L[ℝ] (E [×k]→L[ℝ] E) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => normalDilation b)

@[simp] theorem dilationJetMap_apply (k : ℕ) (b : ℝ) (J : E [×k]→L[ℝ] E) :
    dilationJetMap k b J = J.compContinuousLinearMap (fun _ => normalDilation b) := rfl

theorem dilationJetMap_norm_le (k : ℕ) (b : ℝ) (hb : 1 ≤ b) :
    ‖dilationJetMap k b‖ ≤ b ^ k := by
  calc
    ‖dilationJetMap k b‖ ≤ ‖normalDilation b‖ ^ k := by
      simpa [dilationJetMap] using
        (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le E
          (fun _ : Fin k => normalDilation b))
    _ ≤ b ^ k := pow_le_pow_left₀ (norm_nonneg _) (normalDilation_norm_le b hb) k

theorem dilationJetMap_norm_apply_le (k : ℕ) (b : ℝ) (hb : 1 ≤ b)
    (J : E [×k]→L[ℝ] E) : ‖dilationJetMap k b J‖ ≤ b ^ k * ‖J‖ := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (dilationJetMap_norm_le k b hb) (norm_nonneg _))

theorem dilationJetMap_curryLeft (k : ℕ) (b : ℝ) (J : E [×(k+1)]→L[ℝ] E) :
    (dilationJetMap (k+1) b J).curryLeft =
      (dilationJetMap k b ∘L J.curryLeft) ∘L normalDilation b := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [dilationJetMap_apply,ContinuousMultilinearMap.curryLeft_apply,
    ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

theorem dilationJet_series_summable (a : ℕ → ℝ) (k : ℕ)
    (hSum : Summable fun n => |a n| * (2 ^ n) ^ k)
    (J : E [×k]→L[ℝ] E) : Summable fun n => a n • dilationJetMap k (2 ^ n) J := by
  have hMajorant : Summable fun n => ‖J‖ * (|a n| * (2 ^ n) ^ k) :=
    hSum.const_smul ‖J‖
  apply hMajorant.of_norm_bounded
  intro n
  rw [norm_smul,Real.norm_eq_abs]
  calc
    |a n| * ‖dilationJetMap k (2 ^ n) J‖ ≤
        |a n| * ((2 ^ n) ^ k * ‖J‖) :=
      mul_le_mul_of_nonneg_left
        (dilationJetMap_norm_apply_le k (2 ^ n) (one_le_pow₀ (by norm_num)) J)
        (abs_nonneg _)
    _ = ‖J‖ * (|a n| * (2 ^ n) ^ k) := by ring

theorem dilationJet_moments (a : ℕ → ℝ)
    (hSum : ∀ k : ℕ, Summable fun n => |a n| * (2 ^ n) ^ k)
    (hMoment : ∀ k : ℕ, ∑' n, a n * (-(2 : ℝ) ^ n) ^ k = 1)
    (k : ℕ) (J : E [×k]→L[ℝ] E) :
    ∑' n, a n • dilationJetMap k (2 ^ n) J = J := by
  classical
  have hTerms := dilationJet_series_summable a k (hSum k) J
  have hScalar (r : ℕ) : Summable fun n => a n * (-(2 : ℝ) ^ n) ^ r := by
    apply (hSum r).of_norm_bounded
    intro n
    simp [norm_mul,Real.norm_eq_abs,abs_pow,abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)]
  have hMaps : (∑' n, a n • dilationJetMap k (2 ^ n) J).toMultilinearMap = J.toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
    intro v
    change (∑' n, a n • dilationJetMap k (2 ^ n) J)
        (fun i => EuclideanSpace.basisFun (Fin 4) ℝ (v i)) =
      J (fun i => EuclideanSpace.basisFun (Fin 4) ℝ (v i))
    rw [tsum_apply hTerms]
    let r : ℕ := (Finset.univ.filter fun i : Fin k => v i = 0).card
    have hEval (n : ℕ) :
        (a n • dilationJetMap k (2 ^ n) J) (fun i => EuclideanSpace.basisFun (Fin 4) ℝ (v i)) =
        (a n * (-(2 : ℝ) ^ n) ^ r) • J (fun i => EuclideanSpace.basisFun (Fin 4) ℝ (v i)) := by
      simp only [ContinuousMultilinearMap.smul_apply,dilationJetMap_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,normalDilation_basis]
      rw [J.map_smul_univ]
      have hProduct : (∏ i : Fin k, if v i = 0 then -(2 : ℝ) ^ n else 1) =
          (-(2 : ℝ) ^ n) ^ r := by
        simp [Finset.prod_ite,r]
      rw [hProduct,smul_smul]
    simp_rw [hEval]
    rw [(hScalar r).tsum_smul_const, hMoment r, one_smul]
  apply ContinuousMultilinearMap.ext
  intro v
  exact congrArg (fun M : MultilinearMap ℝ (fun _ : Fin k => E) E => M v) hMaps

#print axioms dilationJet_moments
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4
