import P053FunctionalAssembly
import P046Transpose
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The sequence-space duality used in G04.  Its pairing is the sum of the
original E11 distribution evaluations, through the already proved E08
Fourier coordinates.  The Hilbert Riesz map occurs only in that common
weighted Fourier coordinate space. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Topology BigOperators ENNReal InnerProductSpace
open Function

namespace P053.SequenceMaps
variable {ι E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def map (T : E →L[ℝ] F) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖T x‖ ≤ K * ‖x‖) :
    lp (fun _ : ι => E) 2 →L[ℝ] lp (fun _ : ι => F) 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun i => T (x i),
        ((lp.memℓp x).norm.const_mul K).mono (fun i => hT (x i))⟩
      map_add' x y := by ext i; exact T.map_add (x i) (y i)
      map_smul' a x := by ext i; exact T.map_smul a (x i) }
    K (fun x => by
      calc
        _ ≤ ‖K • lp.toNorm x‖ := by
          apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          intro i
          change ‖T (x i)‖ ≤ ‖K * ‖x i‖‖
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (norm_nonneg _))]
          exact hT (x i)
        _ = K * ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK, lp.norm_toNorm])

@[simp] theorem map_apply (T : E →L[ℝ] F) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖T x‖ ≤ K * ‖x‖) (x : lp (fun _ : ι => E) 2) (i : ι) :
    map T K hK hT x i = T (x i) := rfl

theorem map_norm (T : E →L[ℝ] F) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖T x‖ ≤ K * ‖x‖) :
    ‖map (ι := ι) T K hK hT‖ ≤ K :=
  LinearMap.mkContinuous_norm_le _ hK _

def equiv (e : E ≃L[ℝ] F) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : ∀ x, ‖e x‖ ≤ A * ‖x‖) (hi : ∀ y, ‖e.symm y‖ ≤ B * ‖y‖) :
    lp (fun _ : ι => E) 2 ≃L[ℝ] lp (fun _ : ι => F) 2 :=
  { (map (ι := ι) e.toContinuousLinearMap A hA he).toLinearMap with
    invFun := map e.symm.toContinuousLinearMap B hB hi
    left_inv := by intro x; ext i; exact e.symm_apply_apply (x i)
    right_inv := by intro x; ext i; exact e.apply_symm_apply (x i)
    continuous_toFun := (map e.toContinuousLinearMap A hA he).continuous
    continuous_invFun := (map e.symm.toContinuousLinearMap B hB hi).continuous }

@[simp] theorem equiv_apply (e : E ≃L[ℝ] F) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : ∀ x, ‖e x‖ ≤ A * ‖x‖) (hi : ∀ y, ‖e.symm y‖ ≤ B * ‖y‖)
    (x : lp (fun _ : ι => E) 2) (i : ι) :
    equiv e A B hA hB he hi x i = e (x i) := rfl

def dualPullback (e : E ≃L[ℝ] F) : StrongDual ℝ F ≃L[ℝ] StrongDual ℝ E :=
  { (P053.PhysicalDualAssembly.pullback e.toContinuousLinearMap).toLinearMap with
    invFun := P053.PhysicalDualAssembly.pullback e.symm.toContinuousLinearMap
    left_inv := by
      intro T; ext x
      change T (e (e.symm x)) = T x
      exact congrArg T (e.apply_symm_apply x)
    right_inv := by
      intro T; ext x
      change T (e.symm (e x)) = T x
      exact congrArg T (e.symm_apply_apply x)
    continuous_toFun := (P053.PhysicalDualAssembly.pullback e.toContinuousLinearMap).continuous
    continuous_invFun := (P053.PhysicalDualAssembly.pullback e.symm.toContinuousLinearMap).continuous }

@[simp] theorem dualPullback_apply (e : E ≃L[ℝ] F) (T : StrongDual ℝ F) (x : E) :
    dualPullback e T x = T (e x) := rfl

end P053.SequenceMaps

namespace P053.PhysicalSequenceDual
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.SignedFourier

variable (ι : Type*) (d r : ℕ)
local instance : InnerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) _ _ _ (realSpectrum d r)

abbrev Family (s : ℤ) := lp (fun _ : ι => Chart d r s) 2
abbrev Spectra := lp (fun _ : ι => realSpectrum d r) 2

def coordinateEquiv (s : ℤ) : Family ι d r s ≃L[ℝ] Spectra ι d r :=
  P053.SequenceMaps.equiv (coordinates d r s) (forwardBound s) (inverseBound s)
    (forwardBound_nonneg s) (inverseBound_nonneg s)
    (fun x => (coordinate_bounds d r s x).1)
    (fun y => by simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (coordinate_bounds d r s ((coordinates d r s).symm y)).2)

@[simp] theorem coordinateEquiv_apply (s : ℤ) (u : Family ι d r s) (j : ι) :
    coordinateEquiv ι d r s u j = coordinates d r s (u j) := rfl

def duality (s t : ℤ) : Family ι d r s ≃L[ℝ] StrongDual ℝ (Family ι d r t) := by
  letI : NormedAddCommGroup (StrongDual ℝ (Spectra ι d r)) := inferInstance
  letI : NormedSpace ℝ (StrongDual ℝ (Spectra ι d r)) := inferInstance
  let e : Spectra ι d r ≃L[ℝ] StrongDual ℝ (Spectra ι d r) :=
    (InnerProductSpace.toDual ℝ (Spectra ι d r)).toContinuousLinearEquiv
  exact (coordinateEquiv ι d r s).trans
    (e.trans (P053.SequenceMaps.dualPullback (coordinateEquiv ι d r t)))

theorem duality_pairing (s t : ℤ) (u : Family ι d r s) (v : Family ι d r t) :
    duality ι d r s t u v = ∑' j, P046.Transpose.realPair d r s t (u j) (v j) := by
  change inner ℝ (coordinateEquiv ι d r s u) (coordinateEquiv ι d r t v) = _
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  exact real_inner_comm _ _

/-- Literal physical dual evaluation in every original negative chart slot. -/
theorem negative_original_evaluation (m : ℕ)
    (u : Family ι d r (.negSucc m)) (v : Family ι d r ((m+1 : ℕ) : ℤ)) :
    duality ι d r (.negSucc m) ((m+1 : ℕ) : ℤ) u v =
      ∑' j, (show P038.NegativeFourierDual.Negative d r (m+1) from u j) (v j) := by
  rw [duality_pairing]
  apply tsum_congr
  intro j
  exact P046.Transpose.negative_original_evaluation d r m (u j) (v j)

/-- Order zero retains the original unweighted L2 pairing, component by component. -/
theorem zero_original_evaluation (u v : Family ι d r 0) :
    duality ι d r 0 0 u v = ∑' j,
      inner ℝ (completedWeakSlot d r 0 (zeroJetIndex d 0) (v j))
        (completedWeakSlot d r 0 (zeroJetIndex d 0) (u j)) := by
  rw [duality_pairing]
  apply tsum_congr
  intro j
  exact P046.Transpose.zero_pairing_original d r (u j) (v j)

end P053.PhysicalSequenceDual
