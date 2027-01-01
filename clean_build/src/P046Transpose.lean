import SignedFourier
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Topology InnerProductSpace
open MeasureTheory
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.FourierWeightedReal P038.NegativeFourierDual P038.SignedFourier

namespace P046.Transpose

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

/-- Real pairing of the actual E08 coordinates. Its distributional uses below
always have opposite signed orders. Keeping both indices explicit avoids any
transport of the original graph/dual carriers by definitional type equality. -/
def realPair (d r : ℕ) (s t : ℤ) (u : Chart d r s) (v : Chart d r t) : ℝ :=
  inner ℝ (coordinates d r t v) (coordinates d r s u)

def pairing (d r : ℕ) (s : ℤ) (u : Chart d r s) (v : Chart d r (-s)) : ℝ :=
  realPair d r s (-s) u v

/-- At negative order this is literally evaluation by the original StrongDual,
not a newly postulated pairing on an auxiliary completion. -/
theorem negative_original_evaluation (d r m : ℕ)
    (T : Chart d r (.negSucc m)) (v : SchwartzGraphCompletion d r (m+1)) :
    realPair d r (.negSucc m) ((m+1 : ℕ) : ℤ) T v =
      (show Negative d r (m+1) from T) v := by
  change inner ℝ (realSpectrumEquiv d r (m+1) v) (realDualEquiv d r (m+1) T) =
    (show Negative d r (m+1) from T) v
  rw [real_inner_comm]
  exact representative_pairing d r (m+1) T v

theorem negative_original_schwartz (d r m : ℕ)
    (T : Chart d r (.negSucc m)) (f : SchwartzGraphCore d r (m+1)) :
    realPair d r (.negSucc m) ((m+1 : ℕ) : ℤ) T
      (f : SchwartzGraphCompletion d r (m+1)) =
      inner ℝ (realDualEquiv d r (m+1) T) (weightedCore d r (m+1) f) := by
  rw [negative_original_evaluation]
  exact originalSchwartz_distribution_readback d r (m+1) T f

theorem negative_original_real_test_readback (d r m : ℕ)
    (T : Chart d r (.negSucc m)) (f : SchwartzGraphCore d r (m+1)) :
    realPair d r (.negSucc m) ((m+1 : ℕ) : ℤ) T
      (f : SchwartzGraphCompletion d r (m+1)) =
      inner ℝ ((realSpectrumFourier d r).symm (coordinates d r (.negSucc m) T))
        ((realSpectrumFourier d r).symm (weightedCore d r (m+1) f)) := by
  rw [negative_original_evaluation]
  exact negative_original_test_readback d r m T f

theorem positive_original_evaluation (d r m : ℕ)
    (u : SchwartzGraphCompletion d r (m+1)) (T : Chart d r (.negSucc m)) :
    realPair d r ((m+1 : ℕ) : ℤ) (.negSucc m) u T =
      (show Negative d r (m+1) from T) u :=
  representative_pairing d r (m+1) T u

/-- Order zero uses precisely the original unweighted E08 Fourier isometry. -/
theorem zero_coordinates_original (d r : ℕ) (u : Chart d r 0) :
    coordinates d r 0 u =
      realSpectrumFourier d r (completedWeakSlot d r 0 (zeroJetIndex d 0) u) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [weightedCompletion_ae d r 0 u] with ξ hξ
  change (weightedCompletion d r 0 u).val ξ =
    realCoefficientFourier d r (completedWeakSlot d r 0 (zeroJetIndex d 0) u) ξ
  simpa only [P038.FourierWeightedReal.weight, pow_zero, one_smul] using hξ

theorem zero_pairing_original (d r : ℕ) (u v : Chart d r 0) :
    realPair d r 0 0 u v =
      inner ℝ (completedWeakSlot d r 0 (zeroJetIndex d 0) v)
        (completedWeakSlot d r 0 (zeroJetIndex d 0) u) := by
  unfold realPair
  rw [zero_coordinates_original, zero_coordinates_original]
  exact (realSpectrumFourier d r).inner_map_map _ _

/-- The E22 map in the one required order, -s-1 -> -s, written in the SAME
real E08 coordinates. Source/target ranks remain distinct. -/
def coordinateOperator (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s)) :
    realSpectrum d r →L[ℝ] realSpectrum d r' :=
  (coordinates d r' (-s)).toContinuousLinearMap.comp
    (T.comp (coordinates d r (-s-1)).symm.toContinuousLinearMap)

/-- The real test transpose, with reversed fibres, is constructed by Riesz on
the actual E08 real sector and returned to the literal signed completion. -/
def transpose (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s)) :
    Chart d r' s →L[ℝ] Chart d r (s+1) :=
  (coordinates d r (s+1)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.adjoint (coordinateOperator d r r' s T)).comp
      (coordinates d r' s).toContinuousLinearMap)

theorem transpose_coordinates (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s)) (u : Chart d r' s) :
    coordinates d r (s+1) (transpose d r r' s T u) =
      ContinuousLinearMap.adjoint (coordinateOperator d r r' s T) (coordinates d r' s u) := by
  simp only [transpose, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

theorem coordinateOperator_original (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s)) (v : Chart d r (-s-1)) :
    coordinateOperator d r r' s T (coordinates d r (-s-1) v) =
      coordinates d r' (-s) (T v) := by
  simp only [coordinateOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

/-- Exact real test duality at the correct adjacent signed orders. -/
theorem transpose_test_duality (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s))
    (u : Chart d r' s) (v : Chart d r (-s-1)) :
    realPair d r (s+1) (-s-1) (transpose d r r' s T u) v =
      realPair d r' s (-s) u (T v) := by
  unfold realPair
  rw [transpose_coordinates, ContinuousLinearMap.adjoint_inner_right,
    coordinateOperator_original]

theorem transpose_unique (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s))
    (A : Chart d r' s →L[ℝ] Chart d r (s+1))
    (hA : ∀ u v, realPair d r (s+1) (-s-1) (A u) v =
      realPair d r' s (-s) u (T v)) : A = transpose d r r' s T := by
  ext u
  apply (coordinates d r (s+1)).injective
  apply ext_inner_left ℝ
  intro z
  obtain ⟨v,rfl⟩ := (coordinates d r (-s-1)).surjective z
  exact (hA u v).trans (transpose_test_duality d r r' s T u v).symm

/-- Boundedness is inherited from an actual E22 bounded map, not a gain
premise on its transpose. This is a literal continuous linear map estimate. -/
theorem transpose_gain_bound (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s)) (u : Chart d r' s) :
    ‖transpose d r r' s T u‖ ≤ ‖transpose d r r' s T‖ * ‖u‖ :=
  (transpose d r r' s T).le_opNorm u

theorem coordinateOperator_bound (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s)) :
    ‖coordinateOperator d r r' s T‖ ≤
      forwardBound (-s) * ‖T‖ * inverseBound (-s-1) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (forwardBound_nonneg _) (norm_nonneg _))
      (inverseBound_nonneg _))
  intro z
  have hin := (coordinate_bounds d r (-s-1) ((coordinates d r (-s-1)).symm z)).2
  rw [(coordinates d r (-s-1)).apply_symm_apply] at hin
  change ‖coordinates d r' (-s) (T ((coordinates d r (-s-1)).symm z))‖ ≤ _
  calc
    _ ≤ forwardBound (-s) * ‖T ((coordinates d r (-s-1)).symm z)‖ :=
      (coordinate_bounds d r' (-s) _).1
    _ ≤ forwardBound (-s) * (‖T‖ * ‖(coordinates d r (-s-1)).symm z‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (forwardBound_nonneg _)
    _ ≤ forwardBound (-s) * (‖T‖ * (inverseBound (-s-1) * ‖z‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hin (norm_nonneg _)) (forwardBound_nonneg _)
    _ = _ := by ring

/-- The quantitative one-order transpose gain in the original graph norms.
Every norm-equivalence factor is the already proved E10/E11 factor. -/
theorem transpose_norm_bound (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s)) (u : Chart d r' s) :
    ‖transpose d r r' s T u‖ ≤
      (inverseBound (s+1) * forwardBound (-s) * ‖T‖ *
        inverseBound (-s-1) * forwardBound s) * ‖u‖ := by
  have hout := (coordinate_bounds d r (s+1) (transpose d r r' s T u)).2
  rw [transpose_coordinates] at hout
  have hnorm : ‖ContinuousLinearMap.adjoint (coordinateOperator d r r' s T)‖ =
      ‖coordinateOperator d r r' s T‖ := LinearIsometryEquiv.norm_map _ _
  calc
    _ ≤ inverseBound (s+1) *
        ‖ContinuousLinearMap.adjoint (coordinateOperator d r r' s T) (coordinates d r' s u)‖ := hout
    _ ≤ inverseBound (s+1) *
        (‖ContinuousLinearMap.adjoint (coordinateOperator d r r' s T)‖ * ‖coordinates d r' s u‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inverseBound_nonneg _)
    _ = inverseBound (s+1) *
        (‖coordinateOperator d r r' s T‖ * ‖coordinates d r' s u‖) := by rw [hnorm]
    _ ≤ inverseBound (s+1) *
        ((forwardBound (-s) * ‖T‖ * inverseBound (-s-1)) *
          (forwardBound s * ‖u‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (coordinateOperator_bound d r r' s T)
          (coordinate_bounds d r' s u).1 (norm_nonneg _)
          (mul_nonneg (mul_nonneg (forwardBound_nonneg _) (norm_nonneg _))
            (inverseBound_nonneg _))) (inverseBound_nonneg _)
    _ = _ := by ring

theorem duality_indices (s : ℤ) : (s+1)+(-s-1)=0 ∧ s+(-s)=0 := by omega

end P046.Transpose
