import I07I06FibreMaps
import KnotHolonomy.ContractRevision20261020.NativeNormalFrozenHodgeMatrix
import KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice

/-! The original full normal-cover Hodge coefficients as an operator on
actual alternating forms. The coefficient matrix, orientation, and domain
are the original ones; no self-duality or smoothness field is postulated. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped Topology ContDiff BigOperators Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalFullCoverHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverHodge NativeNormalFullCoverOrientation
open KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice

section Forms
universe v
variable (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

def coordinate (j : Fin 4) : Model 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap

def standardVector (j : Fin 4) : Model 4 := (EuclideanSpace.basisFun (Fin 4) ℝ) j

def pairBasis (k : Fin 6) : Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
  realCovectorWedge (coordinate (pairFirst k)) (coordinate (pairSecond k))

def pairLift (k : Fin 6) : W →L[ℝ] NativeAlternating 4 2 W :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (pairBasis k).smulRight w
      map_add' := by
        intro w u
        ext v
        simp only [ContinuousAlternatingMap.smulRight_apply, smul_add,
          ContinuousAlternatingMap.add_apply]
      map_smul' := by
        intro c w
        ext v
        change (pairBasis k v) • (c • w) = c • ((pairBasis k v) • w)
        exact smul_comm _ _ _ }

def coefficients : NativeAlternating 4 2 W →L[ℝ] (Fin 6 → W) :=
  ContinuousLinearMap.pi fun k =>
    ContinuousAlternatingMap.apply ℝ (Model 4) W
      ![standardVector (pairFirst k), standardVector (pairSecond k)]

def reconstruct : (Fin 6 → W) →L[ℝ] NativeAlternating 4 2 W :=
  ∑ k : Fin 6, (pairLift W k).comp (ContinuousLinearMap.proj k)

theorem coordinate_standardVector (i j : Fin 4) :
    coordinate i (standardVector j) = if i = j then 1 else 0 := by
  simp [coordinate, standardVector, EuclideanSpace.basisFun_apply]

theorem pairBasis_coefficient (k l : Fin 6) :
    pairBasis k ![standardVector (pairFirst l), standardVector (pairSecond l)] =
      if k = l then 1 else 0 := by
  rw [pairBasis, realCovectorWedge_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    coordinate_standardVector]
  fin_cases k <;> fin_cases l <;> norm_num [pairFirst, pairSecond]

theorem coefficients_reconstruct (u : Fin 6 → W) :
    coefficients W (reconstruct W u) = u := by
  funext l
  simp only [coefficients, reconstruct, ContinuousLinearMap.pi_apply,
    sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousAlternatingMap.apply_apply,
    ContinuousAlternatingMap.sum_apply]
  change (∑ k : Fin 6, (pairBasis k).smulRight (u k)
    ![standardVector (pairFirst l), standardVector (pairSecond l)]) = u l
  simp [ContinuousAlternatingMap.smulRight_apply, pairBasis_coefficient]

theorem reconstruct_coefficients (T : NativeAlternating 4 2 W) :
    reconstruct W (coefficients W T) = T := by
  apply actualTwoForm_eq_of_basis_pairs (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  intro k
  exact congrFun (coefficients_reconstruct W (coefficients W T)) k

theorem coefficients_injective : Function.Injective (coefficients W) := by
  intro A B h
  calc
    A = reconstruct W (coefficients W A) := (reconstruct_coefficients W A).symm
    _ = reconstruct W (coefficients W B) := congrArg (reconstruct W) h
    _ = B := reconstruct_coefficients W B

end Forms

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)

theorem signedPair_square (z : Model 4) :
    (actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z •
      nativeHodgePairMatrix) *
      (actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z •
      nativeHodgePairMatrix) = 1 := by
  apply nativeCoefficientMatrixAction_ext
  intro u
  rw [nativeCoefficientMatrixAction_mul, nativeCoefficientMatrixAction_smul,
    nativeCoefficientMatrixAction_smul, nativeHodgePairMatrix_action,
    nativeHodgePairMatrix_action, nativeCoefficientMatrixAction_one]
  funext k
  simp only [Pi.smul_apply, smul_smul]
  rw [← pow_two, actualNormalFullCoverOrientationSign_sq, one_smul]
  exact congrFun (actualTwoFormCoefficientHodge_twice u) k

theorem originalMatrix_square (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    nativeActualNormalHodgeMatrix S s z * nativeActualNormalHodgeMatrix S s z = 1 := by
  let L := nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z)
  let B := nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z)
  let Q := actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z •
    nativeHodgePairMatrix
  let H := nativeActualNormalHodgeMatrix S s z
  have hBL : B * L = 1 := nativeExteriorTwoMatrix_inverse _ _
    (nativeNormalFrozenFrame_matrix_inverse S s z hz).1
  have hLH : L * H = Q * L := nativeNormalFrozenHodgeMatrix_intertwining S s z hz
  have hQQ : Q * Q = 1 := signedPair_square S s z
  change H * H = 1
  calc
    H * H = B * (L * (H * H)) := by rw [← Matrix.mul_assoc, hBL, Matrix.one_mul]
    _ = B * ((L * H) * H) := by rw [Matrix.mul_assoc L]
    _ = B * ((Q * L) * H) := by rw [hLH]
    _ = B * (Q * (L * H)) := by rw [Matrix.mul_assoc Q]
    _ = B * (Q * (Q * L)) := by rw [hLH]
    _ = B * ((Q * Q) * L) := by rw [Matrix.mul_assoc Q]
    _ = 1 := by rw [hQQ, Matrix.one_mul, hBL]

section Operator
universe v
variable (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The full-cover operator uses exactly the original six-by-six coefficients. -/
def star (z : Model 4) : NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W :=
  ∑ k : Fin 6, ∑ l : Fin 6,
    actualNormalCoverHodgeCoefficient S s z k l •
      ((pairLift W k).comp
        (ContinuousAlternatingMap.apply ℝ (Model 4) W
          ![standardVector (pairFirst l), standardVector (pairSecond l)]))

theorem star_eq_reconstruct_action (z : Model 4) (T : NativeAlternating 4 2 W) :
    star S s W z T = reconstruct W
      (nativeCoefficientMatrixAction (nativeActualNormalHodgeMatrix S s z)
        (coefficients W T)) := by
  simp only [star, reconstruct, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.apply_apply, ContinuousLinearMap.proj_apply,
    nativeCoefficientMatrixAction, map_sum, map_smul, coefficients,
    ContinuousLinearMap.pi_apply, nativeActualNormalHodgeMatrix]

theorem coefficients_star (z : Model 4) (T : NativeAlternating 4 2 W) :
    coefficients W (star S s W z T) =
      nativeCoefficientMatrixAction (nativeActualNormalHodgeMatrix S s z)
        (coefficients W T) := by
  rw [star_eq_reconstruct_action, coefficients_reconstruct]

theorem star_involution (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : NativeAlternating 4 2 W) : star S s W z (star S s W z T) = T := by
  rw [star_eq_reconstruct_action, coefficients_star,
    ← nativeCoefficientMatrixAction_mul, originalMatrix_square S s z hz,
    nativeCoefficientMatrixAction_one, reconstruct_coefficients]

theorem star_smooth (hS : S.GeometryConditions) :
    ContDiffOn ℝ ∞ (star S s W)
      (uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let : IsBoundedSMul ℝ (NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W)
  apply ContDiffOn.sum
  intro k hk
  apply ContDiffOn.sum
  intro l hl
  exact (actualNormalCoverHodgeCoefficient_contDiffOn S hS s k l).smul_const _

omit [FiniteDimensional ℝ W] in
theorem coefficients_coverPullback
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (T : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ] W)
    (k : Fin 6) :
    coefficients W (T.compContinuousLinearMap (coverTangent nu (S.atlas.charts s).chart z)) k =
      actualTwoFormFrameCoefficient T
        (fun i => coverTangent nu (S.atlas.charts s).chart z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) k := by
  change T (fun j : Fin 2 => coverTangent nu (S.atlas.charts s).chart z
    (![standardVector (pairFirst k), standardVector (pairSecond k)] j)) =
      T ![coverTangent nu (S.atlas.charts s).chart z (standardVector (pairFirst k)),
        coverTangent nu (S.atlas.charts s).chart z (standardVector (pairSecond k))]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Off the axis this full-cover extension is exactly the original physical
Hodge operator, pulled back by the differential of the same uniformizer. -/
theorem star_coverPullback (hS : S.GeometryConditions)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (T : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ] W) :
    star S s W z.val
      (T.compContinuousLinearMap (coverTangent nu (S.atlas.charts s).chart z)) =
      (ASDGeometry.hodgeAt S.completion S.metricData.metric
        (coverPoint nu (S.atlas.charts s).chart z) T).compContinuousLinearMap
          (coverTangent nu (S.atlas.charts s).chart z) := by
  apply coefficients_injective W
  rw [coefficients_star]
  funext k
  simp only [nativeCoefficientMatrixAction, nativeActualNormalHodgeMatrix,
    coefficients_coverPullback]
  exact (actualHodgeAt_coverCoefficients S hS s z T k).symm

end Operator

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalFullCoverHodge
