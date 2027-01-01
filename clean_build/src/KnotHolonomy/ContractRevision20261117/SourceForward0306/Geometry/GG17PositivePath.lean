import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PositiveLift
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckNeighborhood
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109
open SourceNativePositiveMeridianLift SourceActualCapNativeCoverTransition
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14

/-- Actual smoothness of the positive lifted curve, using the original
complex orthonormal normal-coordinate map and original native inclusion. -/
theorem actualPositiveNativeLift_contDiff (nu : ℕ) (z : Model 4) :
    ContDiff ℝ ∞ (actualPositiveNativeLift nu z) := by
  have ha : ContDiff ℝ ∞ (fun t : ℝ => 2*Real.pi*t/(nu:ℝ)) :=
    (contDiff_const.mul contDiff_id).div_const _
  have hc := Complex.ofRealCLM.contDiff.comp ha
  have he : ContDiff ℝ ∞ (fun t : ℝ =>
      Complex.exp (((2*Real.pi*t/(nu:ℝ)):ℝ)*Complex.I)) :=
    (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).comp (hc.mul contDiff_const)
  have hn : ContDiff ℝ ∞ (fun t : ℝ => nativePositiveLiftValue nu (normalProjection z) t) := by
    change ContDiff ℝ ∞ (fun t : ℝ => Complex.orthonormalBasisOneI.repr
      (Complex.exp (((2*Real.pi*t/(nu:ℝ)):ℝ)*Complex.I)*
        KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM (normalProjection z)))
    exact Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
      (he.mul contDiff_const)
  exact contDiff_const.add (normalInclusion.contDiff.comp hn)

theorem original_normalProjection_inclusion (v : E2) : normalProjection (normalInclusion v)=v := by
  ext i
  fin_cases i <;> simp [normalProjection,normalInclusion,
    EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply]

theorem original_tangentialProjection_normalInclusion (v : E2) :
    tangentialProjection (normalInclusion v)=0 := by
  ext i
  fin_cases i <;> simp [tangentialProjection,normalInclusion,
    EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply]

def axisNormalClock : E2 →L[ℝ] (Fin 4 → ℝ) :=
  nativeClockCLE.toContinuousLinearMap.comp normalInclusion

/-- An internally chosen positive normal radius whose WHOLE closed rotating
normal disk stays inside the actual produced native box. -/
def axisNormalRadius (δ : ℝ) : ℝ := δ/(2*(‖axisNormalClock‖+1))

theorem axisNormalRadius_pos {δ : ℝ} (hδ : 0<δ) : 0<axisNormalRadius δ := by
  dsimp [axisNormalRadius]
  positivity

theorem axisNormalRadius_op_bound {δ : ℝ} (hδ : 0<δ) :
    ‖axisNormalClock‖*axisNormalRadius δ<δ := by
  have hn := norm_nonneg axisNormalClock
  have hp := axisNormalRadius_pos hδ
  have hd : 0<2*(‖axisNormalClock‖+1) := by positivity
  have he : 2*(‖axisNormalClock‖+1)*axisNormalRadius δ=δ := by
    unfold axisNormalRadius
    field_simp
  nlinarith

theorem closed_normal_disk_in_native_box (z : Model 4) {δ : ℝ} (hδ : 0<δ)
    (v : E2) (hv : ‖v‖≤axisNormalRadius δ) :
    z+normalInclusion v∈fixedNativeBox z δ := by
  refine ⟨nativeClockCLE (normalInclusion v),?_,?_⟩
  · change nativeClockCLE (normalInclusion v)∈Metric.ball (0:Fin 4→ℝ) δ
    rw [Metric.mem_ball,dist_zero_right]
    have hb := (axisNormalClock.le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg axisNormalClock))
    exact hb.trans_lt (axisNormalRadius_op_bound hδ)
  · change z+nativeClockCLE.symm (nativeClockCLE (normalInclusion v))=z+normalInclusion v
    rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Express the SAME positive lift as a normal slice through an axis centre. -/
theorem actualPositiveNativeLift_axis_slice (nu : ℕ) (z : Model 4)
    (hz : normalProjection z=0) (v : E2) (t : ℝ) :
    actualPositiveNativeLift nu (z+normalInclusion v) t =
      z+normalInclusion (nativePositiveLiftValue nu v t) := by
  have ht : tangentialProjection z=z := by
    simpa only [hz,map_zero,add_zero] using original_native_decomposition z
  simp only [actualPositiveNativeLift,map_add,original_normalProjection_inclusion,
    original_tangentialProjection_normalInclusion,hz,zero_add,add_zero,ht]

theorem actualPositiveNativeLift_stays_in_box (nu : ℕ) (z : Model 4)
    (hz : normalProjection z=0) {δ : ℝ} (hδ : 0<δ)
    (v : E2) (hv : ‖v‖≤axisNormalRadius δ) (t : ℝ) :
    actualPositiveNativeLift nu (z+normalInclusion v) t∈fixedNativeBox z δ := by
  rw [actualPositiveNativeLift_axis_slice nu z hz]
  apply closed_normal_disk_in_native_box z hδ
  rw [nativePositiveLiftValue_norm]
  exact hv

/-- The literal original normal uniformizing coordinates send the lifted
curve to the positively oriented original normal loop in the SAME chart. -/
theorem actualPositiveNativeLift_uniformizing_coordinates (nu : ℕ) (hnu : 0<nu)
    (z : Model 4) (hz : normalProjection z=0) (v : E2) (t : unitInterval) :
    normalUniformizingCoordinates nu (actualPositiveNativeLift nu (z+normalInclusion v) t.val)=
      z+normalInclusion (nativePositiveNormalLoop
        (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu v) t) := by
  have ht : tangentialProjection z=z := by
    simpa only [hz,map_zero,add_zero] using original_native_decomposition z
  rw [actualPositiveNativeLift_axis_slice nu z hz]
  simp only [normalUniformizingCoordinates,map_add,original_normalProjection_inclusion,
    original_tangentialProjection_normalInclusion,hz,zero_add,add_zero,ht]
  rw [show KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu
      (nativePositiveLiftValue nu v t.val)=nativePositiveNormalLoop
        (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu v) t from
    nativePositiveMeridianLift_projection nu hnu v t]

/-- The small positive meridian is actually nontrivial in the normal disk;
its radius is produced, not an extra prescribed SOURCE parameter. -/
theorem exists_nonzero_small_normal {δ : ℝ} (hδ : 0<δ) :
    ∃ v : E2, v≠0 ∧ ‖v‖≤axisNormalRadius δ := by
  let r := axisNormalRadius δ/2
  have hr : 0<r := half_pos (axisNormalRadius_pos hδ)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  refine ⟨r • e,?_,?_⟩
  · intro hz
    have h := congrArg norm hz
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,he,mul_one,norm_zero] at h
    exact hr.ne' h
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,he,mul_one]
    dsimp [r]
    linarith [axisNormalRadius_pos hδ]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveNativeLift_contDiff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveNativeLift_stays_in_box
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveNativeLift_uniformizing_coordinates
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.exists_nonzero_small_normal
