import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
import KnotHolonomy.ProofExecution20261113.OriginalCompletedSeamFacesCancelWithTheirActualChartSigns

noncomputable section
open Set Function Filter Bundle Manifold Module MeasureTheory
open scoped Topology ContDiff Manifold Bundle BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCompletedSeamFacesCancelWithTheirActualChartSigns
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer.OverlapSupport
universe u
local notation "E4" => Model 4
local notation "I4" => 𝓘(ℝ, E4)
open private frameSet frameSet_open frameColumn frameColumn_smoothOn frameForward_smoothAt actualFrame
 globalize_original_section smoothOriginalSection_surjective_at gamma gammaForm original_connection_frame_formula from
 KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private originalInverseChart originalNativeFrameOpen_open originalInverseChart_smooth_on_actual_frame
 originalInverseChart_derivative nativeMatrixOnEnd nativeMatrixOnEnd_value nativeMatrixOnEnd_mul
 nativeModelFiberBasis originalNativeMatrixColumn_smooth from
 KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private native_transition_smooth actual_tangential_transition_jacobian_ne_zero from
 KnotHolonomy.ProofExecution20261113.OriginalCompletedSeamFacesCancelWithTheirActualChartSigns
open private reference_native_connection_in_frame referenceFrameCoefficient referenceFrameRealCoefficient frameRead from
 KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

section ExactChart
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- The actual regular meeting domain. This is a restriction of the original
chart at `a` by the actual source and actual frame at `b`. -/
def originalTwoNativeFrameOpen (a b : ASDGeometry.Complement G) : Set E4 :=
  originalNativeFrameOpen E a ∩
    originalInverseChart a ⁻¹' ((extChartAt I4 b).source ∩ frameSet E b)

def originalTwoNativeFrameQ (a b : ASDGeometry.Complement G) : E4 → E4 :=
  extChartAt I4 b ∘ originalInverseChart a

theorem original_two_frame_open (a b : ASDGeometry.Complement G) :
    IsOpen (originalTwoNativeFrameOpen E a b) := by
  exact ((continuousOn_extChartAt_symm (I := I4) a).mono inter_subset_left).isOpen_inter_preimage
    (originalNativeFrameOpen_open E a) ((isOpen_extChartAt_source b).inter (frameSet_open E b))

theorem original_two_frame_same_actual_point (a b : ASDGeometry.Complement G) :
    EqOn (originalInverseChart b ∘ originalTwoNativeFrameQ a b)
      (originalInverseChart a) (originalTwoNativeFrameOpen E a b) := by
  intro x hx
  exact (extChartAt I4 b).left_inv hx.2.1

theorem original_two_frame_q_maps (a b : ASDGeometry.Complement G) :
    MapsTo (originalTwoNativeFrameQ a b) (originalTwoNativeFrameOpen E a b)
      (originalTwoNativeFrameOpen E b a) := by
  intro x hx
  have hb : originalInverseChart b (originalTwoNativeFrameQ a b x) =
      originalInverseChart a x := original_two_frame_same_actual_point E a b hx
  refine ⟨⟨(extChartAt I4 b).map_source hx.2.1,?_⟩,?_⟩
  · change originalInverseChart b (originalTwoNativeFrameQ a b x) ∈ frameSet E b
    rw [hb]
    exact hx.2.2
  · change originalInverseChart b (originalTwoNativeFrameQ a b x) ∈
      (extChartAt I4 a).source ∩ frameSet E a
    rw [hb]
    exact ⟨(extChartAt I4 a).map_target hx.1.1,hx.1.2⟩

theorem original_two_frame_q_smooth (a b : ASDGeometry.Complement G) :
    ContDiffOn ℝ ∞ (originalTwoNativeFrameQ a b) (originalTwoNativeFrameOpen E a b) := by
  have he : originalTwoNativeFrameQ a b = nativeTangentialTransition (n := 4) a b := by
    simp [originalTwoNativeFrameQ,originalInverseChart,nativeTangentialTransition,
      extChartAt,OpenPartialHomeomorph.extend,Function.comp_def]
  rw [he]
  apply (native_transition_smooth a b).mono
  intro x hx
  simpa [nativeChartOverlap,originalInverseChart,extChartAt,OpenPartialHomeomorph.extend,Function.comp_def] using
      And.intro hx.1.1 hx.2.1

theorem original_two_frame_q_chain (a b : ASDGeometry.Complement G) (x : E4)
    (hx : x ∈ originalTwoNativeFrameOpen E a b) :
    let q := originalTwoNativeFrameQ a b
    let Da := mfderiv I4 (𝓡 4) (originalInverseChart a) x
    let Db := mfderiv I4 (𝓡 4) (originalInverseChart b) (q x)
    Db.comp (fderiv ℝ q x) = Da := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Q := originalTwoNativeFrameQ a b
  have hO := original_two_frame_open E a b
  have hy := (original_two_frame_q_maps E a b) hx
  have hQB := ((original_two_frame_q_smooth E a b x hx).contDiffAt (hO.mem_nhds hx))
  have hQ : MDifferentiableAt I4 I4 Q x :=
    ((contMDiffAt_iff_contDiffAt).mpr hQB).mdifferentiableAt (by simp)
  have hB := (((originalInverseChart_smooth_on_actual_frame E b) (Q x) hy.1).contMDiffAt
    ((originalNativeFrameOpen_open E b).mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hEq : originalInverseChart b ∘ Q =ᶠ[𝓝 x] originalInverseChart a := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact original_two_frame_same_actual_point E a b hy
  have z := hEq.mfderiv_eq (I := I4) (I' := 𝓡 4)
  rw [mfderiv_comp x hB hQ,mfderiv_eq_fderiv] at z
  exact z

end ExactChart

section ActualNativeRankFrame
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

private def frameEndAt (a b q : ASDGeometry.Complement G) : ASDAdjoint.EndModel :=
  (actualFrame E a q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (actualFrame E b q).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- a model coordinate from the b model coordinate, at the same physical point. -/
def originalTwoNativeFrameG (a b : ASDGeometry.Complement G) (x : E4) : RankMatrix :=
  nativeMatrixOnEnd (frameEndAt E a b (originalInverseChart a x))

/-- Inverse at the same physical point, not at a different chart value. -/
def originalTwoNativeFrameH (a b : ASDGeometry.Complement G) (x : E4) : RankMatrix :=
  nativeMatrixOnEnd (frameEndAt E b a (originalInverseChart a x))

private theorem nativeMatrixOnEnd_oneB2802 : nativeMatrixOnEnd (1 : ASDAdjoint.EndModel) = 1 := by
  rw [nativeMatrixOnEnd_value]
  exact LinearMap.toMatrix_id _

theorem original_two_frame_inverse_rows (a b : ASDGeometry.Complement G) (x : E4) :
    originalTwoNativeFrameG E a b x * originalTwoNativeFrameH E a b x = 1 ∧
    originalTwoNativeFrameH E a b x * originalTwoNativeFrameG E a b x = 1 := by
  let q := originalInverseChart a x
  have h₁ : frameEndAt E a b q * frameEndAt E b a q = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change actualFrame E a q ((actualFrame E b q).symm
      (actualFrame E b q ((actualFrame E a q).symm v))) = v
    simp only [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  have h₂ : frameEndAt E b a q * frameEndAt E a b q = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change actualFrame E b q ((actualFrame E a q).symm
      (actualFrame E a q ((actualFrame E b q).symm v))) = v
    simp only [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  constructor
  · change nativeMatrixOnEnd (frameEndAt E a b q) * nativeMatrixOnEnd (frameEndAt E b a q) = 1
    rw [← nativeMatrixOnEnd_mul,h₁,nativeMatrixOnEnd_oneB2802]
  · change nativeMatrixOnEnd (frameEndAt E b a q) * nativeMatrixOnEnd (frameEndAt E a b q) = 1
    rw [← nativeMatrixOnEnd_mul,h₂,nativeMatrixOnEnd_oneB2802]

private def singleNativeRankColumn (j : Fin 2) : SU2Model →L[ℝ] RankMatrix :=
  (({
    toFun := fun v i k => if k = j then v i else 0
    map_add' := by
      intro x y
      ext i k
      by_cases h : k = j <;> simp [h]
    map_smul' := by
      intro c v
      ext i k
      by_cases h : k = j <;> simp [h]
  } : SU2Model →ₗ[ℂ] RankMatrix).restrictScalars ℝ).toContinuousLinearMap

private theorem nativeMatrixOnEnd_entryB2802 (T : ASDAdjoint.EndModel) (i j : Fin 2) :
    nativeMatrixOnEnd T i j = (T (nativeModelFiberBasis j)) i := by
  simp only [nativeMatrixOnEnd_value,LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,nativeModelFiberBasis,
    EuclideanSpace.basisFun_repr]
  rfl

private theorem smooth_frameEnd_between_original_frames (a b c : ASDGeometry.Complement G)
    (U : Set E4) (hU : IsOpen U)
    (hφ : ContMDiffOn I4 (𝓡 4) ∞ (originalInverseChart c) U)
    (hA : MapsTo (originalInverseChart c) U (frameSet E a))
    (hB : MapsTo (originalInverseChart c) U (frameSet E b)) :
    ContDiffOn ℝ ∞ (fun x => nativeMatrixOnEnd (frameEndAt E a b (originalInverseChart c x))) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let φ := originalInverseChart c
  let v := fun (j : Fin 2) x => actualFrame E a (φ x) (frameColumn E b j (φ x))
  have hCols (j : Fin 2) : ContDiffOn ℝ ∞ (v j) U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hcol := ((frameColumn_smoothOn E b j) (φ x) (hB hx)).contMDiffAt
      ((frameSet_open E b).mem_nhds (hB hx))
    have hfr := frameForward_smoothAt E a (φ x) (hA hx) (frameColumn E b j) ∞ le_rfl hcol
    exact (contMDiffAt_iff_contDiffAt).mp (hfr.comp x ((hφ x hx).contMDiffAt (hU.mem_nhds hx)))
  have he : (fun x => nativeMatrixOnEnd (frameEndAt E a b (φ x))) =
      fun x => ∑ j : Fin 2, singleNativeRankColumn j (v j x) := by
    funext x
    ext i j
    rw [nativeMatrixOnEnd_entryB2802]
    change v j x i = (∑ k : Fin 2, singleNativeRankColumn k (v k x)) i j
    rw [Matrix.sum_apply]
    change v j x i = (∑ k : Fin 2, (if j = k then v k x i else 0))
    simp
  rw [he]
  exact ContDiffOn.sum (fun j _ => (singleNativeRankColumn j).contDiff.comp_contDiffOn (hCols j))

theorem original_two_frame_g_and_h_smooth (a b : ASDGeometry.Complement G) :
    ContDiffOn ℝ ∞ (originalTwoNativeFrameG E a b) (originalTwoNativeFrameOpen E a b) ∧
    ContDiffOn ℝ ∞ (originalTwoNativeFrameH E a b) (originalTwoNativeFrameOpen E a b) := by
  let O := originalTwoNativeFrameOpen E a b
  have hO := original_two_frame_open E a b
  have hφ := (originalInverseChart_smooth_on_actual_frame E a).mono (show O ⊆ originalNativeFrameOpen E a from inter_subset_left)
  have ha : MapsTo (originalInverseChart a) O (frameSet E a) := fun _ hx => hx.1.2
  have hb : MapsTo (originalInverseChart a) O (frameSet E b) := fun _ hx => hx.2.2
  exact ⟨smooth_frameEnd_between_original_frames E a b a O hO hφ ha hb,
    smooth_frameEnd_between_original_frames E b a a O hO hφ hb ha⟩

end ActualNativeRankFrame

section TheActualConnectionLaw
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

open private coordinateConnection from
 KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

private def applyNativeMatrixColumn (j : Fin 2) : RankMatrix →L[ℝ] SU2Model :=
  (({
    toFun := fun M =>
      (LinearMap.toMatrix nativeModelFiberBasis.toBasis nativeModelFiberBasis.toBasis).symm M
        (nativeModelFiberBasis j)
    map_add' := by intro M N; simp
    map_smul' := by intro c M; simp
  } : RankMatrix →ₗ[ℂ] SU2Model).restrictScalars ℝ).toContinuousLinearMap

private theorem applyNativeMatrixColumn_matrix (j : Fin 2) (U : ASDAdjoint.EndModel) :
    applyNativeMatrixColumn j (nativeMatrixOnEnd U) = U (nativeModelFiberBasis j) := by
  change (LinearMap.toMatrix nativeModelFiberBasis.toBasis nativeModelFiberBasis.toBasis).symm
    (nativeMatrixOnEnd U) (nativeModelFiberBasis j) = _
  rw [nativeMatrixOnEnd_value,LinearEquiv.symm_apply_apply]
  rfl

private theorem native_matrix_eq_of_action_on_the_two_columns {M N : RankMatrix}
    (h : ∀ j, applyNativeMatrixColumn j M = applyNativeMatrixColumn j N) : M = N := by
  apply (LinearMap.toMatrix nativeModelFiberBasis.toBasis nativeModelFiberBasis.toBasis).symm.injective
  apply nativeModelFiberBasis.toBasis.ext
  intro j
  exact h j

/-- One evaluation of the actual coordinate action in the original a-frame.
Only the genuine chart derivative, not a separate specified vector field,
chooses the physical tangent direction. -/
private theorem original_reference_read_at_actual_chart_direction
    (A : ASDConfiguration.SmoothSU2Connection E) (a : ASDGeometry.Complement G)
    (x : E4) (hx : x ∈ originalNativeFrameOpen E a)
    (v : E4) (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
    let φ := originalInverseChart a
    let w := mfderiv I4 (𝓡 4) φ x v
    actualFrame E a (φ x) (A.val.val s (φ x) w) =
      fderiv ℝ (frameRead E a φ s) x v +
        referenceFrameCoefficient E A a φ x v (frameRead E a φ s x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let φ := originalInverseChart a
  let X : ASDConfiguration.VectorField (G := G) := fun _ =>
    mfderiv I4 (𝓡 4) φ x v
  have hφ := (((originalInverseChart_smooth_on_actual_frame E a) x hx).contMDiffAt
    ((originalNativeFrameOpen_open E a).mem_nhds hx)).mdifferentiableAt (by simp)
  have hInv := originalInverseChart_derivative a x hx.1
  have hX : _root_.VectorField.mpullback I4 (𝓡 4) φ X x = v := by
    change (mfderiv I4 (𝓡 4) φ x).inverse ((mfderiv I4 (𝓡 4) φ x) v) = v
    exact hInv.inverse_apply_eq.mpr rfl
  have h := reference_native_connection_in_frame E A a φ x hx.2 hφ hInv X s hs.contMDiffOn
  unfold coordinateConnection at h
  rw [hX] at h
  exact h

private theorem pull_of_original_rank_columns_is_the_actual_linear_coefficient
    (A : ASDConfiguration.SmoothSU2Connection E) (b : ASDGeometry.Complement G)
    (y v : E4) :
    (∑ j : Fin 4, v j • originalNativeMatrixColumn E A b j y) =
      nativeMatrixOnEnd (referenceFrameCoefficient E A b (originalInverseChart b) y v) := by
  let T := referenceFrameCoefficient E A b (originalInverseChart b) y
  have hb : v = ∑ j : Fin 4, v j • rbasis j := by
    simpa only [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,rbasis] using
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v).symm
  have h := congrArg (fun w : E4 => nativeMatrixOnEnd (T w)) hb
  simpa only [map_sum,map_smul,originalNativeMatrixColumn,T] using h.symm

def originalTwoNativeFramePull (a b : ASDGeometry.Complement G)
    (C : RankForm) (i : Fin 4) (x : E4) : RankMatrix :=
  ∑ j : Fin 4, (fderiv ℝ (originalTwoNativeFrameQ a b) x (rbasis i)) j •
    C j (originalTwoNativeFrameQ a b x)

/-- The product rule is a consequence of actual covariant derivative evaluation
on the one globalized native b-basis germ; there is no imposed matrix match. -/
theorem original_two_native_frames_connection_product_rule
    (A : ASDConfiguration.SmoothSU2Connection E)
    (a b : ASDGeometry.Complement G) (x : E4) (hx : x ∈ originalTwoNativeFrameOpen E a b) (i : Fin 4) :
    let g := originalTwoNativeFrameG E a b
    fderiv ℝ g x (rbasis i) + originalNativeMatrixColumn E A a i x * g x =
      g x * originalTwoNativeFramePull a b (originalNativeMatrixColumn E A b) i x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let φ := originalInverseChart a
  let φb := originalInverseChart b
  let Q := originalTwoNativeFrameQ a b
  let O := originalTwoNativeFrameOpen E a b
  let q := φ x
  let y := Q x
  let v := rbasis i
  let D := mfderiv I4 (𝓡 4) φ x
  let v' := fderiv ℝ Q x v
  let g := originalTwoNativeFrameG E a b
  let T := frameEndAt E a b q
  let Ta := referenceFrameCoefficient E A a φ x v
  let Tb := referenceFrameCoefficient E A b φb y v'
  have hq := original_two_frame_same_actual_point E a b hx
  have hEqPoint : φb y = q := hq
  have hN := original_two_frame_open E a b
  have hMap := original_two_frame_q_maps E a b hx
  have hChain := original_two_frame_q_chain E a b x hx
  have hvChain : mfderiv I4 (𝓡 4) φb y v' = D v :=
    congrArg (fun L : E4 →L[ℝ] E4 => L v) hChain
  have hgs := ((original_two_frame_g_and_h_smooth E a b).1 x hx).contDiffAt (hN.mem_nhds hx)
  have hga := hgs.differentiableAt (by simp)
  change fderiv ℝ g x v + nativeMatrixOnEnd Ta * nativeMatrixOnEnd T =
    nativeMatrixOnEnd T * originalTwoNativeFramePull a b (originalNativeMatrixColumn E A b) i x
  have hPull : originalTwoNativeFramePull a b (originalNativeMatrixColumn E A b) i x = nativeMatrixOnEnd Tb :=
    pull_of_original_rank_columns_is_the_actual_linear_coefficient E A b y v'
  rw [hPull,← nativeMatrixOnEnd_mul,← nativeMatrixOnEnd_mul]
  apply native_matrix_eq_of_action_on_the_two_columns
  intro j
  let e := nativeModelFiberBasis j
  obtain ⟨s,hs,he⟩ := globalize_original_section E (frameSet E b) (frameSet_open E b)
    (frameColumn E b j) (frameColumn_smoothOn E b j) q hx.2.2
  have hφAt := ((originalInverseChart_smooth_on_actual_frame E a x hx.1).contMDiffAt
     ((originalNativeFrameOpen_open E a).mem_nhds hx.1))
  have hcoinc : frameRead E a φ s =ᶠ[𝓝 x] fun z => applyNativeMatrixColumn j (g z) := by
    have hNφ : Tendsto φ (𝓝 x) (𝓝 q) := hφAt.continuousAt
    filter_upwards [hNφ.eventually he] with z hz
    change actualFrame E a (φ z) (s (φ z)) =
      applyNativeMatrixColumn j (nativeMatrixOnEnd (frameEndAt E a b (φ z)))
    rw [hz,applyNativeMatrixColumn_matrix]
    rfl
  have hder : fderiv ℝ (frameRead E a φ s) x v =
      applyNativeMatrixColumn j (fderiv ℝ g x v) := by
    rw [hcoinc.fderiv_eq]
    exact congrArg (fun L : E4 →L[ℝ] SU2Model => L v)
      ((applyNativeMatrixColumn j).hasFDerivAt.comp x hga.hasFDerivAt).fderiv
  have heA : frameRead E a φ s x = T e := by
    exact hcoinc.self_of_nhds.trans (applyNativeMatrixColumn_matrix j T)
  have ha := original_reference_read_at_actual_chart_direction E A a x hx.1 v s hs
  change actualFrame E a q (A.val.val s q (D v)) =
    fderiv ℝ (frameRead E a φ s) x v + Ta (frameRead E a φ s x) at ha
  rw [hder,heA] at ha
  have hbBasis : (fun p => actualFrame E b p (s p)) =ᶠ[𝓝 q] (fun _ => e) := by
    filter_upwards [he] with p hp
    rw [hp]
    change actualFrame E b p ((actualFrame E b p).symm e) = e
    exact (actualFrame E b p).apply_symm_apply e
  have hzero : mvfderiv (𝓡 4) (fun p => actualFrame E b p (s p)) q (D v) = 0 := by
    change mfderiv (𝓡 4) (𝓘(ℝ, SU2Model)) (fun p => actualFrame E b p (s p)) q (D v) = 0
    rw [hbBasis.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, SU2Model))]
    simp
  have hbAt : actualFrame E b q (s q) = e := hbBasis.self_of_nhds
  have hb : actualFrame E b q (A.val.val s q (D v)) =
       gamma E A b q (D v) e := by
    have h := original_connection_frame_formula E A b q hx.2.2 s hs.contMDiffOn (D v)
    change actualFrame E b q (A.val.val s q (D v)) =
      mvfderiv (𝓡 4) (fun p => actualFrame E b p (s p)) q (D v) +
        gamma E A b q (D v) (actualFrame E b q (s q)) at h
    simpa only [hzero,zero_add,hbAt] using h
  have hTb : Tb e = gamma E A b q (D v) e := by
    change gamma E A b (φb y) (mfderiv I4 (𝓡 4) φb y v') e = _
    calc
      gamma E A b (φb y) (mfderiv I4 (𝓡 4) φb y v') e =
          gamma E A b (φb y) (D v) e :=
        congrArg (fun w : E4 => gamma E A b (φb y) w e) hvChain
      _ = _ := congrArg (fun p : ASDGeometry.Complement G => gamma E A b p (D v) e) hEqPoint
  have hFinal : actualFrame E b q (A.val.val s q (D v)) = Tb e := hb.trans hTb.symm
  rw [map_add,applyNativeMatrixColumn_matrix,applyNativeMatrixColumn_matrix]
  change applyNativeMatrixColumn j (fderiv ℝ g x v) + Ta (T e) = T (Tb e)
  rw [← ha,← hFinal]
  change actualFrame E a q (A.val.val s q (D v)) =
    actualFrame E a q ((actualFrame E b q).symm
      (actualFrame E b q (A.val.val s q (D v))))
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem original_two_native_frames_connection_transform
    (A : ASDConfiguration.SmoothSU2Connection E)
    (a b : ASDGeometry.Complement G) (x : E4) (hx : x ∈ originalTwoNativeFrameOpen E a b) (i : Fin 4) :
    let g := originalTwoNativeFrameG E a b
    let h := originalTwoNativeFrameH E a b
    originalNativeMatrixColumn E A a i x =
      g x * originalTwoNativeFramePull a b (originalNativeMatrixColumn E A b) i x * h x -
        fderiv ℝ g x (rbasis i) * h x := by
  dsimp only
  have hIn := (original_two_frame_inverse_rows E a b x).1
  have hR := original_two_native_frames_connection_product_rule E A a b x hx i
  let Qa := originalNativeMatrixColumn E A a i x
  let gf := originalTwoNativeFrameG E a b x
  let hf := originalTwoNativeFrameH E a b x
  let P := originalTwoNativeFramePull a b (originalNativeMatrixColumn E A b) i x
  let dg := fderiv ℝ (originalTwoNativeFrameG E a b) x (rbasis i)
  have hg : dg + Qa * gf = gf * P := hR
  have hg' : Qa * gf = gf * P - dg := by
    apply eq_sub_of_add_eq
    simpa only [add_comm] using hg
  calc
    Qa = (Qa * gf) * hf := by rw [mul_assoc,show gf * hf = 1 from hIn,mul_one]
    _ = (gf * P - dg) * hf := congrArg (fun M => M * hf) hg'
    _ = gf * P * hf - dg * hf := sub_mul _ _ _

end TheActualConnectionLaw

def ExpectedB2802ActualNativeChartTriangle : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (a b : ASDGeometry.Complement G) (x : E4)
    (_ : x ∈ originalTwoNativeFrameOpen E a b),
    let q := originalTwoNativeFrameQ a b
    let Da := mfderiv I4 (𝓡 4) (originalInverseChart a) x
    let Db := mfderiv I4 (𝓡 4) (originalInverseChart b) (q x)
    Db.comp (fderiv ℝ q x) = Da


def ExpectedB2802SameOriginalPhysicalChartPoint : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (a b : ASDGeometry.Complement G),
    EqOn ((originalInverseChart b) ∘ (originalTwoNativeFrameQ a b))
      (originalInverseChart a) (originalTwoNativeFrameOpen E a b)

def ExpectedB2802BothSamePhysicalPointMatrixInverses : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (a b : ASDGeometry.Complement G) (x : E4),
    let g := originalTwoNativeFrameG E a b x
    let h := originalTwoNativeFrameH E a b x
    g * h = 1 ∧ h * g = 1

def ExpectedB2802BothActualNativeFrameMatricesSmooth : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (a b : ASDGeometry.Complement G),
    let U := originalTwoNativeFrameOpen E a b
    ContDiffOn ℝ ∞ (originalTwoNativeFrameG E a b) U ∧
      ContDiffOn ℝ ∞ (originalTwoNativeFrameH E a b) U

def ExpectedB2802ActualCartanProductDifferentiation : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (C : ASDConfiguration.SmoothSU2Connection E)
    (a b : ASDGeometry.Complement G) (x : E4), x ∈ originalTwoNativeFrameOpen E a b →
    ∀ i : Fin 4, let g := originalTwoNativeFrameG E a b
    fderiv ℝ g x (rbasis i) + originalNativeMatrixColumn E C a i x * g x =
      g x * originalTwoNativeFramePull a b (originalNativeMatrixColumn E C b) i x

def ExpectedB2802ActualNativeFrameChangeWithoutGaugeHypothesis : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (C : ASDConfiguration.SmoothSU2Connection E)
    (a b : ASDGeometry.Complement G) (x : E4), x ∈ originalTwoNativeFrameOpen E a b →
    ∀ i : Fin 4,
    let g := originalTwoNativeFrameG E a b
    let h := originalTwoNativeFrameH E a b
    originalNativeMatrixColumn E C a i x =
       g x * originalTwoNativeFramePull a b (originalNativeMatrixColumn E C b) i x * h x -
         fderiv ℝ g x (rbasis i) * h x

end KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer.OverlapSupport
