import KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer.OverlapSupport
open KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
namespace KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
universe u
local notation "E4" => Model 4
local notation "E3" => Model 3
local notation "I4" => 𝓘(ℝ, E4)
open private originalInverseChart originalNativeFrameOpen_open originalNativeMatrixColumn_smooth
  originalInverseChart_smooth_on_actual_frame originalInverseChart_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private basis_ext from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges

def ExpectedB2807ExactReadSameProofCarrier : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (a : ASDGeometry.Complement S.completion),
    (extChartAt I4 a).symm ((extChartAt I4 a) a) = a

theorem original_native_center_reads_its_actual_point :
    ExpectedB2807ExactReadSameProofCarrier.{u} := by
  intro K d ν omega S a
  exact (extChartAt I4 a).left_inv (mem_extChartAt_source a)


open private actualFrame frameSet frameSet_open frameSet_self from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

section CenterOnTheActualPuncturedChart
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- The center coordinate is selected from the actual manifold chart. -/
def originalRelativeNativeChartCenter (b : ASDGeometry.Complement G) : E4 :=
  (extChartAt I4 b) b

theorem original_relative_native_actual_center_chart_reads_its_own_point
    (b : ASDGeometry.Complement G) :
    originalInverseChart b (originalRelativeNativeChartCenter b) = b := by
  exact (extChartAt I4 b).left_inv (mem_extChartAt_source b)

theorem original_relative_native_actual_center_lies_in_its_own_frame
    (b : ASDGeometry.Complement G) :
    originalRelativeNativeChartCenter b ∈ originalNativeFrameOpen E b := by
  refine ⟨(extChartAt I4 b).map_source (mem_extChartAt_source b),?_⟩
  change originalInverseChart b (originalRelativeNativeChartCenter b) ∈ frameSet E b
  rw [original_relative_native_actual_center_chart_reads_its_own_point]
  exact frameSet_self E b

/-- Keep the true mfderiv from this actual chart to its actual tangent. -/
def originalRelativeNativeChartTangent (a : ASDGeometry.Complement G) (x : E4) :
    E4 →L[ℝ] E4 :=
  mfderiv I4 (𝓡 4) (originalInverseChart a) x

theorem original_relative_native_chart_tangent_is_invertible
    (a : ASDGeometry.Complement G) (x : E4) (hx : x ∈ originalNativeFrameOpen E a) :
    (originalRelativeNativeChartTangent a x).IsInvertible :=
  originalInverseChart_derivative a x hx.1

/-- The second center here is the actual original point of the first chart;
the original B2802 derivative identifies its tangent read from each side. -/
theorem original_relative_recenter_is_actual_B2802_chart_triangle
    (a : ASDGeometry.Complement G) (x : E4) (hx : x ∈ originalNativeFrameOpen E a) :
    let p := originalInverseChart a x
    let Q := originalTwoNativeFrameQ a p
    let y := originalRelativeNativeChartCenter p
    x ∈ originalTwoNativeFrameOpen E a p ∧
    Q x = y ∧
    (originalRelativeNativeChartTangent p y).comp (fderiv ℝ Q x) =
      originalRelativeNativeChartTangent a x := by
  intro p Q y
  have hx' : x ∈ originalTwoNativeFrameOpen E a p :=
    ⟨hx, mem_extChartAt_source p, frameSet_self E p⟩
  have hQ : Q x = y := rfl
  refine ⟨hx',hQ,?_⟩
  have h := original_two_frame_q_chain E a p x hx'
  change ((originalRelativeNativeChartTangent p (Q x)).comp (fderiv ℝ Q x)) =
      originalRelativeNativeChartTangent a x at h
  rw [←hQ]
  exact h

end CenterOnTheActualPuncturedChart


/-- The genuine complex B2674 form, read on its four oriented omitted-index native triples. -/
def rawSignedNativeRelativeCoeffs
    (T : E4 [⋀^Fin 3]→L[ℝ] ℂ) : Fin 4 → ℂ :=
  ![T ![rbasis 1, rbasis 2, rbasis 3],
    -T ![rbasis 0, rbasis 2, rbasis 3],
    T ![rbasis 0, rbasis 1, rbasis 3],
    -T ![rbasis 0, rbasis 1, rbasis 2]]

/-- Use the very same relative alternating tensor already used by B2802.
The signed derivative is from the original B904 witness, matched on all
ordered basis triples, not a new postulate about a CS difference. -/
theorem actual_b2674_relative_tensor_has_its_original_B904_signed_derivative
    (O : Set E4) (A B : RankForm) (hO : IsOpen O)
    (hAB : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) :
    (∀ i : Fin 4, ContDiffOn ℝ ∞
      (fun z => rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm A B z) i) O) ∧
    (∀ z ∈ O, (∑ i : Fin 4, fderiv ℝ
      (fun y => rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm A B y) i) z (rbasis i)) =
        rank_wedge A z - rank_wedge B z) := by
  obtain ⟨F,_,hBasis,hSigned,_,_⟩ := the_original_relative_three_form_is_natural_for_actual_chart_changes
  have hsame (z : E4) : F A B z = nativeTwoFrameRelativeForm A B z := by
    apply basis_ext
    intro i j k
    unfold nativeTwoFrameRelativeForm
    rw [hBasis, (Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).1]
  have hgood := hSigned O A B hO hAB
  change (∀ i : Fin 4, ContDiffOn ℝ ∞
      (fun z => rawSignedNativeRelativeCoeffs (F A B z) i) O) ∧
    (∀ z ∈ O, (∑ i : Fin 4, fderiv ℝ
      (fun y => rawSignedNativeRelativeCoeffs (F A B y) i) z (rbasis i)) =
        rank_wedge A z - rank_wedge B z) at hgood
  simpa only [hsame] using hgood


/-- The original normalization, as a real-linear operation on the complex trace. -/
def nativeRelativeRealNormalization : ℂ →L[ℝ] ℝ :=
  (8 * Real.pi ^ 2)⁻¹ • Complex.reCLM

@[simp] theorem native_relative_real_normalization_value (z : ℂ) :
    nativeRelativeRealNormalization z = z.re / (8 * Real.pi ^ 2) := by
  change (8 * Real.pi ^ 2)⁻¹ * z.re = _
  rw [div_eq_mul_inv, mul_comm]

abbrev OriginalNativeRealThreeForm := E4 [⋀^Fin 3]→L[ℝ] ℝ

def originalRelativeNativeChartForm
    (A B : RankForm) (z : E4) : OriginalNativeRealThreeForm :=
  nativeRelativeRealNormalization.compContinuousAlternatingMap
    (nativeTwoFrameRelativeForm A B z)

section IntrinsicNativeGlue
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def originalRelativeActualCenterTangentEquiv
    (p : ASDGeometry.Complement G) : E4 ≃L[ℝ] E4 :=
  let L := originalRelativeNativeChartTangent p (originalRelativeNativeChartCenter p)
  let hL := original_relative_native_chart_tangent_is_invertible E p
    (originalRelativeNativeChartCenter p) (original_relative_native_actual_center_lies_in_its_own_frame E p)
  ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.2 hL.injective) (LinearMap.range_eq_top.2 hL.surjective)

theorem original_relative_actual_center_tangent_equiv_reads_the_true_mfderiv
    (p : ASDGeometry.Complement G) :
    (originalRelativeActualCenterTangentEquiv E p).toContinuousLinearMap =
      originalRelativeNativeChartTangent p (originalRelativeNativeChartCenter p) := rfl

/-- A single intrinsic real alternating tensor on this original punctured
complement, evaluated by the center chart's genuine inverse tangent. -/
def originalGlobalNativeRelativeThreeForm
    (A B : ASDConfiguration.SmoothSU2Connection E) (p : ASDGeometry.Complement G) :
    TangentSpace (𝓡 4) p [⋀^Fin 3]→L[ℝ] ℝ :=
  (originalRelativeNativeChartForm
    (originalNativeMatrixColumn E A p) (originalNativeMatrixColumn E B p)
    (originalRelativeNativeChartCenter p)).compContinuousLinearMap
    (originalRelativeActualCenterTangentEquiv E p).symm.toContinuousLinearMap

def actualNativeRelativeChartPullback
    (alpha : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p [⋀^Fin 3]→L[ℝ] ℝ)
    (a : ASDGeometry.Complement G) (z : E4) : OriginalNativeRealThreeForm :=
  (alpha (originalInverseChart a z)).compContinuousLinearMap
    (originalRelativeNativeChartTangent a z)

end IntrinsicNativeGlue

theorem original_global_relative_threeform_reads_on_each_same_native_chart
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (a : ASDGeometry.Complement S.completion) (z : E4)
    (hz : z ∈ originalNativeFrameOpen S.bundle a) :
    actualNativeRelativeChartPullback (originalGlobalNativeRelativeThreeForm S.bundle A B) a z =
      originalRelativeNativeChartForm (originalNativeMatrixColumn S.bundle A a)
        (originalNativeMatrixColumn S.bundle B a) z := by
  let E := S.bundle
  let p := originalInverseChart a z
  let Q := originalTwoNativeFrameQ a p
  let y := originalRelativeNativeChartCenter p
  obtain ⟨hzp,hQ,hChain⟩ := original_relative_recenter_is_actual_B2802_chart_triangle E a z hz
  have hInv (w : E4) :
      (originalRelativeActualCenterTangentEquiv E p).symm (originalRelativeNativeChartTangent a z w) =
        fderiv ℝ Q z w := by
    apply (originalRelativeActualCenterTangentEquiv E p).injective
    rw [(originalRelativeActualCenterTangentEquiv E p).apply_symm_apply]
    exact congrArg (fun D : E4 →L[ℝ] E4 => D w) hChain.symm
  obtain ⟨_,_,_,_,_,_,_,_,hNatural⟩ :=
    the_same_original_native_two_frames_transfer_their_actual_relative_face S A B a p
  have he := (hNatural (fun _ : E4 => 1) contDiffOn_const).1 z hzp
  ext v
  change nativeRelativeRealNormalization
      (nativeTwoFrameRelativeForm (originalNativeMatrixColumn E A p) (originalNativeMatrixColumn E B p)
        y (fun i => (originalRelativeActualCenterTangentEquiv E p).symm
          (originalRelativeNativeChartTangent a z (v i)))) =
    nativeRelativeRealNormalization
      (nativeTwoFrameRelativeForm (originalNativeMatrixColumn E A a) (originalNativeMatrixColumn E B a) z v)
  have hQ' : originalTwoNativeFrameQ a p z = y := rfl
  simpa only [hInv, native_relative_real_normalization_value, nativeTwoFrameRelativeRead,
    Function.comp_apply, one_mul, hQ'] using (he v).symm



/-- The all-triple complex smoothness is already the first field of the
original relative derivative theorem; the actual B2674 form has that
literal coefficient at the same native basis. -/
theorem actual_same_native_relative_chart_coefficients_are_smooth
    (O : Set E4) (A B : RankForm) (hO : IsOpen O)
    (hAB : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O)
    (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => nativeTwoFrameRelativeForm A B z ![rbasis i,rbasis j,rbasis k]) O := by
  have h :=
    KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference
      O A B hO hAB
  convert h.1 i j k using 1
  funext z
  unfold nativeTwoFrameRelativeForm
  exact (Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).1 A B z i j k

private abbrev NativeRealCoeffRows := (Fin 4 × Fin 4 × Fin 4) → ℝ

private def nativeRealFormCoordinateLinear :
    OriginalNativeRealThreeForm →ₗ[ℝ] NativeRealCoeffRows where
  toFun T i := T ![rbasis i.1,rbasis i.2.1,rbasis i.2.2]
  map_add' := by intros; funext i; rfl
  map_smul' := by intros; funext i; rfl

private theorem native_real_form_coordinate_linear_is_injective :
    Function.Injective nativeRealFormCoordinateLinear := by
  intro A B h
  let Ac := Complex.ofRealCLM.compContinuousAlternatingMap A
  let Bc := Complex.ofRealCLM.compContinuousAlternatingMap B
  have hab : Ac = Bc := by
    apply basis_ext
    intro i j k
    have he := congrFun h (i,j,k)
    change A ![rbasis i,rbasis j,rbasis k] = B ![rbasis i,rbasis j,rbasis k] at he
    exact congrArg Complex.ofReal he
  apply ContinuousAlternatingMap.ext
  intro v
  apply Complex.ofReal_injective
  exact congrArg (fun C : E4 [⋀^Fin 3]→L[ℝ] ℂ => C v) hab

/-- Actual chart smoothness as a map into continuous alternating tensors.
Finitely many real basis reads recover the entire tensor, by a continuous
linear left inverse, not by independently assigning unrelated values. -/
theorem original_relative_native_chart_form_is_smooth
    (O : Set E4) (A B : RankForm) (hO : IsOpen O)
    (hAB : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) :
    ContDiffOn ℝ ∞ (originalRelativeNativeChartForm A B) O := by
  let C := nativeRealFormCoordinateLinear
  obtain ⟨reverse,hReverse⟩ := C.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 native_real_form_coordinate_linear_is_injective)
  let D := reverse.toContinuousLinearMap
  have hMono : ContDiffOn ℝ ∞ (fun z => C (originalRelativeNativeChartForm A B z)) O := by
    apply contDiffOn_pi.2
    rintro ⟨i,j,k⟩
    change ContDiffOn ℝ ∞ (fun z => nativeRelativeRealNormalization
      (nativeTwoFrameRelativeForm A B z ![rbasis i, rbasis j, rbasis k])) O
    exact nativeRelativeRealNormalization.contDiff.comp_contDiffOn
      (actual_same_native_relative_chart_coefficients_are_smooth O A B hO hAB i j k)
  have hRet : (fun z => D (C (originalRelativeNativeChartForm A B z))) =
      originalRelativeNativeChartForm A B := by
    funext z
    exact congrArg (fun L : OriginalNativeRealThreeForm →ₗ[ℝ] OriginalNativeRealThreeForm =>
      L (originalRelativeNativeChartForm A B z)) hReverse
  rw [←hRet]
  exact D.contDiff.comp_contDiffOn hMono

private theorem native_real_sign_multiplies_the_exact_omitted_basis_triple
    (T : E4 [⋀^Fin 3]→L[ℝ] ℂ) (i : Fin 4) :
    (-1 : ℝ)^i.val • T (i.removeNth rbasis) = rawSignedNativeRelativeCoeffs T i := by
  have h0 : (0 : Fin 4).removeNth rbasis = ![rbasis 1, rbasis 2, rbasis 3] := by
    funext j; fin_cases j <;> rfl
  have h1 : (1 : Fin 4).removeNth rbasis = ![rbasis 0, rbasis 2, rbasis 3] := by
    funext j; fin_cases j <;> rfl
  have h2 : (2 : Fin 4).removeNth rbasis = ![rbasis 0, rbasis 1, rbasis 3] := by
    funext j; fin_cases j <;> rfl
  have h3 : (3 : Fin 4).removeNth rbasis = ![rbasis 0, rbasis 1, rbasis 2] := by
    funext j; fin_cases j <;> rfl
  fin_cases i
  · change (-1 : ℝ)^0 • T ((0 : Fin 4).removeNth rbasis) = T ![rbasis 1,rbasis 2,rbasis 3]
    rw [h0]; simp
  · change (-1 : ℝ)^1 • T ((1 : Fin 4).removeNth rbasis) = -T ![rbasis 0,rbasis 2,rbasis 3]
    rw [h1]; simp
  · change (-1 : ℝ)^2 • T ((2 : Fin 4).removeNth rbasis) = T ![rbasis 0,rbasis 1,rbasis 3]
    rw [h2]; norm_num
  · change (-1 : ℝ)^3 • T ((3 : Fin 4).removeNth rbasis) = -T ![rbasis 0,rbasis 1,rbasis 2]
    rw [h3]; norm_num

/-- The actual Mathlib exterior derivative of this real form, on the
physically ordered chart basis. The coefficient comes from the already
identified relative tensor and native rank-two curvature-square difference. -/
theorem original_relative_real_chart_extDeriv_is_actual_signed_wedge
    (O : Set E4) (A B : RankForm) (hO : IsOpen O)
    (hAB : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O)
    (z : E4) (hz : z ∈ O) :
    extDeriv (originalRelativeNativeChartForm A B) z rbasis =
      nativeRelativeRealNormalization (rank_wedge A z - rank_wedge B z) := by
  have hS := actual_b2674_relative_tensor_has_its_original_B904_signed_derivative O A B hO hAB
  have hD : DifferentiableAt ℝ (originalRelativeNativeChartForm A B) z :=
    ((original_relative_native_chart_form_is_smooth O A B hO hAB).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  rw [extDeriv_apply hD rbasis, ←hS.2 z hz, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let f := fun y => originalRelativeNativeChartForm A B y (i.removeNth rbasis)
  let g := fun y => rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm A B y) i
  let c := (-1 : ℝ)^i.val
  have hf : DifferentiableAt ℝ f z :=
    (ContinuousAlternatingMap.apply ℝ E4 ℝ (i.removeNth rbasis)).differentiableAt.comp z hD
  have hg : DifferentiableAt ℝ g z :=
    ((hS.1 i).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hf' := (hf.hasFDerivAt.const_smul c).fderiv
  have hg' := (nativeRelativeRealNormalization.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  have he : (fun y => c • f y) = fun y => nativeRelativeRealNormalization (g y) := by
    funext y
    change c • nativeRelativeRealNormalization (nativeTwoFrameRelativeForm A B y (i.removeNth rbasis)) =
      nativeRelativeRealNormalization (rawSignedNativeRelativeCoeffs (nativeTwoFrameRelativeForm A B y) i)
    rw [←native_real_sign_multiplies_the_exact_omitted_basis_triple, map_smul]
  have hh : c • fderiv ℝ f z = nativeRelativeRealNormalization.comp (fderiv ℝ g z) := by
    rw [←hf']
    change fderiv ℝ (fun y => c • f y) z = _
    rw [he]
    exact hg'
  have hc : ((((-1 : ℤ)^i.val : ℤ) : ℝ)) = c := by simp [c]
  rw [←Int.cast_smul_eq_zsmul ℝ,hc]
  simpa only [smul_apply,ContinuousLinearMap.comp_apply,f,g] using
    congrArg (fun D : E4 →L[ℝ] ℝ => D (rbasis i)) hh

theorem actual_native_global_relative_three_form_has_smooth_chart_pullbacks
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (a : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞
      (actualNativeRelativeChartPullback (originalGlobalNativeRelativeThreeForm S.bundle A B) a)
      (originalNativeFrameOpen S.bundle a) := by
  apply (original_relative_native_chart_form_is_smooth _ _ _
    (originalNativeFrameOpen_open S.bundle a) (fun i =>
      ⟨originalNativeMatrixColumn_smooth S.bundle A a i,originalNativeMatrixColumn_smooth S.bundle B a i⟩)).congr
  intro z hz
  exact original_global_relative_threeform_reads_on_each_same_native_chart S A B a z hz

theorem actual_native_global_relative_three_form_has_its_chart_exterior_wedge
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (a : ASDGeometry.Complement S.completion) (z : E4) (hz : z ∈ originalNativeFrameOpen S.bundle a) :
    extDeriv (actualNativeRelativeChartPullback (originalGlobalNativeRelativeThreeForm S.bundle A B) a) z rbasis =
      nativeRelativeRealNormalization
        (rank_wedge (originalNativeMatrixColumn S.bundle A a) z -
          rank_wedge (originalNativeMatrixColumn S.bundle B a) z) := by
  let E := S.bundle
  let P := actualNativeRelativeChartPullback (originalGlobalNativeRelativeThreeForm E A B) a
  let Q := originalRelativeNativeChartForm (originalNativeMatrixColumn E A a) (originalNativeMatrixColumn E B a)
  have hEQ : P =ᶠ[𝓝 z] Q := by
    filter_upwards [(originalNativeFrameOpen_open E a).mem_nhds hz] with x hx
    exact original_global_relative_threeform_reads_on_each_same_native_chart S A B a x hx
  have hder : extDeriv P z = extDeriv Q z :=
    congrArg ContinuousAlternatingMap.alternatizeUncurryFin hEQ.fderiv_eq
  change extDeriv P z rbasis = _
  rw [hder]
  exact original_relative_real_chart_extDeriv_is_actual_signed_wedge _ _ _
    (originalNativeFrameOpen_open E a) (fun i =>
      ⟨originalNativeMatrixColumn_smooth E A a i,originalNativeMatrixColumn_smooth E B a i⟩) z hz


open private integral_signed_jacobian from
  KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues

/-- This is evaluation on the original physical face tangents of J_a∘src,
not merely on three coordinate columns or on an unsigned area. -/
def actualIntrinsicNativeRelativeFaceRead
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (alpha : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p [⋀^Fin 3]→L[ℝ] ℝ)
    (a : ASDGeometry.Complement G) (src : E3 → E4) (z : E3) : ℝ :=
  alpha (originalInverseChart a (src z))
    (fun i => mfderiv (𝓡 3) (𝓡 4) (originalInverseChart a ∘ src) z
      (EuclideanSpace.single i (1 : ℝ)))

theorem actual_intrinsic_face_of_global_relative_form_reads_original_native_chart
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (a : ASDGeometry.Complement S.completion)
    (U : Set E3) (src : E3 → E4) (hU : IsOpen U)
    (hMap : MapsTo src U (originalNativeFrameOpen S.bundle a)) (hSrc : ContDiffOn ℝ ∞ src U)
    (z : E3) (hz : z ∈ U) :
    actualIntrinsicNativeRelativeFaceRead (originalGlobalNativeRelativeThreeForm S.bundle A B) a src z =
      nativeTwoFrameFaceRead (originalNativeMatrixColumn S.bundle A a) (originalNativeMatrixColumn S.bundle B a)
        (fun _ => 1) src z := by
  let E := S.bundle
  let phi := originalInverseChart a
  have hx := hMap hz
  have hsmd : MDifferentiableAt (𝓡 3) I4 src z :=
    ((contMDiffAt_iff_contDiffAt).mpr ((hSrc z hz).contDiffAt (hU.mem_nhds hz))).mdifferentiableAt (by simp)
  have hpmd : MDifferentiableAt I4 (𝓡 4) phi (src z) :=
    (((originalInverseChart_smooth_on_actual_frame E a) (src z) hx).contMDiffAt
      ((originalNativeFrameOpen_open E a).mem_nhds hx)).mdifferentiableAt (by simp)
  have hD := mfderiv_comp z hpmd hsmd
  rw [mfderiv_eq_fderiv] at hD
  change mfderiv (𝓡 3) (𝓡 4) (phi ∘ src) z =
    (originalRelativeNativeChartTangent a (src z)).comp (fderiv ℝ src z) at hD
  let v : Fin 3 → E4 := fun i => fderiv ℝ src z (EuclideanSpace.single i (1 : ℝ))
  have hh := congrArg (fun T : OriginalNativeRealThreeForm => T v)
    (original_global_relative_threeform_reads_on_each_same_native_chart S A B a (src z) hx)
  change originalGlobalNativeRelativeThreeForm E A B (phi (src z))
      (fun i => mfderiv (𝓡 3) (𝓡 4) (phi ∘ src) z (EuclideanSpace.single i (1 : ℝ))) = _
  rw [hD]
  change originalGlobalNativeRelativeThreeForm E A B (phi (src z))
      (fun i => originalRelativeNativeChartTangent a (src z) (v i)) =
    nativeRelativeRealNormalization
      (nativeTwoFrameRelativeForm (originalNativeMatrixColumn E A a) (originalNativeMatrixColumn E B a) (src z) v) at hh
  change originalGlobalNativeRelativeThreeForm E A B (phi (src z))
      (fun i => originalRelativeNativeChartTangent a (src z) (v i)) = _
  simpa only [v,E,nativeTwoFrameFaceRead,nativeTwoFrameRelativeRead,one_mul,
    native_relative_real_normalization_value] using hh

/-- Same original physical smooth face on two native chart reads, preserving
the true signed determinant in the pointwise and measured formulae. -/
theorem original_global_relative_real_threeform_transfers_its_same_actual_cut
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (a b : ASDGeometry.Complement S.completion)
    (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3)
    (hU : IsOpen U) (hW : IsOpen W)
    (hSrcU : MapsTo src U (originalTwoNativeFrameOpen S.bundle a b))
    (hDstW : MapsTo dst W (originalNativeFrameOpen S.bundle b))
    (hΨ : MapsTo ψ U W) (hSrc : ContDiffOn ℝ ∞ src U) (hDst : ContDiffOn ℝ ∞ dst W)
    (hDiffΨ : ContDiffOn ℝ ∞ ψ U)
    (hSame : EqOn (originalInverseChart a ∘ src) (originalInverseChart b ∘ dst ∘ ψ) U) :
    let alpha := originalGlobalNativeRelativeThreeForm S.bundle A B
    let L := actualIntrinsicNativeRelativeFaceRead alpha a src
    let R := actualIntrinsicNativeRelativeFaceRead alpha b dst
    (∀ z ∈ U, L z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * R (ψ z)) ∧
    ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
      (sign = 1 ∨ sign = -1) →
      (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
      (∫ z in D,L z) = sign * (∫ y in ψ '' D,R y) := by
  intro alpha L R
  obtain ⟨_,_,_,_,_,_,_,_,hNatural⟩ :=
    the_same_original_native_two_frames_transfer_their_actual_relative_face S A B a b
  have hReads := (hNatural (fun _ : E4 => 1) contDiffOn_const).2
    U W src dst ψ hU hW hSrcU hDstW hΨ hSrc hDst hDiffΨ hSame
  have hl (z : E3) (hz : z ∈ U) :=
    actual_intrinsic_face_of_global_relative_form_reads_original_native_chart S A B a U src hU
      (fun x hx => (hSrcU hx).1) hSrc z hz
  have hr (z : E3) (hz : z ∈ W) :=
    actual_intrinsic_face_of_global_relative_form_reads_original_native_chart S A B b W dst hW hDstW hDst z hz
  have hpt (z : E3) (hz : z ∈ U) :
      L z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * R (ψ z) :=
    (hl z hz).trans ((hReads.1 z hz).trans
      (congrArg (fun t : ℝ => LinearMap.det (fderiv ℝ ψ z).toLinearMap * t) (hr (ψ z) (hΨ hz)).symm))
  refine ⟨hpt,?_⟩
  intro D sign hD hDU hInj hSign hOrient
  have hd (z : E3) (hz : z ∈ D) : HasFDerivWithinAt ψ (fderiv ℝ ψ z) D z :=
    (((hDiffΨ z (hDU hz)).contDiffAt (hU.mem_nhds (hDU hz))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  calc
    _ = ∫ z in D,LinearMap.det (fderiv ℝ ψ z).toLinearMap * R (ψ z) :=
      setIntegral_congr_fun hD (fun z hz => hpt z (hDU hz))
    _ = _ := integral_signed_jacobian (volume : Measure E3) ψ R D sign hD hd hInj hSign hOrient


open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeCurvatureChartAuxiliary

/-- The actual rank-two trace of the wedge square on the ordered physical four-tuple. -/
def originalNativeMatrixCurvatureWedgeOnFour (F : Fin 4 → Fin 4 → RankMatrix) : ℂ :=
  (2 : ℂ) * Matrix.trace
    (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)

/-- Two genuine original curvature representatives on the same raw
complement, read in one actual native frame and on the same tangent tuple
which pulls back the newly glued relative form. -/
theorem actual_native_extDeriv_reads_the_two_real_original_curvatures
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (a : ASDGeometry.Complement S.completion) (z : E4) (hz : z ∈ originalNativeFrameOpen S.bundle a) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    let p := originalInverseChart a z
    let v := fun i => originalRelativeNativeChartTangent a z (rbasis i)
    ∃ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber p),
      let M := fun (F : ASDClosedGraph.TwoForm E) (i j : Fin 4) =>
        LinearMap.toMatrix o.toBasis o.toBasis (ASDAdjoint.AdjointFiber.toEnd _ (F p ![v i,v j])).toLinearMap
      (∀ i j, M FA i j = rank_curv (originalNativeMatrixColumn E A a) i j z) ∧
      (∀ i j, M FB i j = rank_curv (originalNativeMatrixColumn E B a) i j z) ∧
      extDeriv (actualNativeRelativeChartPullback (originalGlobalNativeRelativeThreeForm E A B) a) z rbasis =
        (originalNativeMatrixCurvatureWedgeOnFour (M FA) -
          originalNativeMatrixCurvatureWedgeOnFour (M FB)).re / (8 * Real.pi ^ 2) := by
  dsimp only
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  let p := originalInverseChart a z
  let v := fun i => originalRelativeNativeChartTangent a z (rbasis i)
  have hv (i : Fin 4) : chartFrame a z i = v i := by
    simp only [v,chartFrame,originalRelativeNativeChartTangent,originalInverseChart,rbasis,
      EuclideanSpace.basisFun_apply] <;> rfl
  obtain ⟨o,hA,hB⟩ := the_two_actual_curvatures_share_their_original_native_matrix_read S A B FA FB hFA hFB a z hz
  refine ⟨o,?_⟩
  let M (F : ASDClosedGraph.TwoForm E) (i j : Fin 4) :=
    LinearMap.toMatrix o.toBasis o.toBasis
      (ASDAdjoint.AdjointFiber.toEnd _ (F p ![v i,v j])).toLinearMap
  have ha (i j : Fin 4) : M FA i j = rank_curv (originalNativeMatrixColumn E A a) i j z := by
    change LinearMap.toMatrix o.toBasis o.toBasis
      (ASDAdjoint.AdjointFiber.toEnd _ (FA p ![v i,v j])).toLinearMap = _
    rw [←hv i,←hv j]
    exact hA i j
  have hb (i j : Fin 4) : M FB i j = rank_curv (originalNativeMatrixColumn E B a) i j z := by
    change LinearMap.toMatrix o.toBasis o.toBasis
      (ASDAdjoint.AdjointFiber.toEnd _ (FB p ![v i,v j])).toLinearMap = _
    rw [←hv i,←hv j]
    exact hB i j
  refine ⟨ha,hb,?_⟩
  have hMa : M FA = fun i j => rank_curv (originalNativeMatrixColumn E A a) i j z := funext fun i => funext (ha i)
  have hMb : M FB = fun i j => rank_curv (originalNativeMatrixColumn E B a) i j z := funext fun i => funext (hb i)
  change extDeriv (actualNativeRelativeChartPullback (originalGlobalNativeRelativeThreeForm E A B) a) z rbasis =
    (originalNativeMatrixCurvatureWedgeOnFour (M FA) -
      originalNativeMatrixCurvatureWedgeOnFour (M FB)).re / (8 * Real.pi ^ 2)
  rw [hMa,hMb]
  simpa only [native_relative_real_normalization_value,originalNativeMatrixCurvatureWedgeOnFour,rank_wedge] using
    actual_native_global_relative_three_form_has_its_chart_exterior_wedge S A B a z hz

/-- In the actual oriented four-coordinate model a top alternating tensor
is determined by its literal ordered native basis value. -/
theorem original_native_top_four_form_reads_its_actual_ordered_determinant
    (T : E4 [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 4 → E4) :
    T v = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v * T rbasis := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let U := T.toAlternatingMap
  let V := B.det.smulRight (U B)
  have hBasis : U B = V B := by
    change U B = B.det B • U B
    rw [Module.Basis.det_self,one_smul]
  have h : U = V := by
    apply B.ext_alternating
    intro p hp
    let perm := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
    change U (B ∘ perm) = V (B ∘ perm)
    rw [U.map_perm,V.map_perm,hBasis]
  have hB : (B : Fin 4 → E4) = rbasis := funext fun i =>
    EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  change U v = B.det v * T rbasis
  rw [h]
  change B.det v • U B = B.det v * T rbasis
  rw [hB]
  rfl

def ExpectedWholeB2807SameOriginalNativeGlobalRelativeThreeForm : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    ∃ alpha : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p [⋀^Fin 3]→L[ℝ] ℝ,
      (∀ p (v : Fin 3 → TangentSpace (𝓡 4) p),
        let c := (extChartAt I4 p) p
        let J := originalRelativeActualCenterTangentEquiv E p
        alpha p v =
          (nativeTwoFrameRelativeForm (originalNativeMatrixColumn E A p) (originalNativeMatrixColumn E B p)
            c (fun i => J.symm (v i))).re / (8 * Real.pi ^ 2)) ∧
      (∀ a : ASDGeometry.Complement G,
        let O := originalNativeFrameOpen E a
        let P := actualNativeRelativeChartPullback alpha a
        let Aa := originalNativeMatrixColumn E A a
        let Ba := originalNativeMatrixColumn E B a
        (∀ z ∈ O, ∀ v : Fin 3 → E4,
          P z v = (nativeTwoFrameRelativeForm Aa Ba z v).re / (8 * Real.pi ^ 2)) ∧
        ContDiffOn ℝ ∞ P O ∧
        ∀ z ∈ O, ∀ w : Fin 4 → E4,
          extDeriv P z w = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det w *
            (rank_wedge Aa z - rank_wedge Ba z).re / (8 * Real.pi ^ 2)) ∧
      (∀ (FA FB : ASDClosedGraph.TwoForm E),
        ASDClosedGraph.CurvatureRepresents E A.val.val FA →
        ASDClosedGraph.CurvatureRepresents E B.val.val FB →
        ∀ (a : ASDGeometry.Complement G) (z : E4), z ∈ originalNativeFrameOpen E a →
          letI := E.bundle.normedFiber
          letI := E.bundle.hermitianFiber
          let p := originalInverseChart a z
          let dJ := mfderiv I4 (𝓡 4) (originalInverseChart a) z
          let v := fun i => dJ (rbasis i)
          ∃ o : OrthonormalBasis (Fin 2) ℂ (E.Fiber p),
            let M := fun (F : ASDClosedGraph.TwoForm E) (i j : Fin 4) =>
              LinearMap.toMatrix o.toBasis o.toBasis (ASDAdjoint.AdjointFiber.toEnd _ (F p ![v i,v j])).toLinearMap
            (∀ i j, M FA i j = rank_curv (originalNativeMatrixColumn E A a) i j z) ∧
            (∀ i j, M FB i j = rank_curv (originalNativeMatrixColumn E B a) i j z) ∧
            ∀ w : Fin 4 → E4,
              extDeriv (actualNativeRelativeChartPullback alpha a) z w =
                (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det w *
                (originalNativeMatrixCurvatureWedgeOnFour (M FA) -
                 originalNativeMatrixCurvatureWedgeOnFour (M FB)).re / (8 * Real.pi ^ 2)) ∧
      ∀ (a b : ASDGeometry.Complement G) (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
        IsOpen U → IsOpen W →
        MapsTo src U (originalTwoNativeFrameOpen E a b) →
        MapsTo dst W (originalNativeFrameOpen E b) →
        MapsTo ψ U W → ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
        EqOn (originalInverseChart a ∘ src) (originalInverseChart b ∘ dst ∘ ψ) U →
        let L := actualIntrinsicNativeRelativeFaceRead alpha a src
        let R := actualIntrinsicNativeRelativeFaceRead alpha b dst
        (∀ z ∈ U, L z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * R (ψ z)) ∧
        ∀ (D : Set E3) (sgn : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
          (sgn = 1 ∨ sgn = -1) →
          (∀ z ∈ D, 0 ≤ sgn * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
          (∫ z in D,L z) = sgn * (∫ y in ψ '' D,R y)

set_option maxHeartbeats 19000000 in
/-- Original Raw domain form: one global actual real relative tensor on
the punctured complement, smooth in every true chart, with its literal
exterior curvature and common physical face read. No extension or global Stokes. -/
theorem the_original_native_relative_three_form_glues_and_reads_its_true_exterior_and_cut :
    ExpectedWholeB2807SameOriginalNativeGlobalRelativeThreeForm.{u} := by
  intro K d ν omega S A B
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let alpha := originalGlobalNativeRelativeThreeForm E A B
  refine ⟨alpha,?_,?_,?_,?_⟩
  · intro p v
    change nativeRelativeRealNormalization
        (nativeTwoFrameRelativeForm (originalNativeMatrixColumn E A p) (originalNativeMatrixColumn E B p)
          ((extChartAt I4 p) p) (fun i => (originalRelativeActualCenterTangentEquiv E p).symm (v i))) = _
    rw [native_relative_real_normalization_value]
  · intro a O P Aa Ba
    refine ⟨?_,actual_native_global_relative_three_form_has_smooth_chart_pullbacks S A B a,?_⟩
    · intro z hz v
      have h := congrArg (fun t : OriginalNativeRealThreeForm => t v)
        (original_global_relative_threeform_reads_on_each_same_native_chart S A B a z hz)
      change P z v = nativeRelativeRealNormalization (nativeTwoFrameRelativeForm Aa Ba z v) at h
      simpa only [native_relative_real_normalization_value] using h
    · intro z hz w
      rw [original_native_top_four_form_reads_its_actual_ordered_determinant,
        actual_native_global_relative_three_form_has_its_chart_exterior_wedge S A B a z hz,
        native_relative_real_normalization_value]
      rw [mul_div_assoc]
  · intro FA FB hFA hFB a z hz
    obtain ⟨o,ha,hb,hExt⟩ :=
      actual_native_extDeriv_reads_the_two_real_original_curvatures S A B FA FB hFA hFB a z hz
    refine ⟨o,ha,hb,?_⟩
    intro w
    rw [original_native_top_four_form_reads_its_actual_ordered_determinant,hExt,mul_div_assoc]
    <;> rfl
  · exact original_global_relative_real_threeform_transfers_its_same_actual_cut S A B

end KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
