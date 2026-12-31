import KnotHolonomy.ProofExecution20261113.OriginalScalarGapPersistsAtBothActualEnds
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeConnectionVariation
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HolderBracket
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeZeroFormL2
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeHilbert
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothHessian
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMeasureSupport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace GaugeGeometry ManifoldConnections ReferenceConnection KnotHolonomy.Analysis.SU2AngularConnection FixedConeBridge KnotHolonomy.Family.KnotTubeMap
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularMatrixDifferenceControlsBothActualScalarGaps

universe u

private def perturbation (F : Fin 3 → HilbertSU2) : HilbertSU2 →ₗ[ℝ] SU2OneForm.RealForm where
  toFun v := WithLp.toLp 2 ![(0 : HilbertSU2), SU2HolderBracket.bracket (F 0) v,
      SU2HolderBracket.bracket (F 1) v, SU2HolderBracket.bracket (F 2) v]
  map_add' v u := by apply PiLp.ext; intro i; fin_cases i <;> simp
  map_smul' r v := by apply PiLp.ext; intro i; fin_cases i <;> simp

private theorem actualArray_bound (F : Fin 3 → HilbertSU2) (v : HilbertSU2) (b : ℝ)
    (hb : 0 ≤ b) (hF : (∑ i : Fin 3, ‖F i‖ ^ 2) ≤ b ^ 2) :
    ‖(WithLp.toLp 2 ![(0 : HilbertSU2), SU2HolderBracket.bracket (F 0) v,
      SU2HolderBracket.bracket (F 1) v, SU2HolderBracket.bracket (F 2) v] : SU2OneForm.RealForm)‖ ≤
      2*b*‖v‖ := by
  have ht (i : Fin 3) : ‖SU2HolderBracket.bracket (F i) v‖^2 ≤
      ‖F i‖^2 * (2*‖v‖)^2 := by
    have hi : ‖SU2HolderBracket.bracket (F i) v‖ ≤ 2*‖F i‖*‖v‖ := by
      exact ((SU2HolderBracket.bracket (F i)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((SU2HolderBracket.bracket.le_opNorm (F i)).trans
          (mul_le_mul_of_nonneg_right SU2HolderBracket.norm_bracket_le (norm_nonneg _))) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq (by ring)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  have hs : (∑ i : Fin 3, ‖SU2HolderBracket.bracket (F i) v‖^2) ≤ b^2 * (2*‖v‖)^2 := by
    refine (Finset.sum_le_sum (fun i _ => ht i)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hF (sq_nonneg _)
  simp only [Fin.sum_univ_three] at hs
  simpa [Fin.sum_univ_four] using hs.trans_eq (show b^2*(2*‖v‖)^2 = (2*b*‖v‖)^2 by ring)


private theorem zeroFromTube (L : Representative) {ν : ℝ} (hν : 0 < ν) (z₀ : Circle)
    (η : ConeSmoothSection L HilbertSU2)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ complementTubeBall L (innerRadius L), ‖η p‖ ≤ M) :
    NativeMemL2 L ν z₀ (nativeZeroForm L η) := by
  obtain ⟨M,_,hM⟩ := hb
  have hc : Continuous (fun p => η p) :=
    ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp η.contMDiff).continuous
  obtain ⟨D,hD⟩ :=
    (complementTubeBall_compl_isCompact L (innerRadius_pos L)
      ((innerRadius_lt_outerRadius L).trans (outerRadius_lt_tubeRadius L)).le).exists_bound_of_continuousOn
        hc.continuousOn
  refine nativeZeroForm_memL2 L hν z₀ hc (max M D) (fun p => ?_)
  by_cases hp : p ∈ complementTubeBall L (innerRadius L)
  · exact (hM p hp).trans (le_max_left _ _)
  · exact (hD p hp).trans (le_max_right _ _)

private theorem combine_ae (L : Representative) (ν : ℝ) (s c : ℝ) (x y : H L ν) :
    ∀ᵐ p ∂patchedConeMeasure L ν, (s • x + c • y : H L ν) p = s • x p + c • y p := by
  filter_upwards [Lp.coeFn_add (s • x) (c • y), Lp.coeFn_smul s x, Lp.coeFn_smul c y] with p h hx hy
  simp only [h,Pi.add_apply,hx,hy,Pi.smul_apply]

theorem the_actual_angular_connection_error_controls_both_scalar_gaps :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega β R) →
  ∃ C : ℝ, 0 < C ∧ ∀ e : Bool,
    let L := ASDGeometry.endKnot (K := K) e
    let B := S.boundary e
    ∀ (η j : ConeSmoothSection L HilbertSU2)
      (A : TangentMatrixForm (𝓡 3) (M := Complement L)) (hA : ∀ p v, A p v ∈ su2),
      let outA : ConeSmoothSection L HilbertSU2 → NativeField L :=
        fun u p => (0, -hilbertNativeAdjointConnection (𝓡 3) A hA u p)
      ∀ (hAη : NativeMemL2 L ν z₀ (outA η)),
        (∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ complementTubeBall L (innerRadius L), ‖η p‖ ≤ M) →
        (∀ p, ‖j p‖ = 1) →
        (∫ p, ⟪η p,j p⟫_ℝ ∂patchedConeMeasure L ν) = 0 →
        (∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA j p = 0) →
        ∀ b : ℝ, 0 ≤ b → C * (2 * b) ≤ 1 / 2 →
        (∀ᵐ p ∂patchedConeMeasure L ν, (∑ i : Fin 3,
          ‖nativeMatrixOneForm L A hA p (patchedConeFrame L ν z₀ p i) -
            nativeMatrixOneForm L B.val B.property.1 p (patchedConeFrame L ν z₀ p i)‖ ^ 2) ≤ b ^ 2) →
        let I₀ := ∫ p, ‖η p‖ ^ 2 ∂patchedConeMeasure L ν
        let I₁ := ∫ p, extendedInner L ν z₀ p (outA η p) (outA η p) ∂patchedConeMeasure L ν
        I₀ ≤ 4 * C ^ 2 * I₁ ∧
        (0 < S.delta e → 8 * S.delta e * C < 1 →
          16 * S.delta e ^ 2 * I₀ ≤ (8 * S.delta e * C) ^ 2 * I₁ ∧
          (8 * S.delta e * C) ^ 2 < 1)
:= by
  classical
  intro K disk ν omega S ell z₀ hν he ho hu hflat hcollar
  obtain ⟨C,hC,hAll⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalScalarGapPersistsAtBothActualEnds.the_same_both_actual_end_scalar_graphs_have_their_perturbed_gap
      S ell z₀ hν he ho hu hflat hcollar
  refine ⟨C,hC,?_⟩
  intro e L B η j A hA outA hAη hM huj hmean hparallel b hb hsmall hfield
  let outB : ConeSmoothSection L HilbertSU2 → NativeField L :=
    fun u p => (0, -hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 u p)
  let F : Complement L → Fin 3 → HilbertSU2 := fun p i =>
    nativeMatrixOneForm L A hA p (patchedConeFrame L ν z₀ p i) -
    nativeMatrixOneForm L B.val B.property.1 p (patchedConeFrame L ν z₀ p i)
  have hsub (σ : ConeSmoothSection L HilbertSU2) (p : Complement L) :
      fieldCoordinates L ν z₀ (outB σ) p - fieldCoordinates L ν z₀ (outA σ) p =
        perturbation (F p) (σ p) := by
    have hh (i : Fin 3) :
        -hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 σ p
          (patchedConeFrame L ν z₀ p i) -
        -hilbertNativeAdjointConnection (𝓡 3) A hA σ p (patchedConeFrame L ν z₀ p i) =
          SU2HolderBracket.bracket (F p i) (σ p) := by
      rw [neg_sub_neg]
      exact nativeHilbertConnection_difference L B.val A B.property.1 hA σ p _
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [fieldCoordinates, fiberCoordinates, outA, outB, perturbation]
    · exact hh 0
    · exact hh 1
    · exact hh 2
  have hF : ∀ᵐ p ∂patchedConeMeasure L ν, ∀ v : HilbertSU2,
      ‖perturbation (F p) v‖ ≤ 2*b*‖v‖ := by
    filter_upwards [hfield] with p hp
    intro v
    exact actualArray_bound (F p) v b hb hp
  have hmem (σ : ConeSmoothSection L HilbertSU2)
      (hσ : NativeMemL2 L ν z₀ (nativeZeroForm L σ))
      (ha : NativeMemL2 L ν z₀ (outA σ)) :
      NativeMemL2 L ν z₀ (outB σ) := by
    have hm : Continuous (fieldCoordinates L ν z₀ (outB σ)) := by
      have hc := smoothNativeField_coordinates_continuous L hν.ne' z₀
        (nativeConeExtendedHessian L hν.ne' z₀ B.val B.property.1 B.property.2 (σ,0))
      rw [nativeConeExtendedHessian_gauge] at hc
      exact hc
    unfold NativeMemL2 at ha hσ ⊢
    refine (ha.norm.add (hσ.norm.const_smul (2*b))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hF] with p hp
    change ‖fieldCoordinates L ν z₀ (outB σ) p‖ ≤
      ‖fieldCoordinates L ν z₀ (outA σ) p‖ + 2*b*‖fieldCoordinates L ν z₀ (nativeZeroForm L σ) p‖
    rw [nativeZeroForm_coordinates, zeroFormInclusion_norm, add_comm]
    have hd := norm_add_le (fieldCoordinates L ν z₀ (outB σ) p -
      fieldCoordinates L ν z₀ (outA σ) p) (fieldCoordinates L ν z₀ (outA σ) p)
    rw [sub_add_cancel, hsub] at hd
    exact hd.trans (add_le_add (hp _) le_rfl)
  have hη := zeroFromTube L hν z₀ η hM
  have hj := zeroFromTube L hν z₀ j ⟨1,zero_le_one,fun p _ => (huj p).le⟩
  have hAj : NativeMemL2 L ν z₀ (outA j) := by
    have hzero : fieldCoordinates L ν z₀ (outA j) = 0 := by
      funext p
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [fieldCoordinates, fiberCoordinates, outA, hparallel]
    unfold NativeMemL2
    rw [hzero]
    exact MemLp.zero
  have hBη := hmem η hη hAη
  have hBj := hmem j hj hAj
  let x := toH L ν z₀ (nativeZeroForm L η) hη
  let y := toH L ν z₀ (nativeZeroForm L j) hj
  let dx := toH L ν z₀ (outB η) hBη
  let dy := toH L ν z₀ (outB j) hBj
  let a := toH L ν z₀ (outA η) hAη
  let a' := toH L ν z₀ (outA j) hAj
  have hd (s c : ℝ) :
      ‖(s • dx + c • dy) - (s • a + c • a')‖ ≤ (2*b) * ‖s • x + c • y‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF, Lp.coeFn_sub (s • dx + c • dy) (s • a + c • a'),
      combine_ae L ν s c dx dy, combine_ae L ν s c a a', combine_ae L ν s c x y,
      toH_ae L ν z₀ (outB η) hBη, toH_ae L ν z₀ (outB j) hBj, toH_ae L ν z₀ (outA η) hAη,
      toH_ae L ν z₀ (outA j) hAj, toH_ae L ν z₀ (nativeZeroForm L η) hη,
      toH_ae L ν z₀ (nativeZeroForm L j) hj] with p hp hdsub hd₁ hd₂ h₀ hdη hdj haη haj hηp hjp
    rw [hdsub, Pi.sub_apply, hd₁, hd₂, h₀,
      show s • dx p + c • dy p - (s • a p + c • a' p) =
        s • (dx p - a p) + c • (dy p - a' p) by rw [smul_sub,smul_sub]; abel]
    dsimp only [dx,dy,x,y,a,a']
    rw [hdη, hdj, haη, haj, hηp, hjp, hsub, hsub, nativeZeroForm_coordinates,
      nativeZeroForm_coordinates, ← map_smul (perturbation (F p)) s (η p),
      ← map_smul (perturbation (F p)) c (j p), ← map_add (perturbation (F p)),
      ← map_smul zeroFormInclusion s (η p), ← map_smul zeroFormInclusion c (j p),
      ← map_add zeroFormInclusion, zeroFormInclusion_norm]
    exact hp _
  have hxy : ⟪x,y⟫_ℝ = 0 := by
    rw [show ⟪x,y⟫_ℝ = _ from toH_inner L hν.ne' z₀ (nativeZeroForm L η)
      (nativeZeroForm L j) hη hj, ← hmean]
    apply integral_congr_ae
    filter_upwards with p
    change ⟪η p,j p⟫_ℝ + coloredCometric L ν z₀ p 0 0 = ⟪η p,j p⟫_ℝ
    rw [coloredCometric_frame L hν.ne']
    simp
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (nativeZeroForm_toH_ne_zero L hν z₀
    (Classical.choice (complement_nonempty L)) j hj 1 huj one_ne_zero)
  have hxyBound : ‖x‖ ≤ 2 * C * ‖a‖ := hAll e η j A hA hη hj hBη hBj hAη hAj hM
    ⟨1,zero_le_one,fun p _ => (huj p).le⟩ hxy hy hparallel (2*b) (by positivity) hsmall hd
  intro I₀ I₁
  have hi : I₀ ≤ 4 * C ^ 2 * I₁ := by
    calc
      I₀ = ‖x‖ ^ 2 := (nativeZeroForm_toH_norm_sq L hν.ne' z₀ η hη).symm
      _ ≤ (2 * C * ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxyBound 2
      _ = 4 * C ^ 2 * ‖a‖ ^ 2 := by ring
      _ = 4 * C ^ 2 * I₁ := by rw [show ‖a‖ ^ 2 = I₁ from toH_norm_sq L hν.ne' z₀ (outA η) hAη]
  refine ⟨hi,?_⟩
  intro hδ hgap
  constructor
  · calc
      16 * S.delta e ^ 2 * I₀ ≤ 16 * S.delta e ^ 2 * (4 * C ^ 2 * I₁) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (8 * S.delta e * C) ^ 2 * I₁ := by ring
  · simpa using pow_lt_pow_left₀ hgap (by positivity) (show (2:ℕ) ≠ 0 by decide)

end KnotHolonomy.ProofExecution20261113.OriginalAngularMatrixDifferenceControlsBothActualScalarGaps
