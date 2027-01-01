import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCompactLp
import KnotHolonomy.ContractRevision20261020.NativeCutoffDerivativeEstimate
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! A compact cutoff on the full normal cover is controlled by the
original physical L2 norms. The compact comparison and cutoff constants
are chosen before the scalar extension and its physical sources. The
normal axis is retained in the cutoff support and discarded only in
the already verified almost-everywhere measure comparison. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverCutoffL4
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeNormalComplementChart NativeNormalCoverCompactLp NativeCovariantCalculus

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The physical sources are explicit intermediate estimates. Their
actual tensor and first-covariant-tensor realization is supplied next
by the original orbifold lift and the genuine metric Kato theorem. -/
theorem actualNormalCover_cutoff_L4_from_physical_L2
    (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcompact : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ ASDGeometry.uniformizingSource G nu (D.normalCharts s))
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (F : Model 4 → ℝ),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G nu (D.normalCharts s)) →
      ∀ (N0 N1 : ASDGeometry.Complement G → ℝ),
      AEStronglyMeasurable N0 (μ.restrict
        (actualNormalComplementChart G (D.normalCharts s) q₀ ''
          actualCompactNormalCoordinates G nu (D.normalCharts s) q₀ (tsupport psi))) →
      AEStronglyMeasurable N1 (μ.restrict
        (actualNormalComplementChart G (D.normalCharts s) q₀ ''
          actualCompactNormalCoordinates G nu (D.normalCharts s) q₀ (tsupport psi))) →
      (∀ z : ASDAdjoint.OffAxisSource (G := G) nu (D.normalCharts s), z.val ∈ tsupport psi →
        ‖F z.val‖ ≤ ‖N0 (ASDAdjoint.coverPoint nu (D.normalCharts s) z)‖) →
      (∀ z : ASDAdjoint.OffAxisSource (G := G) nu (D.normalCharts s), z.val ∈ tsupport psi →
        ‖fderiv ℝ F z.val‖ ≤ L * ‖N1 (ASDAdjoint.coverPoint nu (D.normalCharts s) z)‖) →
      eLpNorm (fun z => psi z * F z) 4 volume ≤ C *
        (eLpNorm N0 2 (μ.restrict
          (actualNormalComplementChart G (D.normalCharts s) q₀ ''
            actualCompactNormalCoordinates G nu (D.normalCharts s) q₀ (tsupport psi))) +
         eLpNorm N1 2 (μ.restrict
          (actualNormalComplementChart G (D.normalCharts s) q₀ ''
            actualCompactNormalCoordinates G nu (D.normalCharts s) q₀ (tsupport psi)))) := by
  let U := ASDGeometry.uniformizingSource G nu (D.normalCharts s)
  have hU : IsOpen U := (D.normalCharts s).chart.open_source.preimage
    (ASDGeometry.normalUniformizingCoordinates_continuous nu)
  let muP := μ.restrict (actualNormalComplementChart G (D.normalCharts s) q₀ ''
    actualCompactNormalCoordinates G nu (D.normalCharts s) q₀ (tsupport psi))
  obtain ⟨c,hc,htransfer⟩ := actualNormalCover_fullCompact_eLpNorm_bound
    (W := ℝ) (V := ℝ) G nu hnu D hD μ hμ q₀ s (tsupport psi) hcompact hsub
  obtain ⟨B,hB,hcutoff⟩ := nativeCutoff_uniform_L4_bound U hU psi hpsi hcompact hsub
  let M : ℝ≥0∞ := (ENNReal.ofReal c ^ (1 / (2 : ℝ)))⁻¹
  have hM : M < ⊤ := ENNReal.inv_lt_top.mpr
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top)
  let A : ℝ≥0∞ := nativeFourSobolevConstant * 4 * ENNReal.ofReal B * M
  let C : ℝ≥0∞ := A * (1 + ENNReal.ofReal L)
  have hA : A < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (by norm_num))
      ENNReal.ofReal_lt_top) hM
  refine ⟨C,ENNReal.mul_lt_top hA (ENNReal.add_lt_top.mpr
    ⟨by norm_num,ENNReal.ofReal_lt_top⟩),?_⟩
  intro F hF N0 N1 hN0 hN1 hzero hfirst
  have hFmeas : AEStronglyMeasurable F (volume.restrict (tsupport psi)) :=
    (hF.continuousOn.mono hsub).aestronglyMeasurable (isClosed_tsupport psi).measurableSet
  have hFLp : eLpNorm F 2 (volume.restrict (tsupport psi)) ≤ M * eLpNorm N0 2 muP := by
    simpa only [ENNReal.toReal_ofNat] using
      htransfer 2 (by norm_num) (by norm_num) F hFmeas N0 hN0 hzero
  have hpartials (i : Fin 4) :
      eLpNorm (fun z => fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ i))
        2 (volume.restrict (tsupport psi)) ≤ M * ENNReal.ofReal L * eLpNorm N1 2 muP := by
    let e : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ i
    have hd : AEStronglyMeasurable (fun z => fderiv ℝ F z e)
        (volume.restrict (tsupport psi)) :=
      (((hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).mono
        hsub).aestronglyMeasurable (isClosed_tsupport psi).measurableSet
    have hb := htransfer 2 (by norm_num) (by norm_num) (fun z => fderiv ℝ F z e) hd
      (L • N1) (hN1.const_smul L) (by
        intro z hz
        calc
          _ ≤ ‖fderiv ℝ F z.val‖ * ‖e‖ := (fderiv ℝ F z.val).le_opNorm e
          _ = ‖fderiv ℝ F z.val‖ := by
            rw [show ‖e‖ = 1 from (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i,mul_one]
          _ ≤ L * ‖N1 (ASDAdjoint.coverPoint nu (D.normalCharts s) z)‖ := hfirst z hz
          _ = _ := by simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hL])
    simpa only [ENNReal.toReal_ofNat,eLpNorm_const_smul,Real.enorm_eq_ofReal hL,mul_assoc]
      using hb
  have hmain : eLpNorm (fun z => psi z * F z) 4 volume ≤
      A * (eLpNorm N0 2 muP + ENNReal.ofReal L * eLpNorm N1 2 muP) := by
    calc
      _ ≤ nativeFourSobolevConstant * ∑ i : Fin 4, ENNReal.ofReal B *
          (eLpNorm (fun z => fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ i))
            2 (volume.restrict (tsupport psi)) + eLpNorm F 2 (volume.restrict (tsupport psi))) :=
        hcutoff F hF
      _ ≤ nativeFourSobolevConstant * ∑ _i : Fin 4, ENNReal.ofReal B *
          (M * ENNReal.ofReal L * eLpNorm N1 2 muP + M * eLpNorm N0 2 muP) := by
        apply _root_.mul_le_mul_right
        exact Finset.sum_le_sum (fun i _ => _root_.mul_le_mul_right
          (add_le_add (hpartials i) hFLp) _)
      _ = _ := by simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]; dsimp only [A]; ring
  apply hmain.trans
  have hsmall : eLpNorm N0 2 muP + ENNReal.ofReal L * eLpNorm N1 2 muP ≤
      (1 + ENNReal.ofReal L) * (eLpNorm N0 2 muP + eLpNorm N1 2 muP) := by
    calc
      _ ≤ (1 + ENNReal.ofReal L) * eLpNorm N0 2 muP +
          (1 + ENNReal.ofReal L) * eLpNorm N1 2 muP := by
        apply add_le_add
        · simpa only [one_mul] using _root_.mul_le_mul_left
            (show (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal L from le_add_of_nonneg_right bot_le)
            (eLpNorm N0 2 muP)
        · exact _root_.mul_le_mul_left
            (show ENNReal.ofReal L ≤ 1 + ENNReal.ofReal L from le_add_of_nonneg_left bot_le)
            (eLpNorm N1 2 muP)
      _ = _ := by rw [mul_add]
  calc
    _ ≤ A * ((1 + ENNReal.ofReal L) * (eLpNorm N0 2 muP + eLpNorm N1 2 muP)) :=
      _root_.mul_le_mul_right hsmall A
    _ = _ := (mul_assoc A (1 + ENNReal.ofReal L) _).symm

#print axioms actualNormalCover_cutoff_L4_from_physical_L2

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverCutoffL4
