import KnotHolonomy.ContractRevision20261030.NativeTubeCesaroCutoff
import KnotHolonomy.ContractRevision20261020.NativeConeHessianLinearGraph
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
The native critical cutoffs are extended through the actual outer tube
collar.  Every original smooth 0+1 field thereby supplies literal original
compact smooth core approximants.  Compactness is the already proved true
exterior compactness in Complement K, not compactness of a punctured ambient
set.  No maximal-to-minimal claim is made before output convergence is proved.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261030.NativeTubeCesaroCutoff

private theorem sourceAxisCutoff_zero {r : ℝ} (hr : 0 < r) (x : Source)
    (hx : ‖x.2‖ ≤ r) : nativeTubeSourceAxisCutoff r x = 0 := by
  have hn : ‖r⁻¹ • x.2‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_mul_inv,mul_comm] using (div_le_one hr).mpr hx
  simp only [nativeTubeSourceAxisCutoff,nativeTubeRadialBump_one _ hn,sub_self]

private theorem sourceAxisCutoff_one {r : ℝ} (hr : 0 < r) (x : Source)
    (hx : 2*r ≤ ‖x.2‖) : nativeTubeSourceAxisCutoff r x = 1 := by
  have hn : 2 ≤ ‖r⁻¹ • x.2‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_mul_inv,mul_comm] using (le_div_iff₀ hr).mpr hx
  simp only [nativeTubeSourceAxisCutoff,nativeTubeRadialBump_zero _ hn,sub_zero]

theorem nativeTubeSourceCesaroCutoff_bounds (R : ℝ) (n : ℕ) (x : Source) :
    0 ≤ nativeTubeSourceCesaroCutoff R n x ∧ nativeTubeSourceCesaroCutoff R n x ≤ 1 := by
  have hbase (r : ℝ) : 0 ≤ nativeTubeSourceAxisCutoff r x ∧
      nativeTubeSourceAxisCutoff r x ≤ 1 := by
    have h := nativeTubeRadialBump_bounds (r⁻¹ • x.2)
    dsimp only [nativeTubeSourceAxisCutoff]
    constructor <;> linarith
  have hc : 0 < ((n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hs0 : 0 ≤ ∑ j : Fin (n+1),
      nativeTubeSourceAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x :=
    Finset.sum_nonneg (fun j _ => (hbase _).1)
  have hs1 : (∑ j : Fin (n+1),
      nativeTubeSourceAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x) ≤ ((n+1 : ℕ) : ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (n+1)) _ =>
        (hbase (nativeTubeSeparatedRadius R (n+j.val))).2))
  refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) hs0,?_⟩
  change ((n+1 : ℕ) : ℝ)⁻¹ * _ ≤ 1
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * ((n+1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hc.le)
    _ = 1 := inv_mul_cancel₀ hc.ne'

theorem nativeTubeSourceCesaroCutoff_zero {R : ℝ} (hR : 0 < R) (n : ℕ) (x : Source)
    (hx : ‖x.2‖ ≤ nativeTubeSeparatedRadius R (2*n)) :
    nativeTubeSourceCesaroCutoff R n x = 0 := by
  have hz (j : Fin (n+1)) :
      nativeTubeSourceAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x = 0 := by
    apply sourceAxisCutoff_zero (nativeTubeSeparatedRadius_pos hR _) x
    exact hx.trans (nativeTubeSeparatedRadius_antitone hR.le (by omega))
  simp only [nativeTubeSourceCesaroCutoff,hz,Finset.sum_const_zero,mul_zero]

theorem nativeTubeSourceCesaroCutoff_one {R : ℝ} (hR : 0 < R) (n : ℕ) (x : Source)
    (hx : 2 * nativeTubeSeparatedRadius R n ≤ ‖x.2‖) :
    nativeTubeSourceCesaroCutoff R n x = 1 := by
  have ho (j : Fin (n+1)) :
      nativeTubeSourceAxisCutoff (nativeTubeSeparatedRadius R (n+j.val)) x = 1 := by
    apply sourceAxisCutoff_one (nativeTubeSeparatedRadius_pos hR _) x
    exact (mul_le_mul_of_nonneg_left
      (nativeTubeSeparatedRadius_antitone hR.le (Nat.le_add_right _ _)) (by norm_num)).trans hx
  simp only [nativeTubeSourceCesaroCutoff,ho,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (by positivity)

def nativeConeCesaroBaseRadius (K : Representative) : ℝ := innerRadius K / 4

theorem nativeConeCesaroBaseRadius_pos (K : Representative) :
    0 < nativeConeCesaroBaseRadius K := div_pos (innerRadius_pos K) (by norm_num)

theorem nativeConeCesaroRadius_le_inner (K : Representative) (n : ℕ) :
    2 * nativeTubeSeparatedRadius (nativeConeCesaroBaseRadius K) n < innerRadius K := by
  have h : nativeTubeSeparatedRadius (nativeConeCesaroBaseRadius K) n ≤
      nativeConeCesaroBaseRadius K := by
    simpa only [nativeTubeSeparatedRadius,pow_zero,mul_one] using
      nativeTubeSeparatedRadius_antitone (nativeConeCesaroBaseRadius_pos K).le (Nat.zero_le n)
  calc
    _ ≤ 2 * nativeConeCesaroBaseRadius K := mul_le_mul_of_nonneg_left h (by norm_num)
    _ < innerRadius K := by
      dsimp only [nativeConeCesaroBaseRadius]
      linarith [innerRadius_pos K]

def nativeConeCesaroCutoff (K : Representative) (n : ℕ) (p : Complement K) : ℝ := by
  classical
  exact if p ∈ puncturedTube K then
    nativeTubeSourceCesaroCutoff (nativeConeCesaroBaseRadius K) n (tubeInverse K p)
  else 1

theorem nativeConeCesaroCutoff_bounds (K : Representative) (n : ℕ) (p : Complement K) :
    0 ≤ nativeConeCesaroCutoff K n p ∧ nativeConeCesaroCutoff K n p ≤ 1 := by
  classical
  by_cases hp : p ∈ puncturedTube K
  · simpa only [nativeConeCesaroCutoff,if_pos hp] using
      nativeTubeSourceCesaroCutoff_bounds (nativeConeCesaroBaseRadius K) n (tubeInverse K p)
  · simp only [nativeConeCesaroCutoff,if_neg hp,zero_le_one,le_refl,and_self]

/-- The outer collar is identically one, including its genuine neighborhood
outside the tube.  No smoothness of the totalized inverse is used there. -/
theorem nativeConeCesaroCutoff_one_off_cutoffRegion (K : Representative) (n : ℕ)
    (p : Complement K) (hp : p ∉ cutoffRegion K) : nativeConeCesaroCutoff K n p = 1 := by
  classical
  by_cases ht : p ∈ puncturedTube K
  · have hr : outerRadius K ≤ ‖(tubeInverse K p).2‖ := by
      by_contra hn
      apply hp
      exact ⟨tubeInverse K p,(lt_of_not_ge hn).le,tubeInverse_right_inv K ht⟩
    rw [nativeConeCesaroCutoff,if_pos ht]
    apply nativeTubeSourceCesaroCutoff_one (nativeConeCesaroBaseRadius_pos K)
    exact (nativeConeCesaroRadius_le_inner K n).le.trans
      ((innerRadius_lt_outerRadius K).le.trans hr)
  · simp only [nativeConeCesaroCutoff,if_neg ht]

theorem nativeConeCesaroCutoff_contMDiff (K : Representative) (n : ℕ) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (nativeConeCesaroCutoff K n) := by
  classical
  intro p
  by_cases hp : p ∈ puncturedTube K
  · have h := (nativeTubeSourceCesaroCutoff_contMDiff (nativeConeCesaroBaseRadius K) n).contMDiffAt.comp p
      (tubeInverse_contMDiffAt K hp)
    apply h.congr_of_eventuallyEq
    filter_upwards [(puncturedTube_isOpen K).mem_nhds hp] with q hq
    exact if_pos hq
  · have hc : p ∉ cutoffRegion K := fun h => hp (cutoffRegion_subset_puncturedTube K h)
    apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(cutoffRegion_isClosed K).isOpen_compl.mem_nhds hc] with q hq
    exact nativeConeCesaroCutoff_one_off_cutoffRegion K n q hq

theorem nativeConeCesaroCutoff_zero_inner (K : Representative) (n : ℕ)
    (p : Complement K)
    (hp : p ∈ complementTubeBall K
      (nativeTubeSeparatedRadius (nativeConeCesaroBaseRadius K) (2*n))) :
    nativeConeCesaroCutoff K n p = 0 := by
  have hr0 := nativeTubeSeparatedRadius_pos (nativeConeCesaroBaseRadius_pos K) (2*n)
  have hr : nativeTubeSeparatedRadius (nativeConeCesaroBaseRadius K) (2*n) ≤ tubeRadius K := by
    have h := nativeConeCesaroRadius_le_inner K (2*n)
    have h2 := (innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)
    linarith
  obtain ⟨ht,hh⟩ := (mem_complementTubeBall_iff K hr p).mp hp
  rw [nativeConeCesaroCutoff,if_pos ht]
  exact nativeTubeSourceCesaroCutoff_zero (nativeConeCesaroBaseRadius_pos K) n _ hh.le

/-- The SAME global scalar cutoff is compactly supported in the actual
knot complement, since it vanishes on a positive smaller tube. -/
theorem nativeConeCesaroCutoff_hasCompactSupport (K : Representative) (n : ℕ) :
    HasCompactSupport (nativeConeCesaroCutoff K n) := by
  have hr0 := nativeTubeSeparatedRadius_pos (nativeConeCesaroBaseRadius_pos K) (2*n)
  have hr : nativeTubeSeparatedRadius (nativeConeCesaroBaseRadius K) (2*n) ≤ tubeRadius K := by
    have h := nativeConeCesaroRadius_le_inner K (2*n)
    have h2 := (innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)
    linarith
  apply HasCompactSupport.of_support_subset_isCompact
    (complementTubeBall_compl_isCompact K hr0 hr)
  intro p hp
  exact fun hin => hp (nativeConeCesaroCutoff_zero_inner K n p hin)

theorem nativeConeCesaroCutoff_eventually_one (K : Representative) (p : Complement K) :
    ∀ᶠ n in atTop, nativeConeCesaroCutoff K n p = 1 := by
  classical
  by_cases hp : p ∈ puncturedTube K
  · have hn : 0 < ‖(tubeInverse K p).2‖ := norm_pos_iff.mpr (tubeInverse_normal_ne_zero K hp)
    have ht : Tendsto (fun n => 2 * nativeTubeSeparatedRadius (nativeConeCesaroBaseRadius K) n)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (nativeTubeSeparatedRadius_tendsto (nativeConeCesaroBaseRadius K)).const_mul 2
    filter_upwards [ht.eventually (gt_mem_nhds hn)] with n hn
    rw [nativeConeCesaroCutoff,if_pos hp]
    exact nativeTubeSourceCesaroCutoff_one (nativeConeCesaroBaseRadius_pos K) n _ hn.le
  · exact Eventually.of_forall (fun n => by simp only [nativeConeCesaroCutoff,if_neg hp])

/-- The derivative support lies in the genuine inner tube.  At each
point outside it the SAME global cutoff equals one on a neighborhood. -/
theorem nativeConeCesaroCutoff_eventually_one_off_inner (K : Representative) (n : ℕ)
    (p : Complement K) (hp : p ∉ complementTubeBall K (innerRadius K)) :
    nativeConeCesaroCutoff K n =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := by
  classical
  by_cases ht : p ∈ puncturedTube K
  · have hRt : innerRadius K ≤ tubeRadius K :=
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
    have hr : innerRadius K ≤ ‖(tubeInverse K p).2‖ := by
      apply le_of_not_gt
      intro hh
      exact hp ((mem_complementTubeBall_iff K hRt p).mpr ⟨ht,hh⟩)
    have hcont : ContinuousAt (fun q : Complement K => ‖(tubeInverse K q).2‖) p :=
      (tubeInverse_contMDiffAt K ht).continuousAt.snd.norm
    have he : ∀ᶠ q in 𝓝 p,
        2 * nativeTubeSeparatedRadius (nativeConeCesaroBaseRadius K) n <
          ‖(tubeInverse K q).2‖ :=
      hcont.eventually (lt_mem_nhds ((nativeConeCesaroRadius_le_inner K n).trans_le hr))
    filter_upwards [(puncturedTube_isOpen K).mem_nhds ht,he] with q hq hnorm
    rw [nativeConeCesaroCutoff,if_pos hq]
    exact nativeTubeSourceCesaroCutoff_one (nativeConeCesaroBaseRadius_pos K) n _ hnorm.le
  · have hc : p ∉ cutoffRegion K := fun h => ht (cutoffRegion_subset_puncturedTube K h)
    filter_upwards [(cutoffRegion_isClosed K).isOpen_compl.mem_nhds hc] with q hq
    exact nativeConeCesaroCutoff_one_off_cutoffRegion K n q hq

def nativeConeSmoothMultiply (K : Representative) (f : Complement K → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f) (u : SmoothExtended K) : SmoothExtended K :=
  (coneSmoothSectionMultiply K f hf u.1,
    ⟨fun p => f p • u.2 p,hf.smul_section u.2.contMDiff⟩)

theorem nativeConeSmoothMultiply_coordinates (K : Representative) (nu : ℝ) (z0 : Circle)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z0 (smoothNativeField K (nativeConeSmoothMultiply K f hf u)) p =
      f p • fieldCoordinates K nu z0 (smoothNativeField K u) p := by
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

/-- Every original smooth field gives an honest original compact smooth
core approximant, with no compact support assumption on the original. -/
def nativeConeCesaroCore (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : SmoothExtended K) (n : ℕ) : nativeCompactSmoothCore K nu z0 := by
  refine ⟨nativeConeSmoothMultiply K (nativeConeCesaroCutoff K n)
    (nativeConeCesaroCutoff_contMDiff K n) u,?_⟩
  change HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K
    (nativeConeSmoothMultiply K (nativeConeCesaroCutoff K n)
      (nativeConeCesaroCutoff_contMDiff K n) u)))
  have he : fieldCoordinates K nu z0 (smoothNativeField K
      (nativeConeSmoothMultiply K (nativeConeCesaroCutoff K n)
        (nativeConeCesaroCutoff_contMDiff K n) u)) =
      (fun p => nativeConeCesaroCutoff K n p • fieldCoordinates K nu z0 (smoothNativeField K u) p) :=
    funext (nativeConeSmoothMultiply_coordinates K nu z0 _ _ u)
  rw [he]
  exact (nativeConeCesaroCutoff_hasCompactSupport K n).smul_right

theorem nativeConeCesaroCore_coordinates (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : SmoothExtended K) (n : ℕ) (p : Complement K) :
    nativeCompactCoreCoordinateMap K z0 (nativeConeCesaroCore K nu z0 u n) p =
      nativeConeCesaroCutoff K n p • fieldCoordinates K nu z0 (smoothNativeField K u) p :=
  nativeConeSmoothMultiply_coordinates K nu z0 _ _ u p

/-- Value convergence holds for every SAME original L2 coefficient.  It
also applies to the fixed original Hessian output, before the commutator is
estimated.  This uses the literal cutoffs and the original measure. -/
theorem nativeConeCesaroCutoff_L2_value_tendsto (K : Representative) (nu : ℝ)
    (f : Complement K → RealForm) (hf : MemLp f 2 (patchedConeMeasure K nu)) :
    Tendsto (fun n => eLpNorm
      (fun p => nativeConeCesaroCutoff K n p • f p - f p) 2 (patchedConeMeasure K nu))
      atTop (𝓝 0) := by
  let mu := patchedConeMeasure K nu
  let F (n : ℕ) (p : Complement K) := nativeConeCesaroCutoff K n p • f p - f p
  have hF (n : ℕ) : AEStronglyMeasurable (F n) mu :=
    (((nativeConeCesaroCutoff_contMDiff K n).continuous.aestronglyMeasurable).smul
      hf.aestronglyMeasurable).sub hf.aestronglyMeasurable
  have hb (n : ℕ) (p : Complement K) : ‖F n p‖ₑ^2 ≤ ‖f p‖ₑ^2 := by
    have hc := nativeConeCesaroCutoff_bounds K n p
    have ha : |nativeConeCesaroCutoff K n p - 1| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    have hn : ‖F n p‖ ≤ ‖f p‖ := by
      change ‖nativeConeCesaroCutoff K n p • f p - f p‖ ≤ _
      have he : nativeConeCesaroCutoff K n p • f p - f p =
          (nativeConeCesaroCutoff K n p - 1) • f p := by
        rw [sub_smul,one_smul]
      rw [he,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _)
    apply ENNReal.pow_le_pow_left
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hn
  have hfin : (∫⁻ p, ‖f p‖ₑ^2 ∂mu) ≠ ⊤ := by
    have he : eLpNorm f 2 mu ^ (2 : ℕ) = ∫⁻ p, ‖f p‖ₑ^(2 : ℕ) ∂mu := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
        hf.aestronglyMeasurable
    have hnorm : eLpNorm f 2 mu ≠ ⊤ := hf.eLpNorm_ne_top
    rw [← he]
    finiteness
  have hl : Tendsto (fun n => ∫⁻ p, ‖F n p‖ₑ^2 ∂mu) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence'
      (μ := mu) (F := fun n p => ‖F n p‖ₑ^2) (f := fun _ => 0)
      (fun p => ‖f p‖ₑ^2)
      (fun n => (hF n).enorm.pow_const 2)
      (fun n => Eventually.of_forall (hb n)) hfin (Eventually.of_forall (fun p => by
        apply tendsto_const_nhds.congr'
        filter_upwards [nativeConeCesaroCutoff_eventually_one K p] with n hn
        simp only [F,hn,one_smul,sub_self,enorm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]))
    simpa only [lintegral_zero] using h
  have he (n : ℕ) : eLpNorm (F n) 2 mu =
      (∫⁻ p, ‖F n p‖ₑ^2 ∂mu)^((1 : ℝ)/2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hF n)]
    norm_num
  have h := hl.ennrpow_const ((1 : ℝ)/2)
  simpa only [← he,ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using h

#print axioms nativeConeCesaroCutoff_contMDiff
#print axioms nativeConeCesaroCutoff_hasCompactSupport
#print axioms nativeConeCesaroCore_coordinates
#print axioms nativeConeCesaroCutoff_L2_value_tendsto
end KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore
