import KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeReferenceCoefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual normal-angle construction and original angular-covector transport draft.
All actual source inputs are derived from the frozen R1 theorem; no differential
identity is accepted as an Input. This source has not been run through Native.
Root gate/official registration/resource admission are required before Native.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family
open KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011
open KnotHolonomy.ProofExecution20261021
open SourceMarkedFamilyAlignment
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNativeNormalAngle.LAST.txt" "NORMAL_ANGLE_START_NOT_PASS")
  Lean.logInfo "NORMAL_ANGLE_START_NOT_PASS"

/-- Actual radius from the original R1 existence proof, no supplied radius input. -/
def angleRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  Classical.choose (SourceNativeTubeTransition.actual_uniform_principal_half_plane m hm)

def angleGap (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  Classical.choose (Classical.choose_spec
    (SourceNativeTubeTransition.actual_uniform_principal_half_plane m hm))

def angleSourceOpen (m : ℕ) (hm : 2 ≤ m) : TopologicalSpace.Opens Source :=
  ⟨{p | 0 < ‖p.2‖ ∧ ‖p.2‖ < angleRadius m hm},
    (isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)⟩

def actualNormal (m : ℕ) (hm : 2 ≤ m) (p : Source) : E2 :=
  SourceNativeTubeTransition.normal m hm p.1 p.2

def normalNumerator (m : ℕ) (hm : 2 ≤ m) (p : Source) : ℂ :=
  SourceNativeTubeTransition.normalComplex (actualNormal m hm p)

def normalDenominator (m : ℕ) (hm : 2 ≤ m) (p : Source) : ℂ :=
  SourceNativeTubeTransition.phase m hm p.1 * star (SourceNativeTubeTransition.normalComplex p.2)

def normalRatio (m : ℕ) (hm : 2 ≤ m) (p : Source) : ℂ :=
  normalNumerator m hm p / normalDenominator m hm p

def normalAngle (m : ℕ) (hm : 2 ≤ m) (p : Source) : ℝ :=
  Real.arctan ((normalRatio m hm p).im / (normalRatio m hm p).re)

/-- Literal Maurer covector of the complex unit phase, no global argument. -/
def phaseMaurer (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ
    (SourceNativeTubeTransition.phase m hm s)⁻¹).comp
      (mvfderiv (𝓡 1) (SourceNativeTubeTransition.phase m hm) s))

def nativeNormalAngle (m : ℕ) (hm : 2 ≤ m)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) : ℝ :=
  normalAngle m hm (x : Source)

theorem angleRadius_pos (m : ℕ) (hm : 2 ≤ m) : 0 < angleRadius m hm :=
  (Classical.choose_spec (Classical.choose_spec
    (SourceNativeTubeTransition.actual_uniform_principal_half_plane m hm))).1

theorem angleRadius_le (m : ℕ) (hm : 2 ≤ m) :
    angleRadius m hm ≤ tubeRadius (sourceRepresentative m) :=
  (Classical.choose_spec (Classical.choose_spec
    (SourceNativeTubeTransition.actual_uniform_principal_half_plane m hm))).2.1

theorem angleGap_pos (m : ℕ) (hm : 2 ≤ m) : 0 < angleGap m hm :=
  (Classical.choose_spec (Classical.choose_spec
    (SourceNativeTubeTransition.actual_uniform_principal_half_plane m hm))).2.2.1

theorem angleSource_subset_transitionRegion (m : ℕ) (hm : 2 ≤ m) :
    (angleSourceOpen m hm : Set Source) ⊆ SourceNativeTubeTransition.transitionRegion m hm := by
  intro p hp
  have h := Classical.choose_spec (Classical.choose_spec
    (SourceNativeTubeTransition.actual_uniform_principal_half_plane m hm))
  exact (h.2.2.2.2.2.1 p.1 p.2 hp.2.le).1

theorem angleSource_subset_nativeSource (m : ℕ) (hm : 2 ≤ m) :
    (angleSourceOpen m hm : Set Source) ⊆ (nativeTubeSourceOpen (sourceRepresentative m) : Set Source) := by
  intro p hp
  exact ⟨hp.2.trans_le (angleRadius_le m hm), norm_pos_iff.mp hp.1⟩

private theorem phase_ne_zero (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    SourceNativeTubeTransition.phase m hm s ≠ 0 := by
  intro hz
  have h := SourceNativeTubeTransition.phase_norm m hm s
  simpa only [hz, norm_zero, zero_ne_one] using h

theorem normalDenominator_ne_zero (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (angleSourceOpen m hm : Set Source)) : normalDenominator m hm p ≠ 0 := by
  apply mul_ne_zero (phase_ne_zero m hm p.1)
  apply star_ne_zero.mpr
  intro hz
  have h := SourceNativeTubeTransition.normalComplex_norm p.2
  rw [hz, norm_zero] at h
  exact (ne_of_gt hp.1) h.symm

theorem normalRatio_re_bound (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (angleSourceOpen m hm : Set Source)) :
    angleGap m hm / 2 ≤ (normalRatio m hm p).re := by
  have h := Classical.choose_spec (Classical.choose_spec
    (SourceNativeTubeTransition.actual_uniform_principal_half_plane m hm))
  exact h.2.2.2.2.2.2 p.1 p.2 (norm_pos_iff.mp hp.1) hp.2.le

theorem normalRatio_re_pos (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (angleSourceOpen m hm : Set Source)) : 0 < (normalRatio m hm p).re :=
  (half_pos (angleGap_pos m hm)).trans_le (normalRatio_re_bound m hm p hp)

theorem actualNormal_ne_zero (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (angleSourceOpen m hm : Set Source)) : actualNormal m hm p ≠ 0 := by
  intro hz
  have h := normalRatio_re_pos m hm p hp
  simp only [normalRatio, normalNumerator, hz, map_zero, zero_div, Complex.zero_re] at h
  exact (lt_irrefl 0) h

/-- Equality of the two ACTUAL original real/imaginary normal coordinate maps. -/
theorem normalComplex_eq_original : SourceNativeTubeTransition.normalComplex =
    ReferenceConnection.normalComplexCLM := by
  ext z
  rw [SourceNativeTubeTransition.normalComplex_apply, SingularAnalysis.NormalCone.normalComplexCLM_coordinates]
  apply Complex.ext <;> simp

theorem thetaForm_actual_complex (z w : E2) :
    SingularAnalysis.NormalCone.thetaForm z w =
      ((SourceNativeTubeTransition.normalComplex z)⁻¹ *
        SourceNativeTubeTransition.normalComplex w).im := by
  rw [normalComplex_eq_original]
  rfl

private theorem complexMul_contMDiff :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun q : ℂ × ℂ => q.1 * q.2) :=
  (contDiff_fst.mul contDiff_snd).contMDiff

theorem actualNormal_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel 𝓘(ℝ, E2) ∞ (actualNormal m hm) (angleSourceOpen m hm) := by
  intro p hp
  have h := (SourceNativeTubeTransition.transition_contMDiffOn m hm).contMDiffAt
    ((SourceNativeTubeTransition.transitionRegion_isOpen m hm).mem_nhds
      (angleSource_subset_transitionRegion m hm hp))
  exact (contMDiffAt_snd.comp p h).contMDiffWithinAt

theorem normalDenominator_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ (normalDenominator m hm) := by
  have hc : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞
      (fun p : Source => SourceNativeTubeTransition.phase m hm p.1) :=
    (SourceNativeTubeTransition.phase_contMDiff m hm).comp contMDiff_fst
  have hj : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞
      (fun p : Source => SourceNativeTubeTransition.normalComplex p.2) :=
    SourceNativeTubeTransition.normalComplex.contMDiff.comp contMDiff_snd
  have hs : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞
      (fun p : Source => star (SourceNativeTubeTransition.normalComplex p.2)) :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hj
  exact complexMul_contMDiff.comp (hc.prodMk_space hs)

theorem normalRatio_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel 𝓘(ℝ, ℂ) ∞ (normalRatio m hm) (angleSourceOpen m hm) := by
  intro p hp
  have hN := (actualNormal_contMDiffOn m hm).contMDiffAt ((angleSourceOpen m hm).isOpen.mem_nhds hp)
  have hH := (SourceNativeTubeTransition.normalComplex.contDiff (n := ∞)).contMDiff.contMDiffAt.comp p hN
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (normalDenominator m hm p) :=
    contDiffAt_id.inv (normalDenominator_ne_zero m hm p hp)
  have hInv := hi.contMDiffAt.comp p (normalDenominator_contMDiff m hm p)
  have hmul := complexMul_contMDiff.contMDiffAt.comp p (hH.prodMk_space hInv)
  have heq : normalRatio m hm = (fun q : Source =>
      SourceNativeTubeTransition.normalComplex (actualNormal m hm q) *
        (normalDenominator m hm q)⁻¹) := by
    funext q
    exact div_eq_mul_inv (normalNumerator m hm q) (normalDenominator m hm q)
  rw [heq]
  exact hmul.contMDiffWithinAt

theorem normalAngle_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (normalAngle m hm) (angleSourceOpen m hm) := by
  intro p hp
  have hQ := (normalRatio_contMDiffOn m hm).contMDiffAt ((angleSourceOpen m hm).isOpen.mem_nhds hp)
  have hx := Complex.reCLM.contMDiff.contMDiffAt.comp p hQ
  have hy := Complex.imCLM.contMDiff.contMDiffAt.comp p hQ
  have hi : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹) (normalRatio m hm p).re :=
    contDiffAt_id.inv (ne_of_gt (normalRatio_re_pos m hm p hp))
  have ht := hy.mul (hi.contMDiffAt.comp p hx)
  have ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.arctan :=
    (Real.contDiff_arctan : ContDiff ℝ ∞ Real.arctan).contMDiff
  have hu := ha.contMDiffAt.comp p ht
  have heq : normalAngle m hm = (fun q : Source =>
      Real.arctan (Complex.imCLM (normalRatio m hm q) *
        (Complex.reCLM (normalRatio m hm q))⁻¹)) := by
    funext q
    dsimp only [normalAngle]
    rw [div_eq_mul_inv]
    rfl
  rw [heq]
  exact hu.contMDiffWithinAt

@[simp] theorem phaseMaurer_apply (m : ℕ) (hm : 2 ≤ m) (s : Circle)
    (u : TangentSpace (𝓡 1) s) :
    phaseMaurer m hm s u = ((SourceNativeTubeTransition.phase m hm s)⁻¹ *
      mvfderiv (𝓡 1) (SourceNativeTubeTransition.phase m hm) s u).im := rfl

theorem phaseMaurer_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 1) Circle => phaseMaurer m hm u.proj u.2) := by
  have hv : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℂ) ∞
      (fun u : TangentBundle (𝓡 1) Circle =>
        mvfderiv (𝓡 1) (SourceNativeTubeTransition.phase m hm) u.proj u.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).comp
      ((SourceNativeTubeTransition.phase_contMDiff m hm).contMDiff_tangentMap (by simp))
  have hb : ContMDiff (𝓡 1).tangent (𝓡 1) ∞
      (fun u : TangentBundle (𝓡 1) Circle => u.proj) := Bundle.contMDiff_proj _
  have hc := (SourceNativeTubeTransition.phase_contMDiff m hm).comp hb
  intro u
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹)
      (SourceNativeTubeTransition.phase m hm u.proj) :=
    contDiffAt_id.inv (phase_ne_zero m hm u.proj)
  have hinv := hi.contMDiffAt.comp u (hc u)
  have hp := complexMul_contMDiff.contMDiffAt.comp u (hinv.prodMk_space (hv u))
  exact (Complex.imCLM.contMDiff.contMDiffAt.comp u hp)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeNormalAngle.LAST.txt" "NORMAL_ANGLE_A0_JOINT_SMOOTH_WRITTEN_NOT_PASS")
  Lean.logInfo "NORMAL_ANGLE_A0_JOINT_SMOOTH_WRITTEN_NOT_PASS"

/- The following helpers are proved from the existing real calculus API.
They are not additional hypotheses on the actual transition. -/
private theorem mvfderiv_linear_apply
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] G) (f : Source → F) (p : Source)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, F) f p)
    (v : TangentSpace sourceModel p) :
    mvfderiv sourceModel (fun q => T (f q)) p v = T (mvfderiv sourceModel f p v) := by
  change mvfderiv sourceModel (T ∘ f) p v = _
  rw [mvfderiv_comp p T.differentiableAt.mdifferentiableAt hf,
    mvfderiv_eq_fderiv, T.fderiv]
  rfl

private theorem mfderiv_complex_pair_apply (f g : Source → ℂ) (p : Source)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) f p)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) g p)
    (v : TangentSpace sourceModel p) :
    mfderiv sourceModel 𝓘(ℝ, ℂ × ℂ) (fun q => (f q, g q)) p v =
      (mvfderiv sourceModel f p v, mvfderiv sourceModel g p v) := by
  have hp := hf.prodMk_space hg
  apply Prod.ext
  · have h := mvfderiv_linear_apply (ContinuousLinearMap.fst ℝ ℂ ℂ)
      (fun q => (f q, g q)) p hp v
    change mvfderiv sourceModel f p v =
      (mfderiv sourceModel 𝓘(ℝ, ℂ × ℂ) (fun q => (f q, g q)) p v).1 at h
    exact h.symm
  · have h := mvfderiv_linear_apply (ContinuousLinearMap.snd ℝ ℂ ℂ)
      (fun q => (f q, g q)) p hp v
    change mvfderiv sourceModel g p v =
      (mfderiv sourceModel 𝓘(ℝ, ℂ × ℂ) (fun q => (f q, g q)) p v).2 at h
    exact h.symm

private theorem mvfderiv_complex_mul_apply (f g : Source → ℂ) (p : Source)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) f p)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) g p)
    (v : TangentSpace sourceModel p) :
    mvfderiv sourceModel (fun q => f q * g q) p v =
      f p * mvfderiv sourceModel g p v + mvfderiv sourceModel f p v * g p := by
  have hb0 := (ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.hasFDerivAt (f p, g p)
  have hb : HasFDerivAt (fun q : ℂ × ℂ => q.1 * q.2)
      ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.deriv (f p, g p)) (f p, g p) := by
    simpa only [ContinuousLinearMap.mul_apply'] using hb0
  have hp := hf.prodMk_space hg
  change mvfderiv sourceModel ((fun q : ℂ × ℂ => q.1 * q.2) ∘
    (fun q => (f q, g q))) p v = _
  rw [mvfderiv_comp p hb.differentiableAt.mdifferentiableAt hp,
    mvfderiv_eq_fderiv, hb.fderiv]
  change (ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.deriv (f p, g p)
    (mfderiv sourceModel 𝓘(ℝ, ℂ × ℂ) (fun q => (f q, g q)) p v) = _
  rw [mfderiv_complex_pair_apply f g p hf hg v]
  rfl

private theorem mvfderiv_complex_star_apply (f : Source → ℂ) (p : Source)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) f p)
    (v : TangentSpace sourceModel p) :
    mvfderiv sourceModel (fun q => star (f q)) p v =
      star (mvfderiv sourceModel f p v) :=
  mvfderiv_linear_apply Complex.conjCLE.toContinuousLinearMap f p hf v

private theorem halfPlaneAtan_hasFDerivAt (q : ℂ) (hq : 0 < q.re) :
    HasFDerivAt (fun z : ℂ => Real.arctan (z.im / z.re))
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ q⁻¹)) q := by
  have hx : q.re ≠ 0 := ne_of_gt hq
  have hq0 : q ≠ 0 := by
    intro h
    simpa only [h, Complex.zero_re, lt_self_iff_false] using hq
  have hn : q.re * q.re + q.im * q.im ≠ 0 := by
    simpa only [Complex.normSq_apply] using (ne_of_gt (Complex.normSq_pos.mpr hq0))
  have hi := (hasFDerivAt_inv hx).comp q Complex.reCLM.hasFDerivAt
  have ht := (Complex.imCLM.hasFDerivAt.mul hi).arctan
  have hden : 1 + (q.im * q.re⁻¹) ^ 2 ≠ 0 := by positivity
  have heq : (fun z : ℂ => Real.arctan (z.im / z.re)) =
      (fun z : ℂ => Real.arctan (z.im * z.re⁻¹)) := by
    funext z
    rw [div_eq_mul_inv]
  rw [heq]
  convert ht using 1
  · rfl
  · ext w
    change (q⁻¹ * w).im =
      (1 / (1 + (q.im * q.re⁻¹) ^ 2)) *
        (q.im * (w.re * (-(q.re ^ 2)⁻¹)) + q.re⁻¹ * w.im)
    simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    field_simp [hx, hn, hden]
    <;> ring

/-- The actual denominator factorization is a value equality even on the axis.
No regularity of the quotient on the axis is asserted. -/
theorem normalFactorization (m : ℕ) (hm : 2 ≤ m) (p : Source) :
    normalNumerator m hm p = SourceNativeTubeTransition.phase m hm p.1 *
      (star (SourceNativeTubeTransition.normalComplex p.2) * normalRatio m hm p) := by
  by_cases hz : p.2 = 0
  · simp only [normalNumerator, actualNormal, hz, SourceNativeTubeTransition.normal_zero,
      map_zero, star_zero, zero_mul, mul_zero]
  · have hj : SourceNativeTubeTransition.normalComplex p.2 ≠ 0 := by
      intro h
      have hn := SourceNativeTubeTransition.normalComplex_norm p.2
      rw [h, norm_zero] at hn
      exact hz (norm_eq_zero.mp hn.symm)
    have hd : normalDenominator m hm p ≠ 0 :=
      mul_ne_zero (phase_ne_zero m hm p.1) (star_ne_zero.mpr hj)
    have hc := phase_ne_zero m hm p.1
    have hs := star_ne_zero.mpr hj
    simp only [normalRatio, normalDenominator]
    field_simp [hc, hs]
    <;> ring

/-- Literal derivative of the actual principal half-plane angle. -/
theorem normalAngle_derivative (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (angleSourceOpen m hm : Set Source)) (v : TangentSpace sourceModel p) :
    mvfderiv sourceModel (normalAngle m hm) p v =
      ((normalRatio m hm p)⁻¹ * mvfderiv sourceModel (normalRatio m hm) p v).im := by
  have hQ := ((normalRatio_contMDiffOn m hm).contMDiffAt
    ((angleSourceOpen m hm).isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hu := halfPlaneAtan_hasFDerivAt (normalRatio m hm p)
    (normalRatio_re_pos m hm p hp)
  change mvfderiv sourceModel
    ((fun z : ℂ => Real.arctan (z.im / z.re)) ∘ normalRatio m hm) p v = _
  rw [mvfderiv_comp p hu.differentiableAt.mdifferentiableAt hQ,
    mvfderiv_eq_fderiv, hu.fderiv]
  rfl

private theorem logarithmicProduct_im (C Z Q dC dZ dQ : ℂ)
    (hC : C ≠ 0) (hZ : Z ≠ 0) (hQ : Q ≠ 0) :
    ((C * (star Z * Q))⁻¹ *
      (C * (star Z * dQ + star dZ * Q) + dC * (star Z * Q))).im =
      (C⁻¹ * dC).im - (Z⁻¹ * dZ).im + (Q⁻¹ * dQ).im := by
  have hS : star Z ≠ 0 := star_ne_zero.mpr hZ
  have heq : (C * (star Z * Q))⁻¹ *
      (C * (star Z * dQ + star dZ * Q) + dC * (star Z * Q)) =
      C⁻¹ * dC + star (Z⁻¹ * dZ) + Q⁻¹ * dQ := by
    simp only [star_mul, star_inv₀]
    field_simp [hC, hS, hQ]
    <;> ring
  rw [heq]
  change (C⁻¹ * dC).im + -(Z⁻¹ * dZ).im + (Q⁻¹ * dQ).im = _
  ring

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeNormalAngle.LAST.txt" "NORMAL_ANGLE_A1_A2_CALCULUS_WRITTEN_NOT_PASS")
  Lean.logInfo "NORMAL_ANGLE_A1_A2_CALCULUS_WRITTEN_NOT_PASS"
/-- Original actual angular covector identity on the actual punctured source tube. -/
theorem normalTheta_pullback (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (angleSourceOpen m hm : Set Source)) (v : TangentSpace sourceModel p) :
    SingularAnalysis.NormalCone.thetaForm (actualNormal m hm p)
        (mvfderiv sourceModel (actualNormal m hm) p v) =
      -SingularAnalysis.NormalCone.thetaForm p.2 v.2 + phaseMaurer m hm p.1 v.1 +
        mvfderiv sourceModel (normalAngle m hm) p v := by
  let C : Source → ℂ := fun q => SourceNativeTubeTransition.phase m hm q.1
  let Z : Source → ℂ := fun q => SourceNativeTubeTransition.normalComplex q.2
  let T : Source → ℂ := fun q => star (Z q)
  let Q : Source → ℂ := normalRatio m hm
  have hN := ((actualNormal_contMDiffOn m hm).contMDiffAt
    ((angleSourceOpen m hm).isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) C p :=
    ((SourceNativeTubeTransition.phase_contMDiff m hm).comp contMDiff_fst).contMDiffAt.mdifferentiableAt
      (by simp)
  have hZ : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) Z p :=
    ((SourceNativeTubeTransition.normalComplex.contDiff (n := ∞)).contMDiff.comp
      contMDiff_snd).contMDiffAt.mdifferentiableAt (by simp)
  have hT : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) T p :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.mdifferentiableAt.comp p hZ
  have hQ : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) Q p :=
    ((normalRatio_contMDiffOn m hm).contMDiffAt
      ((angleSourceOpen m hm).isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hTQ : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) (fun q => T q * Q q) p :=
    ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.hasFDerivAt (T p, Q p)).differentiableAt.mdifferentiableAt.comp
      p (hT.prodMk_space hQ)
  have hC0 : C p ≠ 0 := phase_ne_zero m hm p.1
  have hZ0 : Z p ≠ 0 := by
    intro h
    have hn := SourceNativeTubeTransition.normalComplex_norm p.2
    change SourceNativeTubeTransition.normalComplex p.2 = 0 at h
    rw [h, norm_zero] at hn
    exact (ne_of_gt hp.1) hn.symm
  have hQ0 : Q p ≠ 0 := by
    intro h
    have hr := normalRatio_re_pos m hm p hp
    change normalRatio m hm p = 0 at h
    simpa only [h, Complex.zero_re, lt_self_iff_false] using hr
  have hH : mvfderiv sourceModel (normalNumerator m hm) p v =
      SourceNativeTubeTransition.normalComplex
        (mvfderiv sourceModel (actualNormal m hm) p v) :=
    mvfderiv_linear_apply SourceNativeTubeTransition.normalComplex (actualNormal m hm) p hN v
  have hZder : mvfderiv sourceModel Z p v = SourceNativeTubeTransition.normalComplex v.2 := by
    change mvfderiv sourceModel
      (fun q : Source => SourceNativeTubeTransition.normalComplex q.2) p v = _
    rw [normalComplex_eq_original]
    exact normalComplex_mvfderiv_source p v
  have hCder : mvfderiv sourceModel C p v =
      mvfderiv (𝓡 1) (SourceNativeTubeTransition.phase m hm) p.1 v.1 := by
    change mvfderiv sourceModel (SourceNativeTubeTransition.phase m hm ∘
      (Prod.fst : Source → Circle)) p v = _
    rw [mvfderiv_comp p
      ((SourceNativeTubeTransition.phase_contMDiff m hm).contMDiffAt.mdifferentiableAt (by simp))
      mdifferentiableAt_fst, mfderiv_fst]
    rfl
  have hTder : mvfderiv sourceModel T p v = star (mvfderiv sourceModel Z p v) :=
    mvfderiv_complex_star_apply Z p hZ v
  have heq : normalNumerator m hm = fun q => C q * (T q * Q q) := by
    funext q
    exact normalFactorization m hm q
  have hdH : mvfderiv sourceModel (normalNumerator m hm) p v =
      C p * (star (Z p) * mvfderiv sourceModel Q p v +
        star (mvfderiv sourceModel Z p v) * Q p) +
      mvfderiv sourceModel C p v * (star (Z p) * Q p) := by
    rw [heq, mvfderiv_complex_mul_apply C (fun q => T q * Q q) p hC hTQ v,
      mvfderiv_complex_mul_apply T Q p hT hQ v, hTder]
  calc
    SingularAnalysis.NormalCone.thetaForm (actualNormal m hm p)
        (mvfderiv sourceModel (actualNormal m hm) p v) =
        ((normalNumerator m hm p)⁻¹ *
          mvfderiv sourceModel (normalNumerator m hm) p v).im := by
      rw [thetaForm_actual_complex, hH]
      rfl
    _ = ((C p)⁻¹ * mvfderiv sourceModel C p v).im -
        ((Z p)⁻¹ * mvfderiv sourceModel Z p v).im +
        ((Q p)⁻¹ * mvfderiv sourceModel Q p v).im := by
      rw [normalFactorization m hm p, hdH]
      exact logarithmicProduct_im (C p) (Z p) (Q p)
        (mvfderiv sourceModel C p v) (mvfderiv sourceModel Z p v)
        (mvfderiv sourceModel Q p v) hC0 hZ0 hQ0
    _ = -SingularAnalysis.NormalCone.thetaForm p.2 v.2 + phaseMaurer m hm p.1 v.1 +
        mvfderiv sourceModel (normalAngle m hm) p v := by
      rw [normalAngle_derivative m hm p hp v, phaseMaurer_apply,
        thetaForm_actual_complex, hCder, hZder]
      dsimp only [C, Z, Q]
      ring

/-- Same identity in the ORIGINAL actual sourceAngularForm and actual transition derivative. -/
theorem sourceAngular_pullback (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (angleSourceOpen m hm : Set Source)) (v : TangentSpace sourceModel p) :
    ReferenceConnection.sourceAngularForm (SourceNativeTubeTransition.transition m hm p)
        (mfderiv sourceModel sourceModel (SourceNativeTubeTransition.transition m hm) p v) =
      -ReferenceConnection.sourceAngularForm p v + phaseMaurer m hm p.1 v.1 +
        mvfderiv sourceModel (normalAngle m hm) p v := by
  have htr := ((SourceNativeTubeTransition.transition_contMDiffOn m hm).contMDiffAt
    ((SourceNativeTubeTransition.transitionRegion_isOpen m hm).mem_nhds
      (angleSource_subset_transitionRegion m hm hp))).mdifferentiableAt (by simp)
  have hnormal : mvfderiv sourceModel (actualNormal m hm) p v =
      (mfderiv sourceModel sourceModel (SourceNativeTubeTransition.transition m hm) p v).2 := by
    change mvfderiv sourceModel ((Prod.snd : Source → E2) ∘
      SourceNativeTubeTransition.transition m hm) p v = _
    rw [mvfderiv_comp p mdifferentiableAt_snd htr]
    simp only [mvfderiv, mfderiv_snd, ContinuousLinearMap.comp_apply]
    rfl
  rw [sourceAngularForm_eq_normalTheta, sourceAngularForm_eq_normalTheta]
  rw [← hnormal]
  exact normalTheta_pullback m hm p hp v

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeNormalAngle.LAST.txt" "NORMAL_ANGLE_ORIGINAL_SOURCE_ANGULAR_WRITTEN_NOT_PASS")
  Lean.logInfo "NORMAL_ANGLE_ORIGINAL_SOURCE_ANGULAR_WRITTEN_NOT_PASS"

/-- Joint smoothness is on the actual punctured native source only. -/
theorem nativeNormalAngle_contMDiffAt (m : ℕ) (hm : 2 ≤ m)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < angleRadius m hm) :
    ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞ (nativeNormalAngle m hm) x := by
  have hp : (x : Source) ∈ (angleSourceOpen m hm : Set Source) :=
    ⟨norm_pos_iff.mpr x.property.2, hx⟩
  exact ((normalAngle_contMDiffOn m hm).contMDiffAt
    ((angleSourceOpen m hm).isOpen.mem_nhds hp)).comp x contMDiff_subtype_val.contMDiffAt

/-- Whole actual native-source tangent endpoint. No tangent representation is silently identified. -/
theorem nativeAngular_pullback (m : ℕ) (hm : 2 ≤ m)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < angleRadius m hm)
    (u : TangentSpace sourceModel x) :
    let v := nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u
    ReferenceConnection.sourceAngularForm (SourceNativeTubeTransition.transition m hm (x : Source))
        (mfderiv sourceModel sourceModel (SourceNativeTubeTransition.transition m hm) (x : Source) v) =
      -ReferenceConnection.sourceAngularForm (x : Source) v + phaseMaurer m hm x.val.1 v.1 +
        mvfderiv sourceModel (nativeNormalAngle m hm) x u := by
  let v := nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u
  have hp : (x : Source) ∈ (angleSourceOpen m hm : Set Source) :=
    ⟨norm_pos_iff.mpr x.property.2, hx⟩
  have hu := ((normalAngle_contMDiffOn m hm).contMDiffAt
    ((angleSourceOpen m hm).isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hinc : ContMDiff sourceModel sourceModel ∞
      (fun y : nativeTubeSourceOpen (sourceRepresentative m) => (y : Source)) :=
    contMDiff_subtype_val
  have hi : MDifferentiableAt sourceModel sourceModel
      (fun y : nativeTubeSourceOpen (sourceRepresentative m) => (y : Source)) x :=
    hinc.contMDiffAt.mdifferentiableAt (by simp)
  have hd := mvfderiv_comp_apply x hu hi u
  change mvfderiv sourceModel (nativeNormalAngle m hm) x u =
    mvfderiv sourceModel (normalAngle m hm) (x : Source)
      (mfderiv sourceModel sourceModel
        (fun y : nativeTubeSourceOpen (sourceRepresentative m) => (y : Source)) x u) at hd
  change ReferenceConnection.sourceAngularForm _ _ = _
  rw [hd]
  exact sourceAngular_pullback m hm (x : Source) hp v


/- Compile-time actual Data ascriptions; Data are not theorem expected contracts. -/
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.angleRadius : ∀ (m : ℕ) (hm : 2 ≤ m),
  ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.angleGap : ∀ (m : ℕ) (hm : 2 ≤ m),
  ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.angleSourceOpen : ∀ (m : ℕ) (hm : 2 ≤ m),
  TopologicalSpace.Opens Source)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.actualNormal : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  E2)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.normalNumerator : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  ℂ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.normalDenominator : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  ℂ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.normalRatio : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  ℂ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.normalAngle : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.phaseMaurer : ∀ (m : ℕ) (hm : 2 ≤ m) (s : Circle),
  TangentSpace (𝓡 1) s →L[ℝ] ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle.nativeNormalAngle : ∀ (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)),
  ℝ)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeNormalAngle.LAST.txt" "NORMAL_ANGLE_WHOLE_NATIVE_TANGENT_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "NORMAL_ANGLE_WHOLE_NATIVE_TANGENT_SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle
