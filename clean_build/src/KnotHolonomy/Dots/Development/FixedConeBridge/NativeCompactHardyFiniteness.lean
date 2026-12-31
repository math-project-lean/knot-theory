import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactHardyGraphBound
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Finite native Hardy quantities for the unchanged compact core

The previously proved Hardy inequality is an extended-nonnegative integral
statement. Here both sides are supplied with genuine finite L2 representatives
for the actual native compact input. No bound by the full Hessian graph is
asserted by this module: that requires the remaining integrated energy step.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

theorem nativeExtendedRootCoefficient_eq_snd (K : Representative) (nu : ℝ)
    (u : SmoothExtended K) (j : Fin 4) :
    nativeExtendedRootCoefficient K nu u j =
      (fun x => (nativeExtendedTubeCoefficients K nu u x j).snd) := by
  funext x
  fin_cases j <;> rfl

/-- A genuine global extension of the actual connection derivative in one
native tube direction. The original reference cutoff supplies the outer margin. -/
def nativeCollarDirectionalDerivative (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (sigma : Complement K → HilbertSU2) (i : Fin 3) : Complement K → HilbertSU2 :=
  nativeCollarCoefficientExtension K (fun p =>
    hilbertNativeAdjointConnection (𝓡 3) A hA sigma p (nativeTubeConeVectorField K nu i p))

theorem nativeCollarDirectionalDerivative_contMDiff (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (sigma : Complement K → HilbertSU2) (hsigma : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ sigma)
    (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (nativeCollarDirectionalDerivative K nu A hA sigma i) := by
  apply nativeCollarCoefficientExtension_contMDiff
  intro p hp
  have he := hilbertNativeAdjointConnection_evaluation_contMDiff (𝓡 3) A hA hreg sigma hsigma
  have hev := he (⟨p, nativeTubeConeVectorField K nu i p⟩ : TangentBundle (𝓡 3) (Complement K))
  have hv := nativeTubeConeVectorField_contMDiffAt K nu hp i
  have hcomp := hev.comp p hv
  exact hcomp.contMDiffWithinAt

theorem nativeCollarDirectionalDerivative_hasCompactSupport (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (sigma : Complement K → HilbertSU2) (hsigma : HasCompactSupport sigma) (i : Fin 3) :
    HasCompactSupport (nativeCollarDirectionalDerivative K nu A hA sigma i) := by
  apply hsigma.mono'
  intro p hp
  by_contra hn
  have hg := notMem_tsupport_iff_eventuallyEq.mp hn
  have hz := hilbertNativeConnection_eq_zero_of_eventually_zero K A hA hg
  apply hp
  unfold nativeCollarDirectionalDerivative nativeCollarCoefficientExtension
  split_ifs <;> simp [hz]

theorem nativeCollarDirectionalDerivative_source (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (sigma : Complement K → HilbertSU2) (hsigma : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ sigma)
    (i : Fin 3) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeCollarDirectionalDerivative K nu A hA sigma i (nativeTubeParam K x) =
      nativeTubeCoefficientDerivative K nu A hA (sigma ∘ nativeTubeParam K) x i := by
  unfold nativeCollarDirectionalDerivative
  rw [nativeCollarCoefficientExtension_near K _ (nativeTubeParam_mem_puncturedTube K x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx), nativeTubeConeVectorField_param]
  exact (nativeTubeHilbertConnection_pullback_frame K nu A hA sigma x
    (hsigma.mdifferentiable (by simp) _) i).symm

set_option maxHeartbeats 800000 in
/-- The actual angular root derivative of every original compact-core
coefficient belongs to L2 of the unchanged restricted patched cone measure. -/
theorem nativeCompact_rootAngular_memLp (K : Representative) {nu R : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (omega : ℝ) (hR : R ≤ innerRadius K)
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) (j : Fin 4) :
    MemLp (nativeTubeExtension K
      (nativeRootAngularDerivative K nu omega (nativeExtendedRootCoefficient K nu u j))) 2
      ((patchedConeMeasure K nu).restrict (complementTubeBall K R)) := by
  let A := referenceConnection K omega
  let hA := referenceConnection_mem_su2 K omega
  let sigma := nativeExtendedCollarSection K nu u j
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (sigma : Complement K → HilbertSU2) :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp sigma.contMDiff
  have hsc : HasCompactSupport (sigma : Complement K → HilbertSU2) :=
    nativeExtendedCollarCoefficient_hasCompactSupport K hnu.ne' z₀ u hu j
  let G := nativeCollarDirectionalDerivative K nu A hA sigma 2
  have hc := nativeCollarDirectionalDerivative_contMDiff K nu A hA
    (referenceConnection_contMDiff K omega) sigma hs 2
  have hGc := nativeCollarDirectionalDerivative_hasCompactSupport K nu A hA sigma hsc 2
  have hprojcomp := (WithLp.sndL 2 ℝ ℝ ℂ).continuous.comp hc.continuous
  have hrootc : Continuous (fun p => (G p).snd) := hprojcomp
  have hrootK : HasCompactSupport (fun p => (G p).snd) :=
    hGc.comp_left (g := fun w : HilbertSU2 => w.snd) (by rfl)
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  have hLp : MemLp (fun p => (G p).snd) 2 (patchedConeMeasure K nu) :=
    hrootc.memLp_of_hasCompactSupport hrootK
  have hRt := hR.trans ((innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le)
  apply MemLp.ae_eq ?_ (hLp.restrict (complementTubeBall K R))
  filter_upwards [ae_restrict_mem (complementTubeBall_isOpen K hRt).measurableSet] with p hp
  have hpt := (mem_complementTubeBall_iff K hRt p).mp hp
  let x := nativeTubeSourceOfPoint K p hpt.1
  have hx : ‖x.1.2‖ < innerRadius K := hpt.2.trans_le hR
  have hsrc := nativeCollarDirectionalDerivative_source K nu A hA sigma hs 2 x hx.le
  have hfg := nativeExtendedCollarSection_source_germ K nu u j x hx
  have hd := nativeTubeCoefficientDerivative_congr_germ K nu A hA hfg 2
  have hf : ContMDiff sourceModel 𝓘(ℝ, HilbertSU2) ∞
      (fun y => nativeExtendedTubeCoefficients K nu u y j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp
      (nativeExtendedTubeCoefficients_contMDiff K nu u)
  rw [nativeTubeParam_sourceOfPoint] at hsrc
  change (nativeCollarDirectionalDerivative K nu A hA sigma 2 p).snd = _
  rw [hsrc, hd]
  rw [nativeTubeExtension, dite_eq_left hpt.1, nativeExtendedRootCoefficient_eq_snd]
  exact (nativeRootAngularDerivative_eq_reference K nu omega _ hf x hx.le).symm

/-- Genuine inverse-radius extension of an original compact native root
coefficient; compactness is inherited from the input, not from the tube cutoff. -/
def nativeCompactInverseRootExtension (K : Representative) (nu : ℝ)
    (u : SmoothExtended K) (j : Fin 4) : Complement K → ℂ :=
  nativeCollarCoefficientExtension K (fun p =>
    ‖(tubeInverse K p).2‖⁻¹ • (nativeExtendedComplementCoefficient K nu u j p).snd)

theorem nativeCompactInverseRootExtension_contMDiff (K : Representative) (nu : ℝ)
    (u : SmoothExtended K) (j : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (nativeCompactInverseRootExtension K nu u j) := by
  apply nativeCollarCoefficientExtension_contMDiff
  intro p hp
  have hn := (puncturedTube_isOpen K).mem_nhds hp
  have hi := ((tubeInverse_contMDiffOn K p hp).contMDiffAt hn).snd
  have hr : ContDiffAt ℝ ∞ (fun z : E2 => ‖z‖⁻¹) (tubeInverse K p).2 :=
    (contDiffAt_norm ℝ (tubeInverse_normal_ne_zero K hp)).inv
      (norm_ne_zero_iff.mpr (tubeInverse_normal_ne_zero K hp))
  have hrc := hr.contMDiffAt.comp p hi
  have hc := ((nativeExtendedComplementCoefficient_contMDiffOn K nu u j) p hp).contMDiffAt hn
  have hproj : ContMDiff 𝓘(ℝ, HilbertSU2) 𝓘(ℝ, ℂ) ∞
      (fun w : HilbertSU2 => w.snd) := (WithLp.sndL 2 ℝ ℝ ℂ).contDiff.contMDiff
  have hsc := (hproj _).comp p hc
  exact (hrc.smul hsc).contMDiffWithinAt

theorem nativeCompactInverseRootExtension_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) (j : Fin 4) :
    HasCompactSupport (nativeCompactInverseRootExtension K nu u j) := by
  apply hu.mono
  intro p hp
  contrapose! hp
  simp only [mem_support, not_not] at hp ⊢
  have hz := nativeExtendedComplementCoefficient_eq_zero K hnu z₀ u j p hp
  unfold nativeCompactInverseRootExtension nativeCollarCoefficientExtension
  split_ifs <;> simp [hz]

/-- The actual inverse-radius root coefficient is genuinely L2 on the
unchanged inner tube for every original compact-core input. -/
theorem nativeCompact_inverseRoot_memLp (K : Representative) {nu R : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (hR : R ≤ innerRadius K) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) (j : Fin 4) :
    MemLp (nativeTubeExtension K (nativeInverseRadius K (nativeExtendedRootCoefficient K nu u j))) 2
      ((patchedConeMeasure K nu).restrict (complementTubeBall K R)) := by
  let G := nativeCompactInverseRootExtension K nu u j
  have hc := nativeCompactInverseRootExtension_contMDiff K nu u j
  have hGc := nativeCompactInverseRootExtension_hasCompactSupport K hnu.ne' z₀ u hu j
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  have hLp : MemLp G 2 (patchedConeMeasure K nu) := hc.continuous.memLp_of_hasCompactSupport hGc
  have hRt := hR.trans ((innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le)
  apply MemLp.ae_eq ?_ (hLp.restrict (complementTubeBall K R))
  filter_upwards [ae_restrict_mem (complementTubeBall_isOpen K hRt).measurableSet] with p hp
  have hpt := (mem_complementTubeBall_iff K hRt p).mp hp
  let x := nativeTubeSourceOfPoint K p hpt.1
  have he := nativeExtendedComplementCoefficient_param K nu u j x
  rw [nativeTubeParam_sourceOfPoint] at he
  change nativeCompactInverseRootExtension K nu u j p = _
  unfold nativeCompactInverseRootExtension
  rw [nativeCollarCoefficientExtension_near K _ hpt.1 (hpt.2.le.trans hR),
    nativeTubeExtension, dite_eq_left hpt.1, nativeInverseRadius, nativeExtendedRootCoefficient_eq_snd, he]
  rfl

/-- Both actual squared Hardy quantities are finite for the unchanged native
compact core. This strengthens the earlier extended-integral inequality. -/
theorem nativeCompact_angular_hardy_finite (K : Representative) {nu a b omega R : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1 / 2) (homega : omega ∈ Icc a b)
    (hR : R ≤ innerRadius K) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) (j : Fin 4) :
    (∫⁻ p in complementTubeBall K R,
      ‖nativeTubeExtension K (nativeInverseRadius K (nativeExtendedRootCoefficient K nu u j)) p‖ₑ ^ 2
        ∂patchedConeMeasure K nu) < ⊤ ∧
    (∫⁻ p in complementTubeBall K R,
      ‖nativeTubeExtension K
        (nativeRootAngularDerivative K nu omega (nativeExtendedRootCoefficient K nu u j)) p‖ₑ ^ 2
          ∂patchedConeMeasure K nu) < ⊤ ∧
    ENNReal.ofReal (nu * boundaryGap a b) ^ 2 *
      (∫⁻ p in complementTubeBall K R,
        ‖nativeTubeExtension K (nativeInverseRadius K (nativeExtendedRootCoefficient K nu u j)) p‖ₑ ^ 2
          ∂patchedConeMeasure K nu) ≤
      ∫⁻ p in complementTubeBall K R,
        ‖nativeTubeExtension K
          (nativeRootAngularDerivative K nu omega (nativeExtendedRootCoefficient K nu u j)) p‖ₑ ^ 2
            ∂patchedConeMeasure K nu := by
  have hi := nativeCompact_inverseRoot_memLp K hnu z₀ hR u hu j
  have hd := nativeCompact_rootAngular_memLp K hnu z₀ omega hR u hu j
  refine ⟨?_, ?_, nativeExtended_angular_hardy K hnu ha hb homega hR u j⟩
  · simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hi
  · simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hd

/-- The finite real squared Hardy inequality for each original compact-core
root coefficient, in the original native measure. -/
theorem nativeCompact_angular_hardy_real (K : Representative) {nu a b omega R : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1 / 2) (homega : omega ∈ Icc a b)
    (hR : R ≤ innerRadius K) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) (j : Fin 4) :
    (nu * boundaryGap a b)^2 *
      (∫ p in complementTubeBall K R,
        ‖nativeTubeExtension K (nativeInverseRadius K (nativeExtendedRootCoefficient K nu u j)) p‖^2
          ∂patchedConeMeasure K nu) ≤
      ∫ p in complementTubeBall K R,
        ‖nativeTubeExtension K
          (nativeRootAngularDerivative K nu omega (nativeExtendedRootCoefficient K nu u j)) p‖^2
            ∂patchedConeMeasure K nu := by
  let I := nativeTubeExtension K (nativeInverseRadius K (nativeExtendedRootCoefficient K nu u j))
  let D := nativeTubeExtension K
    (nativeRootAngularDerivative K nu omega (nativeExtendedRootCoefficient K nu u j))
  let mu := (patchedConeMeasure K nu).restrict (complementTubeBall K R)
  have hi : Integrable (fun p => ‖I p‖^2) mu :=
    (nativeCompact_inverseRoot_memLp K hnu z₀ hR u hu j).norm.integrable_sq
  have hd : Integrable (fun p => ‖D p‖^2) mu :=
    (nativeCompact_rootAngular_memLp K hnu z₀ omega hR u hu j).norm.integrable_sq
  have hI := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun p => sq_nonneg ‖I p‖))
  have hD := ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall (fun p => sq_nonneg ‖D p‖))
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hI hD
  have hH := nativeExtended_angular_hardy K hnu ha hb homega hR u j
  change ENNReal.ofReal (nu * boundaryGap a b)^2 *
    (∫⁻ p, ‖I p‖ₑ^2 ∂mu) ≤ (∫⁻ p, ‖D p‖ₑ^2 ∂mu) at hH
  rw [← hI, ← hD] at hH
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg hnu.le
      (boundaryGap_pos ha hb).le),
    ENNReal.toReal_ofReal (integral_nonneg (fun p => sq_nonneg ‖I p‖)),
    ENNReal.toReal_ofReal (integral_nonneg (fun p => sq_nonneg ‖D p‖)), I, D, mu] using hreal

end KnotHolonomy.Dots.Development.FixedConeBridge
