import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactHardyFiniteness

/-!
# Actual compact native energy quantities

The value, directional derivatives and moving-frame angular derivative below
are global smooth extensions of the original tube quantities. Their compact
support comes from the unchanged input core. Inner-tube support is used only
for local energy identities, before the separate radial localization step.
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

def nativeCompactCollarValue (K : Representative) (nu : ℝ) (u : SmoothExtended K)
    (p : Complement K) : RealForm :=
  WithLp.toLp 2 (fun j => nativeExtendedCollarSection K nu u j p)

def nativeCompactCollarDerivative (K : Representative) (nu omega : ℝ) (u : SmoothExtended K)
    (i : Fin 3) (p : Complement K) : RealForm :=
  WithLp.toLp 2 (fun j => nativeCollarDirectionalDerivative K nu (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (nativeExtendedCollarSection K nu u j) i p)

def nativeCollarInverseRadius (K : Representative) : Complement K → ℝ :=
  nativeCollarCoefficientExtension K (fun p => ‖(tubeInverse K p).2‖⁻¹)

def nativeCompactCollarAngular (K : Representative) (nu omega : ℝ) (u : SmoothExtended K)
    (p : Complement K) : RealForm :=
  nativeCompactCollarDerivative K nu omega u 2 p +
    nativeCollarInverseRadius K p • nativeAngularRotation (nativeCompactCollarValue K nu u p)

theorem nativeCompactCollarValue_contMDiff (K : Representative) (nu : ℝ) (u : SmoothExtended K) :
    ContMDiff (𝓡 3) 𝓘(ℝ, RealForm) ∞ (nativeCompactCollarValue K nu u) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro j
  exact (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp
    (nativeExtendedCollarSection K nu u j).contMDiff

theorem nativeCompactCollarDerivative_contMDiff (K : Representative) (nu omega : ℝ)
    (u : SmoothExtended K) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, RealForm) ∞ (nativeCompactCollarDerivative K nu omega u i) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro j
  exact nativeCollarDirectionalDerivative_contMDiff K nu (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
    (nativeExtendedCollarSection K nu u j)
    ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp
      (nativeExtendedCollarSection K nu u j).contMDiff) i

theorem nativeCollarInverseRadius_contMDiff (K : Representative) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (nativeCollarInverseRadius K) := by
  apply nativeCollarCoefficientExtension_contMDiff
  intro p hp
  have hi := ((tubeInverse_contMDiffOn K p hp).contMDiffAt ((puncturedTube_isOpen K).mem_nhds hp)).snd
  have hr : ContDiffAt ℝ ∞ (fun z : E2 => ‖z‖⁻¹) (tubeInverse K p).2 :=
    (contDiffAt_norm ℝ (tubeInverse_normal_ne_zero K hp)).inv
      (norm_ne_zero_iff.mpr (tubeInverse_normal_ne_zero K hp))
  have hcomp := hr.contMDiffAt.comp p hi
  exact hcomp.contMDiffWithinAt

theorem nativeCompactCollarAngular_contMDiff (K : Representative) (nu omega : ℝ)
    (u : SmoothExtended K) :
    ContMDiff (𝓡 3) 𝓘(ℝ, RealForm) ∞ (nativeCompactCollarAngular K nu omega u) :=
  (nativeCompactCollarDerivative_contMDiff K nu omega u 2).add
    ((nativeCollarInverseRadius_contMDiff K).smul
      (nativeAngularRotation.contDiff.contMDiff.comp (nativeCompactCollarValue_contMDiff K nu u)))

theorem nativeExtendedCollarSection_eq_zero (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (u : SmoothExtended K) (j : Fin 4) (p : Complement K)
    (hp : fieldCoordinates K nu z₀ (smoothNativeField K u) p = 0) :
    nativeExtendedCollarSection K nu u j p = 0 := by
  have hz := nativeExtendedComplementCoefficient_eq_zero K hnu z₀ u j p hp
  change nativeCollarCoefficientExtension K (nativeExtendedComplementCoefficient K nu u j) p = 0
  unfold nativeCollarCoefficientExtension
  split_ifs <;> simp only [hz, smul_zero]

theorem nativeExtendedCollarSection_germ_zero (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (u : SmoothExtended K) (j : Fin 4) (p : Complement K)
    (hp : p ∉ tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    (nativeExtendedCollarSection K nu u j : Complement K → HilbertSU2) =ᶠ[𝓝 p] 0 := by
  have hg := notMem_tsupport_iff_eventuallyEq.mp hp
  filter_upwards [hg] with q hq
  exact nativeExtendedCollarSection_eq_zero K hnu z₀ u j q hq

theorem nativeCompactCollarValue_eq_zero (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (u : SmoothExtended K) (p : Complement K)
    (hp : fieldCoordinates K nu z₀ (smoothNativeField K u) p = 0) :
    nativeCompactCollarValue K nu u p = 0 := by
  ext j
  exact nativeExtendedCollarSection_eq_zero K hnu z₀ u j p hp

theorem nativeCompactCollarDerivative_eq_zero (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K) (i : Fin 3) (p : Complement K)
    (hp : p ∉ tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    nativeCompactCollarDerivative K nu omega u i p = 0 := by
  ext j
  have hg := nativeExtendedCollarSection_germ_zero K hnu z₀ u j p hp
  have hz := hilbertNativeConnection_eq_zero_of_eventually_zero K
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega) hg
  change nativeCollarDirectionalDerivative K nu (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (nativeExtendedCollarSection K nu u j) i p = 0
  unfold nativeCollarDirectionalDerivative nativeCollarCoefficientExtension
  split_ifs <;> simp [hz]

theorem nativeCompactCollarValue_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    HasCompactSupport (nativeCompactCollarValue K nu u) := by
  apply hu.mono
  intro p hp
  contrapose! hp
  simp only [mem_support, not_not] at hp ⊢
  exact nativeCompactCollarValue_eq_zero K hnu z₀ u p hp

theorem nativeCompactCollarDerivative_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) (i : Fin 3) :
    HasCompactSupport (nativeCompactCollarDerivative K nu omega u i) := by
  apply hu.mono'
  intro p hp
  by_contra hn
  exact hp (nativeCompactCollarDerivative_eq_zero K hnu z₀ omega u i p hn)

theorem nativeCompactCollarAngular_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    HasCompactSupport (nativeCompactCollarAngular K nu omega u) := by
  have hS := nativeCompactCollarValue_hasCompactSupport K hnu z₀ u hu
  have hJ := hS.comp_left (g := nativeAngularRotation) (map_zero nativeAngularRotation)
  have hR := hJ.smul_left (f := nativeCollarInverseRadius K)
  have hD := nativeCompactCollarDerivative_hasCompactSupport K hnu z₀ omega u hu 2
  have hsum := hD.add hR
  exact hsum

theorem nativeCompactCollarValue_source (K : Representative) (nu : ℝ) (u : SmoothExtended K)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeCompactCollarValue K nu u (nativeTubeParam K x) = nativeExtendedTubeCoefficients K nu u x := by
  ext j
  exact (nativeExtendedCollarSection_source_germ K nu u j x hx).eq_of_nhds

theorem nativeCompactCollarDerivative_source (K : Representative) (nu omega : ℝ)
    (u : SmoothExtended K) (i : Fin 3) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeCompactCollarDerivative K nu omega u i (nativeTubeParam K x) =
      nativePolarFourDerivative K nu (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (nativeExtendedTubeCoefficients K nu u) x i := by
  ext j
  have hs := (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp
    (nativeExtendedCollarSection K nu u j).contMDiff
  have hsrc := nativeCollarDirectionalDerivative_source K nu (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (nativeExtendedCollarSection K nu u j) hs i x hx.le
  have hg := nativeExtendedCollarSection_source_germ K nu u j x hx
  exact hsrc.trans (nativeTubeCoefficientDerivative_congr_germ K nu (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) hg i)

theorem nativeCollarInverseRadius_source (K : Representative) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeCollarInverseRadius K (nativeTubeParam K x) = nativeInverseTubeRadius K x := by
  unfold nativeCollarInverseRadius
  rw [nativeCollarCoefficientExtension_near K _ (nativeTubeParam_mem_puncturedTube K x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx), tubeInverse_nativeTubeParam]
  rfl

theorem nativeCompactCollarAngular_source (K : Representative) (nu omega : ℝ)
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeCompactCollarAngular K nu omega u (nativeTubeParam K x) =
      nativePolarFourDerivative K nu (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
        (nativeExtendedTubeCoefficients K nu u) x 2 +
        nativeInverseTubeRadius K x • nativeAngularRotation (nativeExtendedTubeCoefficients K nu u x) := by
  rw [nativeCompactCollarAngular, nativeCompactCollarDerivative_source K nu omega u 2 x hx,
    nativeCompactCollarValue_source K nu u x hx, nativeCollarInverseRadius_source K x hx.le]

/-- Exact physical fiber isometry from the original fixed global coordinates
to the genuine native moving tube coefficients, in the proved inner collar. -/
theorem nativeExtendedTubeCoefficients_inner (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (u v : SmoothExtended K) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    ⟪fieldCoordinates K nu z₀ (smoothNativeField K u) (nativeTubeParam K x),
      fieldCoordinates K nu z₀ (smoothNativeField K v) (nativeTubeParam K x)⟫_ℝ =
      ⟪nativeExtendedTubeCoefficients K nu u x, nativeExtendedTubeCoefficients K nu v x⟫_ℝ := by
  change ⟪fiberCoordinates K nu z₀ (nativeTubeParam K x) (u.1 _, u.2 _),
      fiberCoordinates K nu z₀ (nativeTubeParam K x) (v.1 _, v.2 _)⟫_ℝ = _
  rw [fiberCoordinates_inner K hnu.ne', extendedInner,
    ← nativeConeOneFormInner_eq_coloredCometric K hnu.ne',
    nativeConeOneFormInner_nativeTubeParam K hnu z₀ x hx]
  simp [nativeExtendedTubeCoefficients, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three,
    nativeTubeOneFormCoefficient, nativeTubeOneFormPullback_frame, add_assoc]

end KnotHolonomy.Dots.Development.FixedConeBridge
