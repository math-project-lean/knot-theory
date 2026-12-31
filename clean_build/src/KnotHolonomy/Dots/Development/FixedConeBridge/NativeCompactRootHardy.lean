import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactEnergyIdentity
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeRootProjectionL2

/-! The four actual scalar Hardy inequalities combine into the root part of
the unchanged compact native field. All global/restricted correspondences
are proved from the actual tube germs and original compact support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Actual inverse-radius root projection of the compact collar value. -/
def nativeCompactRootInverse (K : Representative) (nu : ℝ) (u : SmoothExtended K)
    (p : Complement K) : RealForm :=
  nativeRootProjection (nativeCollarInverseRadius K p • nativeCompactCollarValue K nu u p)

/-- Actual root part of the angular reference covariant derivative. -/
def nativeCompactRootDerivative (K : Representative) (nu omega : ℝ) (u : SmoothExtended K)
    (p : Complement K) : RealForm :=
  nativeRootProjection (nativeCompactCollarDerivative K nu omega u 2 p)

theorem nativeCompactRootInverse_memLp (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    MemLp (nativeCompactRootInverse K nu u) 2 (patchedConeMeasure K nu) := by
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  have hc := (nativeCollarInverseRadius_contMDiff K).continuous.smul
    (nativeCompactCollarValue_contMDiff K nu u).continuous
  have hs := (nativeCompactCollarValue_hasCompactSupport K hnu.ne' z₀ u hu).smul_left
    (f := nativeCollarInverseRadius K)
  exact nativeRootProjectionCLM.comp_memLp' (hc.memLp_of_hasCompactSupport hs)

theorem nativeCompactRootDerivative_memLp (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    MemLp (nativeCompactRootDerivative K nu omega u) 2 (patchedConeMeasure K nu) := by
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  exact nativeRootProjectionCLM.comp_memLp'
    ((nativeCompactCollarDerivative_contMDiff K nu omega u 2).continuous.memLp_of_hasCompactSupport
      (nativeCompactCollarDerivative_hasCompactSupport K hnu.ne' z₀ omega u hu 2))

theorem nativeCompactCollarAngular_memLp (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    MemLp (nativeCompactCollarAngular K nu omega u) 2 (patchedConeMeasure K nu) := by
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  exact (nativeCompactCollarAngular_contMDiff K nu omega u).continuous.memLp_of_hasCompactSupport
    (nativeCompactCollarAngular_hasCompactSupport K hnu.ne' z₀ omega u hu)

def nativeCompactRootInverseL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) : H K nu :=
  (nativeCompactRootInverse_memLp K hnu z₀ u hu).toLp (nativeCompactRootInverse K nu u)

def nativeCompactRootDerivativeL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) : H K nu :=
  (nativeCompactRootDerivative_memLp K hnu z₀ omega u hu).toLp (nativeCompactRootDerivative K nu omega u)

def nativeCompactCollarAngularL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) : H K nu :=
  (nativeCompactCollarAngular_memLp K hnu z₀ omega u hu).toLp (nativeCompactCollarAngular K nu omega u)

/-- Literal scalar inverse-radius coefficient identity in the true inner tube. -/
theorem nativeCompactRootInverse_scalar_inner (K : Representative) (nu : ℝ)
    (u : SmoothExtended K) (p : Complement K)
    (hp : p ∈ complementTubeBall K (innerRadius K)) (j : Fin 4) :
    ((nativeCollarInverseRadius K p • nativeCompactCollarValue K nu u p) j).snd =
      nativeTubeExtension K (nativeInverseRadius K (nativeExtendedRootCoefficient K nu u j)) p := by
  have hRt := (innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le
  have hpt := (mem_complementTubeBall_iff K hRt p).mp hp
  let x := nativeTubeSourceOfPoint K p hpt.1
  have hS := nativeCompactCollarValue_source K nu u x hpt.2
  have hR := nativeCollarInverseRadius_source K x hpt.2.le
  rw [nativeTubeParam_sourceOfPoint] at hS hR
  rw [hS,hR,nativeTubeExtension,dite_eq_left hpt.1,nativeInverseRadius,
    nativeExtendedRootCoefficient_eq_snd]
  rfl

/-- Literal scalar angular derivative identity in the same inner tube. -/
theorem nativeCompactRootDerivative_scalar_inner (K : Representative) (nu omega : ℝ)
    (u : SmoothExtended K) (p : Complement K)
    (hp : p ∈ complementTubeBall K (innerRadius K)) (j : Fin 4) :
    (nativeCompactCollarDerivative K nu omega u 2 p j).snd =
      nativeTubeExtension K
        (nativeRootAngularDerivative K nu omega (nativeExtendedRootCoefficient K nu u j)) p := by
  have hRt := (innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le
  have hpt := (mem_complementTubeBall_iff K hRt p).mp hp
  let x := nativeTubeSourceOfPoint K p hpt.1
  have hT := nativeCompactCollarDerivative_source K nu omega u 2 x hpt.2
  rw [nativeTubeParam_sourceOfPoint] at hT
  have hf : ContMDiff sourceModel 𝓘(ℝ,HilbertSU2) ∞
      (fun y => nativeExtendedTubeCoefficients K nu u y j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp
      (nativeExtendedTubeCoefficients_contMDiff K nu u)
  rw [hT,nativeTubeExtension,dite_eq_left hpt.1,nativeExtendedRootCoefficient_eq_snd]
  exact (nativeRootAngularDerivative_eq_reference K nu omega _ hf x hpt.2.le).symm

theorem nativeCompactRootInverse_zero_off_support (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : SmoothExtended K) (p : Complement K)
    (hp : p ∉ tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    nativeCompactRootInverse K nu u p = 0 := by
  have hz := (notMem_tsupport_iff_eventuallyEq.mp hp).eq_of_nhds
  rw [nativeCompactRootInverse,nativeCompactCollarValue_eq_zero K hnu z₀ u p hz,smul_zero]
  exact map_zero nativeRootProjectionCLM

theorem nativeCompactRootDerivative_zero_off_support (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K) (p : Complement K)
    (hp : p ∉ tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    nativeCompactRootDerivative K nu omega u p = 0 := by
  rw [nativeCompactRootDerivative,nativeCompactCollarDerivative_eq_zero K hnu z₀ omega u 2 p hp]
  exact map_zero nativeRootProjectionCLM

private theorem integral_restrict_of_zero {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (s : Set X) (hs : MeasurableSet s) (f : X → ℝ)
    (hz : ∀ x ∉ s, f x = 0) : (∫ x, f x ∂mu) = ∫ x in s, f x ∂mu := by
  calc
    _ = ∫ x, s.indicator f x ∂mu := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,hz x hx]
    _ = _ := integral_indicator hs

/-- The four finite actual Hardy inequalities combine in the original
global Hilbert norm, using genuine inner support to remove the restriction. -/
theorem nativeCompact_root_hardy_integral (K : Representative) {nu a b omega : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    (nu * boundaryGap a b)^2 *
      (∫ p, ‖nativeCompactRootInverse K nu u p‖^2 ∂patchedConeMeasure K nu) ≤
      ∫ p, ‖nativeCompactRootDerivative K nu omega u p‖^2 ∂patchedConeMeasure K nu := by
  let mu := patchedConeMeasure K nu
  let s := complementTubeBall K (innerRadius K)
  have hRt := (innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le
  have hs : MeasurableSet s := (complementTubeBall_isOpen K hRt).measurableSet
  let I (j : Fin 4) := nativeTubeExtension K
    (nativeInverseRadius K (nativeExtendedRootCoefficient K nu u j))
  let D (j : Fin 4) := nativeTubeExtension K
    (nativeRootAngularDerivative K nu omega (nativeExtendedRootCoefficient K nu u j))
  have hI : (∫ p, ‖nativeCompactRootInverse K nu u p‖^2 ∂mu) =
      ∑ j : Fin 4, ∫ p in s, ‖I j p‖^2 ∂mu := by
    calc
      _ = ∫ p in s, ‖nativeCompactRootInverse K nu u p‖^2 ∂mu :=
        integral_restrict_of_zero mu s hs _ (fun p hp => by
          rw [nativeCompactRootInverse_zero_off_support K hnu.ne' z₀ u p (fun hh => hp (hinner hh))]
          simp)
      _ = ∫ p in s, ∑ j : Fin 4, ‖I j p‖^2 ∂mu := by
        apply setIntegral_congr_fun hs
        intro p hp
        change ‖nativeRootProjection (nativeCollarInverseRadius K p • nativeCompactCollarValue K nu u p)‖^2 =
          ∑ j : Fin 4, ‖I j p‖^2
        rw [nativeRootProjection_norm_sq]
        apply Finset.sum_congr rfl
        intro j _
        rw [nativeCompactRootInverse_scalar_inner K nu u p hp j]
      _ = _ := integral_finsetSum _ (fun j _ =>
        (nativeCompact_inverseRoot_memLp K hnu z₀ le_rfl u hu j).norm.integrable_sq)
  have hD : (∫ p, ‖nativeCompactRootDerivative K nu omega u p‖^2 ∂mu) =
      ∑ j : Fin 4, ∫ p in s, ‖D j p‖^2 ∂mu := by
    calc
      _ = ∫ p in s, ‖nativeCompactRootDerivative K nu omega u p‖^2 ∂mu :=
        integral_restrict_of_zero mu s hs _ (fun p hp => by
          rw [nativeCompactRootDerivative_zero_off_support K hnu.ne' z₀ omega u p
            (fun hh => hp (hinner hh))]
          simp)
      _ = ∫ p in s, ∑ j : Fin 4, ‖D j p‖^2 ∂mu := by
        apply setIntegral_congr_fun hs
        intro p hp
        change ‖nativeRootProjection (nativeCompactCollarDerivative K nu omega u 2 p)‖^2 =
          ∑ j : Fin 4, ‖D j p‖^2
        rw [nativeRootProjection_norm_sq]
        apply Finset.sum_congr rfl
        intro j _
        rw [nativeCompactRootDerivative_scalar_inner K nu omega u p hp j]
      _ = _ := integral_finsetSum _ (fun j _ =>
        (nativeCompact_rootAngular_memLp K hnu z₀ omega le_rfl u hu j).norm.integrable_sq)
  change (nu * boundaryGap a b)^2 * (∫ p, ‖nativeCompactRootInverse K nu u p‖^2 ∂mu) ≤
    ∫ p, ‖nativeCompactRootDerivative K nu omega u p‖^2 ∂mu
  rw [hI,hD,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => nativeCompact_angular_hardy_real K hnu z₀ ha hb homega le_rfl u hu j)

/-- Unsquared finite root Hardy inequality in the genuine original L2 space. -/
theorem nativeCompact_root_hardy_L2 (K : Representative) {nu a b omega : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b)
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    (nu * boundaryGap a b) * ‖nativeCompactRootInverseL2 K hnu z₀ u hu‖ ≤
      ‖nativeCompactRootDerivativeL2 K hnu z₀ omega u hu‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,nativeCompactRootInverseL2,nativeCompactRootDerivativeL2,
    native_memLp_toLp_norm_sq,native_memLp_toLp_norm_sq]
  exact nativeCompact_root_hardy_integral K hnu z₀ ha hb homega u hu hinner

end KnotHolonomy.Dots.Development.FixedConeBridge
