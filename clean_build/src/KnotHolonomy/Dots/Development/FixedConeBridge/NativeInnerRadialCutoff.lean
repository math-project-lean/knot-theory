import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactEnergyBound
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeHessianScalarProduct
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffDifferential

/-!
# A constructed radial localization strictly inside the native flat collar

The cutoff is the existing actual radial bump evaluated at four times the
normal coordinate.  Its plateau has radius `innerRadius / 4` and its support
has radius at most `outerRadius / 4`, strictly below `innerRadius`.  Compactness
of the localized field comes from the unchanged original compact core; no
compactness of a neighborhood of the omitted knot is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotExterior
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

def nativeInnerCutoffCoreRadius (K : Representative) : ℝ := innerRadius K / 4

def nativeInnerCutoffOuterRadius (K : Representative) : ℝ := outerRadius K / 4

theorem nativeInnerCutoffCoreRadius_pos (K : Representative) :
    0 < nativeInnerCutoffCoreRadius K := div_pos (innerRadius_pos K) (by norm_num)

theorem nativeInnerCutoffCoreRadius_lt_inner (K : Representative) :
    nativeInnerCutoffCoreRadius K < innerRadius K := by
  dsimp [nativeInnerCutoffCoreRadius]
  linarith [innerRadius_pos K]

theorem nativeInnerCutoffOuterRadius_lt_inner (K : Representative) :
    nativeInnerCutoffOuterRadius K < innerRadius K := by
  dsimp [nativeInnerCutoffOuterRadius, outerRadius, innerRadius]
  linarith [tubeRadius_pos K]

/-- The literal rescaled radial bump, smoothly extended through the original
outer collar by the already constructed native coefficient extension. -/
def nativeInnerRadialCutoff (K : Representative) : Complement K → ℝ :=
  nativeCollarCoefficientExtension K (fun p => radialCutoff K ((4 : ℝ) • (tubeInverse K p).2))

theorem nativeInnerRadialCutoff_contMDiff (K : Representative) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (nativeInnerRadialCutoff K) := by
  apply nativeCollarCoefficientExtension_contMDiff
  intro p hp
  have hi := (tubeInverse_contMDiffAt K hp).snd
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ,E2) ∞
      (fun q : Complement K => (4 : ℝ) • (tubeInverse K q).2) p := by
    have hc : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (fun v : E2 => (4 : ℝ) • v) :=
      ((4 : ℝ) • ContinuousLinearMap.id ℝ E2).contDiff.contMDiff
    exact hc.contMDiffAt.comp p hi
  have hc := (radialCutoff_contDiff K).contMDiff.contMDiffAt.comp p hs
  exact hc.contMDiffWithinAt

theorem nativeInnerRadialCutoff_nonneg (K : Representative) (p : Complement K) :
    0 ≤ nativeInnerRadialCutoff K p := by
  unfold nativeInnerRadialCutoff nativeCollarCoefficientExtension
  split_ifs
  · exact mul_nonneg (radialCutoff_nonneg K _) (radialCutoff_nonneg K _)
  · exact le_rfl

theorem nativeInnerRadialCutoff_le_one (K : Representative) (p : Complement K) :
    nativeInnerRadialCutoff K p ≤ 1 := by
  unfold nativeInnerRadialCutoff nativeCollarCoefficientExtension
  split_ifs
  · change radialCutoff K (tubeInverse K p).2 *
      radialCutoff K ((4 : ℝ) • (tubeInverse K p).2) ≤ 1
    calc
      _ ≤ 1 * 1 := mul_le_mul (radialCutoff_le_one K _) (radialCutoff_le_one K _)
        (radialCutoff_nonneg K _) (by norm_num)
      _ = 1 := by norm_num
  · exact zero_le_one

theorem nativeInnerRadialCutoff_norm_le (K : Representative) (p : Complement K) :
    ‖nativeInnerRadialCutoff K p‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (nativeInnerRadialCutoff_nonneg K p)]
  exact nativeInnerRadialCutoff_le_one K p

/-- The constructed scalar is identically one on a fixed genuine inner tube. -/
theorem nativeInnerRadialCutoff_eq_one (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ nativeInnerCutoffCoreRadius K) :
    nativeInnerRadialCutoff K p = 1 := by
  unfold nativeInnerRadialCutoff
  rw [nativeCollarCoefficientExtension_near K _ hp
    (hr.trans (nativeInnerCutoffCoreRadius_lt_inner K).le)]
  apply radialCutoff_eq_one K
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  dsimp [nativeInnerCutoffCoreRadius] at hr
  linarith

/-- The closure of the actual scalar support lies strictly in the proved flat
inner collar.  Its bounding closed tube is compact only in the ambient sphere. -/
theorem nativeInnerRadialCutoff_tsupport (K : Representative) :
    tsupport (nativeInnerRadialCutoff K) ⊆ complementTubeBall K (innerRadius K) := by
  let F : Set S3 := tubeMap K '' closedRadialDomain (nativeInnerCutoffOuterRadius K)
  have hFc : IsClosed F :=
    ((closedRadialDomain_isCompact (nativeInnerCutoffOuterRadius K)).image
      (tubeMap_contMDiff K).continuous).isClosed
  have hs : support (nativeInnerRadialCutoff K) ⊆
      ((↑) : Complement K → S3) ⁻¹' F := by
    intro p hp
    have ht : p ∈ puncturedTube K := by
      by_contra hn
      exact hp (by simp only [nativeInnerRadialCutoff, nativeCollarCoefficientExtension, hn, ↓reduceIte])
    have hr : ‖(tubeInverse K p).2‖ ≤ nativeInnerCutoffOuterRadius K := by
      by_contra hn
      apply hp
      unfold nativeInnerRadialCutoff
      rw [nativeCollarCoefficientExtension_eq_tube K _ ht]
      have hz : radialCutoff K ((4 : ℝ) • (tubeInverse K p).2) = 0 := by
        apply radialCutoff_eq_zero K
        rw [norm_smul]
        norm_num only [Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        dsimp [nativeInnerCutoffOuterRadius] at hn
        linarith
      rw [hz, smul_zero]
    exact ⟨tubeInverse K p, hr, tubeInverse_right_inv K ht⟩
  have hc : tsupport (nativeInnerRadialCutoff K) ⊆
      ((↑) : Complement K → S3) ⁻¹' F :=
    closure_minimal hs (hFc.preimage continuous_subtype_val)
  intro p hp
  obtain ⟨q, hq, he⟩ := hc hp
  exact ⟨q, lt_of_le_of_lt hq (nativeInnerCutoffOuterRadius_lt_inner K), he⟩

theorem nativeInnerRadialCutoff_one_germ (K : Representative) {p : Complement K}
    (hp : p ∈ complementTubeBall K (nativeInnerCutoffCoreRadius K)) :
    nativeInnerRadialCutoff K =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := by
  have hRt : nativeInnerCutoffCoreRadius K ≤ tubeRadius K :=
    ((nativeInnerCutoffCoreRadius_lt_inner K).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le
  filter_upwards [(complementTubeBall_isOpen K hRt).mem_nhds hp] with q hq
  obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hRt q).mp hq
  exact nativeInnerRadialCutoff_eq_one K ht hr.le

theorem nativeInnerRadialCutoff_mvfderiv_zero (K : Representative) {p : Complement K}
    (hp : p ∈ complementTubeBall K (nativeInnerCutoffCoreRadius K)) :
    mvfderiv (𝓡 3) (nativeInnerRadialCutoff K) p = 0 := by
  rw [DiagonalCutoff.scalar_mvfderiv_germ K (nativeInnerRadialCutoff_one_germ K hp), mvfderiv_const]

/-- Multiplication by this actual smooth scalar preserves the original compact
core even though the scalar itself reaches the omitted knot. -/
def nativeInnerLocalized (K : Representative) (u : SmoothExtended K) : SmoothExtended K :=
  smoothExtendedMultiply K (nativeInnerRadialCutoff K) (nativeInnerRadialCutoff_contMDiff K) u

theorem nativeInnerLocalized_coordinates (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (nativeInnerLocalized K u)) p =
      nativeInnerRadialCutoff K p • fieldCoordinates K nu z₀ (smoothNativeField K u) p :=
  smoothExtendedMultiply_coordinates K nu z₀ _ _ u p

theorem nativeInnerLocalized_compact (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (nativeInnerLocalized K u))) := by
  apply hu.mono
  intro p hp
  by_contra hn
  have hz : fieldCoordinates K nu z₀ (smoothNativeField K u) p = 0 := notMem_support.mp hn
  exact hp (by rw [nativeInnerLocalized_coordinates, hz, smul_zero])

theorem nativeInnerLocalized_tsupport (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : SmoothExtended K) :
    tsupport (fieldCoordinates K nu z₀ (smoothNativeField K (nativeInnerLocalized K u))) ⊆
      complementTubeBall K (innerRadius K) := by
  apply Subset.trans (b := tsupport (nativeInnerRadialCutoff K)) _ (nativeInnerRadialCutoff_tsupport K)
  apply closure_mono
  intro p hp
  by_contra hn
  have hz : nativeInnerRadialCutoff K p = 0 := notMem_support.mp hn
  exact hp (by rw [nativeInnerLocalized_coordinates, hz, zero_smul])

end KnotHolonomy.Dots.Development.FixedConeBridge
