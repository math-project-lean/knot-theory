import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianFrame
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredMetric
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeHodge

/-! Actual positive volume and native Hodge rows for the covered Cartesian source frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The actual images of the true-speed Cartesian source vectors in the fixed complement tangent. -/
def nativeTubeCoveredCartesianFrame (K : Representative) (n : ℕ) (x : nativeTubeSourceOpen K)
    (i : Fin 3) : TangentSpace (𝓡 3) (nativeTubeCoveredParam K n x) :=
  mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x (nativeTubeCartesianFrame K x i)

/-- Actual positive normal-plane rotation with the longitude fixed. -/
def nativeTubeCartesianRotation (K : Representative) (x : nativeTubeSourceOpen K) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, nativeTubeRotation K 0 x, -nativeTubeRotation K 1 x;
    0, nativeTubeRotation K 1 x, nativeTubeRotation K 0 x]

theorem nativeTubeCartesianRotation_det (K : Representative) (x : nativeTubeSourceOpen K) :
    (nativeTubeCartesianRotation K x).det = 1 := by
  rw [Matrix.det_fin_three]
  change (1 : ℝ) * nativeTubeRotation K 0 x * nativeTubeRotation K 0 x -
    1 * (-nativeTubeRotation K 1 x) * nativeTubeRotation K 1 x -
    0 * 0 * nativeTubeRotation K 0 x + 0 * (-nativeTubeRotation K 1 x) * 0 +
    0 * 0 * nativeTubeRotation K 1 x - 0 * nativeTubeRotation K 0 x * 0 = 1
  nlinarith [nativeTubeRotation_sq K x]

/-- The actual covered vectors are exactly the proved rotation of the original positive native cone frame. -/
theorem nativeTubeCoveredCartesianFrame_combination (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) :
    nativeFrameCombination (nativeTubeCartesianRotation K x)
      (nativeTubeConeFrame K (n : ℝ) (nativeTubeSourceCover K n x)) = nativeTubeCoveredCartesianFrame K n x := by
  funext i
  fin_cases i
  · change _ = mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x (nativeTubeSourceConeFrame K 1 x 0)
    rw [nativeTubeCoveredParam_frame K hn]
    simp [nativeFrameCombination, nativeTubeCartesianRotation, Fin.sum_univ_three]
  · change _ = mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x (nativeTubeCartesianFrame K x 1)
    rw [nativeTubeCartesianFrame_one, map_sub, map_smul, map_smul,
      nativeTubeCoveredParam_frame K hn, nativeTubeCoveredParam_frame K hn]
    simp [nativeFrameCombination, nativeTubeCartesianRotation, Fin.sum_univ_three, sub_eq_add_neg]
  · change _ = mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x (nativeTubeCartesianFrame K x 2)
    rw [nativeTubeCartesianFrame_two, map_add, map_smul, map_smul,
      nativeTubeCoveredParam_frame K hn, nativeTubeCoveredParam_frame K hn]
    simp [nativeFrameCombination, nativeTubeCartesianRotation, Fin.sum_univ_three]

/-- Literal ambient outward-first native volume is positive one on the covered Cartesian frame. -/
theorem patchedConeVolumeForm_coveredCartesian (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    patchedConeVolumeForm K (n : ℝ) z₀ (nativeTubeCoveredParam K n x)
      (nativeTubeCoveredCartesianFrame K n x) = 1 := by
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hy : ‖(nativeTubeSourceCover K n x).1.2‖ ≤ innerRadius K := by
    change ‖NormalCone.coverMap n x.1.2‖ ≤ _
    rw [NormalCone.coverMap_norm]
    exact hx
  rw [← nativeTubeCoveredCartesianFrame_combination K hn,
    patchedConeVolumeForm_ambient, nativeOutwardFirstRows_det_combination K z₀,
    nativeTubeCartesianRotation_det, one_mul]
  exact nativeTubeConeFrame_volume_coefficient_one K hnu z₀ (nativeTubeSourceCover K n x) hy

/-- Orthonormality is in the actual patched native metric, obtained by its genuine covered pullback. -/
theorem patchedConeInner_coveredCartesian (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) (i j : Fin 3) :
    patchedConeInner K (n : ℝ) (nativeTubeCoveredParam K n x)
      (nativeTubeCoveredCartesianFrame K n x i) (nativeTubeCoveredCartesianFrame K n x j) =
      if i = j then 1 else 0 := by
  rw [nativeTubeCoveredCartesianFrame, nativeTubeCoveredCartesianFrame,
    patchedConeInner_coveredParam K hn x hx]
  have hs := (tubeLongitudinalSpeed_pos K x.1.1).ne'
  fin_cases i <;> fin_cases j <;>
    simp [nativeTubeCartesianFrame, nativeTubeSourceConeFrame, tubeConeSourceFrame,
      tubeProductConeTensor_apply, NormalCone.metric_one x.property.2,
      tubeLongitudeForm_angularDirection, EuclideanSpace.inner_single_left]
  field_simp [hs]

/-- Actual native Hodge takes exactly the positive cyclic Cartesian rows under the cover. -/
theorem patchedConeHodgeTwo_coveredCartesian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Representative) {n : ℕ} (hn : n ≠ 0) (z₀ : Circle)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K)
    (W : TangentSpace (𝓡 3) (nativeTubeCoveredParam K n x) →L[ℝ]
      TangentSpace (𝓡 3) (nativeTubeCoveredParam K n x) →L[ℝ] V)
    (hW : ∀ u, W u u = 0) (i : Fin 3) :
    patchedConeHodgeTwo K (n : ℝ) z₀ (nativeTubeCoveredParam K n x) W
      (nativeTubeCoveredCartesianFrame K n x i) =
      W (nativeTubeCoveredCartesianFrame K n x (coneHodgeFirst i))
        (nativeTubeCoveredCartesianFrame K n x (coneHodgeSecond i)) := by
  have hv := patchedConeVolumeForm_coveredCartesian K hn z₀ x hx
  let e := nativePositiveFrameBasis K (n : ℝ) z₀ (nativeTubeCoveredParam K n x)
    (nativeTubeCoveredCartesianFrame K n x) hv
  have he (j : Fin 3) : e j = nativeTubeCoveredCartesianFrame K n x j :=
    nativePositiveFrameBasis_apply _ _ _ _ _ _ j
  have ho (j k : Fin 3) : patchedConeInner K (n : ℝ) (nativeTubeCoveredParam K n x) (e j) (e k) =
      if j = k then 1 else 0 := by
    rw [he, he]
    exact patchedConeInner_coveredCartesian K hn x hx j k
  have hev : patchedConeVolumeForm K (n : ℝ) z₀ (nativeTubeCoveredParam K n x) e = 1 := by
    convert hv using 1
    exact congrArg (patchedConeVolumeForm K (n : ℝ) z₀ (nativeTubeCoveredParam K n x)) (funext he)
  simpa only [he] using patchedConeHodgeTwo_positiveBasis K (by exact_mod_cast hn : (n : ℝ) ≠ 0)
    z₀ (nativeTubeCoveredParam K n x) e ho hev W hW i

end KnotHolonomy.Dots.Development.SphereIntegration
