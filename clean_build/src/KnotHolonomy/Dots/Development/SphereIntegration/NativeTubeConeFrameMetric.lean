import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeFrame

/-! Orthonormality of the literal positive ordered native tube cone frame,
proved through the actual inverse derivative and the true-speed product tensor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

def tubeConeSourceFrame (K : Representative) (nu : ℝ) (x : Source) :
    Fin 3 → TangentSpace sourceModel x :=
  ![((tubeLongitudinalSpeed K x.1)⁻¹ • DiagramReparametrization.angularDirection x.1, 0),
    (0, NormalCone.radialUnit x.2), (0, NormalCone.coneAngularUnit nu x.2)]

theorem tubeConeSourceFrame_eq_combination (K : Representative) (nu : ℝ) (x : Source)
    (i : Fin 3) :
    (∑ j : Fin 3, tubeConeFrameRows K nu x i j • tubeSourceBasis x j) = tubeConeSourceFrame K nu x i := by
  fin_cases i
  all_goals
    apply Prod.ext
    · simp [tubeConeFrameRows, tubeSourceBasis, tubeConeSourceFrame, Fin.sum_univ_succ]
      first
      | rfl
      | change (_ : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + _ • (0 : EuclideanSpace ℝ (Fin 1)) = 0
        simp
    · simp [tubeConeFrameRows, tubeSourceBasis, tubeConeSourceFrame, Fin.sum_univ_succ]
      first
      | change (_ : ℝ) • (0 : E2) = 0
        rw [smul_zero]
      | change (_ : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + _ • EuclideanSpace.single 1 (1 : ℝ) = _
        ext j
        fin_cases j <;> simp

theorem nativeTubeConeFrame_inverse (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) =
      tubeConeSourceFrame K nu (x : Source) i := by
  simp only [nativeTubeConeFrame, nativeFrameCombination, map_sum, map_smul,
    nativeTubeTangent_inverse]
  exact tubeConeSourceFrame_eq_combination K nu (x : Source) i

theorem tubeConeSourceFrame_orthonormal (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    {x : Source} (hx : x.2 ≠ 0) (i j : Fin 3) :
    tubeProductConeTensor K nu x (tubeConeSourceFrame K nu x i) (tubeConeSourceFrame K nu x j) =
      if i = j then 1 else 0 := by
  have hs := (tubeLongitudinalSpeed_pos K x.1).ne'
  fin_cases i <;> fin_cases j <;>
    simp [tubeConeSourceFrame, tubeProductConeTensor_apply, tubeLongitudeForm_angularDirection,
      NormalCone.metric, hx, hnu]
  field_simp

/-- Literal native orthonormality, paired with the separately proved positive determinant. -/
theorem nativeTubeConeFrame_orthonormal (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) (i j : Fin 3) :
    patchedConeInner K nu (nativeTubeParam K x) (nativeTubeConeFrame K nu x i)
      (nativeTubeConeFrame K nu x j) = if i = j then 1 else 0 := by
  rw [patchedConeInner_near K nu (nativeTubeParam_mem_puncturedTube K x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx)]
  unfold nativeTubeConeInner
  rw [nativeTubeConeFrame_inverse, nativeTubeConeFrame_inverse, tubeInverse_nativeTubeParam]
  exact tubeConeSourceFrame_orthonormal K hnu x.property.2 i j

end KnotHolonomy.Dots.Development.SphereIntegration
