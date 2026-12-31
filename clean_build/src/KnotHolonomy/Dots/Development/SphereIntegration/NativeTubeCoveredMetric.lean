import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredConnection

/-! Actual native metric pullback and preservation of the full longitudinal covector remainder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The actual inverse-tube differential of the covered parameter is the actual source-cover differential. -/
theorem nativeTubeCoveredParam_inverse_differential (K : Representative) (n : ℕ)
    (x : nativeTubeSourceOpen K) (u : TangentSpace sourceModel x) :
    mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeCoveredParam K n x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x u) =
      mfderiv sourceModel sourceModel (tubeSourceCover n) (x : Source)
        (nativeTubeSourceDerivativeEquiv K x u) := by
  let inc : nativeTubeSourceOpen K → Source := fun y => (y : Source)
  have hi : MDifferentiable sourceModel sourceModel inc :=
    (show ContMDiff sourceModel sourceModel ∞ inc from contMDiff_subtype_val).mdifferentiable (by simp)
  have ht := (tubeInverse_contMDiffAt K (nativeTubeParam_mem_puncturedTube K
    (nativeTubeSourceCover K n x))).mdifferentiableAt (by simp)
  have hf := (nativeTubeCoveredParam_contMDiff K n).mdifferentiable (by simp)
  have hg := (tubeSourceCover_contMDiffAt n x.property.2).mdifferentiableAt (by simp)
  have he : tubeInverse K ∘ nativeTubeCoveredParam K n = tubeSourceCover n ∘ inc := by
    funext y
    exact tubeInverse_nativeTubeParam K (nativeTubeSourceCover K n y)
  have h := congrArg (fun f : nativeTubeSourceOpen K → Source => mfderiv sourceModel sourceModel f x u) he
  rw [mfderiv_comp x ht (hf x), mfderiv_comp x hg (hi x)] at h
  exact h

/-- The actual native patched metric pulls back to the true-speed Euclidean product on the inner cover. -/
theorem patchedConeInner_coveredParam (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K)
    (u v : TangentSpace sourceModel x) :
    patchedConeInner K (n : ℝ) (nativeTubeCoveredParam K n x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x u)
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x v) =
      tubeProductConeTensor K 1 (x : Source) (nativeTubeSourceDerivativeEquiv K x u)
        (nativeTubeSourceDerivativeEquiv K x v) := by
  have hp : nativeTubeCoveredParam K n x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (nativeTubeSourceCover K n x)
  have hr : ‖(tubeInverse K (nativeTubeCoveredParam K n x)).2‖ ≤ innerRadius K := by
    change ‖(tubeInverse K (nativeTubeParam K (nativeTubeSourceCover K n x))).2‖ ≤ _
    rw [tubeInverse_nativeTubeParam]
    change ‖NormalCone.coverMap n x.1.2‖ ≤ _
    rw [NormalCone.coverMap_norm]
    exact hx
  rw [patchedConeInner_near K (n : ℝ) hp hr]
  unfold nativeTubeConeInner
  rw [nativeTubeCoveredParam_inverse_differential, nativeTubeCoveredParam_inverse_differential]
  change tubeProductConeTensor K (n : ℝ) (tubeInverse K (nativeTubeParam K (nativeTubeSourceCover K n x))) _ _ = _
  rw [tubeInverse_nativeTubeParam]
  exact tubeProductConeTensor_sourceCover K hn x.property.2 _ _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An arbitrary genuine base-circle covector, pulled to the actual source; no longitude primitive is chosen. -/
def nativeTubeLongitudeCovector (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] V)
    (x : nativeTubeSourceOpen K) : TangentSpace sourceModel x →L[ℝ] V :=
  (beta x.1.1).comp ((ContinuousLinearMap.fst ℝ E1 E2).comp
    (nativeTubeSourceDerivativeEquiv K x).toContinuousLinearMap)

/-- The complete base-circle covector survives the cover exactly, independent of the normal point. -/
theorem nativeTubeLongitudeCovector_cover (K : Representative) (n : ℕ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] V) (x : nativeTubeSourceOpen K) :
    (nativeTubeLongitudeCovector K beta (nativeTubeSourceCover K n x)).comp
      (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x) = nativeTubeLongitudeCovector K beta x := by
  ext u
  change beta x.1.1 (nativeTubeSourceDerivativeEquiv K (nativeTubeSourceCover K n x)
    (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x u)).1 = _
  rw [nativeTubeSourceCover_mfderiv, tubeSourceCover_mfderiv n x.property.2]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
