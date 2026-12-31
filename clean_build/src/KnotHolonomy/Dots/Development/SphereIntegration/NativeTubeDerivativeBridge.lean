import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSource
import KnotHolonomy.Dots.Development.SphereIntegration.NativeMetricGramChange

/-! Exact inverse and ambient derivative identities for the literal native
tube map. Every source tangent conversion is the proved differential of its
actual open inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- The true inverse-tube derivative recovers the true source angular/Cartesian basis. -/
theorem nativeTubeTangent_inverse (K : Representative) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x) (nativeTubeTangent K x i) =
      tubeSourceBasis (x : Source) i := by
  have he : tubeInverse K ∘ nativeTubeParam K = (fun y : nativeTubeSourceOpen K => (y : Source)) :=
    funext (tubeInverse_nativeTubeParam K)
  have hc := mfderiv_comp x
    ((tubeInverse_contMDiffAt K (nativeTubeParam_mem_puncturedTube K x)).mdifferentiableAt (by simp))
    ((nativeTubeParam_contMDiff K x).mdifferentiableAt (by simp))
  rw [he] at hc
  have ha := congrArg (fun L : TangentSpace sourceModel x →L[ℝ] TangentSpace sourceModel (x : Source) =>
    L ((nativeTubeSourceDerivativeEquiv K x).symm (tubeSourceBasis (x : Source) i))) hc
  change nativeTubeSourceDerivativeEquiv K x
      ((nativeTubeSourceDerivativeEquiv K x).symm (tubeSourceBasis (x : Source) i)) =
    mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x) (nativeTubeTangent K x i) at ha
  rw [ContinuousLinearEquiv.apply_symm_apply] at ha
  exact ha.symm

/-- Ambient differentiation of the actual native tube map agrees with the
previously proved actual angular and normal-fiber derivative frame. -/
theorem nativeTubeTangent_ambient (K : Representative) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    complementAmbientTangent K (nativeTubeParam K x) (nativeTubeTangent K x i) =
      tubeOrientedVectors K x.1.1 x.1.2 (tubeAngularTangent K (x : Source)) i.succ := by
  have hl := mvfderiv_comp x
    ((complementAmbientMap_contMDiff K (nativeTubeParam K x)).mdifferentiableAt (by simp))
    ((nativeTubeParam_contMDiff K x).mdifferentiableAt (by simp))
  have hr := mvfderiv_comp x ((ambientTube_contMDiff K (x : Source)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := sourceModel) (U := nativeTubeSourceOpen K) (n := ∞) x).mdifferentiableAt (by simp))
  have he : complementAmbientMap K ∘ nativeTubeParam K =
      ambientTube K ∘ (fun y : nativeTubeSourceOpen K => (y : Source)) := rfl
  rw [he] at hl
  have hc := hl.symm.trans hr
  have ha := congrArg (fun L : TangentSpace sourceModel x →L[ℝ] E4 =>
    L ((nativeTubeSourceDerivativeEquiv K x).symm (tubeSourceBasis (x : Source) i))) hc
  change complementAmbientTangent K (nativeTubeParam K x) (nativeTubeTangent K x i) =
    mvfderiv sourceModel (ambientTube K) (x : Source)
      (nativeTubeSourceDerivativeEquiv K x
        ((nativeTubeSourceDerivativeEquiv K x).symm (tubeSourceBasis (x : Source) i))) at ha
  rw [ContinuousLinearEquiv.apply_symm_apply, tubeSourceBasis_ambient] at ha
  exact ha

theorem nativeTubeTangent_roundGram (K : Representative) (x : nativeTubeSourceOpen K) :
    nativeVectorRoundGram K (nativeTubeParam K x) (nativeTubeTangent K x) =
      tubeRoundSourceGram K (x : Source) := by
  ext i j
  rw [nativeVectorRoundGram, complementRoundInner, nativeTubeTangent_ambient, nativeTubeTangent_ambient,
    tubeRoundSourceGram_eq_ambient]
  rfl

/-- On the exact inner product-cone region, the actual native metric pulls
back to the actual true-speed product tensor on the original source. -/
theorem nativeTubeTangent_patched_inner (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) (i j : Fin 3) :
    patchedConeInner K nu (nativeTubeParam K x) (nativeTubeTangent K x i) (nativeTubeTangent K x j) =
      tubeProductConeTensor K nu (x : Source) (tubeSourceBasis (x : Source) i) (tubeSourceBasis (x : Source) j) := by
  rw [patchedConeInner_near K nu (nativeTubeParam_mem_puncturedTube K x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx)]
  unfold nativeTubeConeInner
  rw [nativeTubeTangent_inverse, nativeTubeTangent_inverse, tubeInverse_nativeTubeParam]

end KnotHolonomy.Dots.Development.SphereIntegration
