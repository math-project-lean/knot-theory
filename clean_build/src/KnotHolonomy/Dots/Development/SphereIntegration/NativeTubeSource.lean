import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceMetricGram
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeMetric

/-! The actual punctured open tube source, its genuine map to the fixed
complement, and explicit tangent conversion through the open-source inclusion.
No totalized inverse is used outside the proved tube domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- The existing actual open tube source with its actual normal zero section removed. -/
def nativeTubeSourceOpen (K : Representative) : TopologicalSpace.Opens Source :=
  tubeDomainOpen K ⊓ ⟨puncturedSource, puncturedSource_isOpen⟩

theorem nativeTubeSource_not_mem_knot (K : Representative) (x : nativeTubeSourceOpen K) :
    tubeMap K (x : Source) ∉ range K := by
  rintro ⟨s, hs⟩
  have hx : (x : Source) ∈ closedRadialDomain (tubeRadius K) := by
    change ‖x.1.2‖ ≤ tubeRadius K
    exact x.property.1.le
  have hz : (s, (0 : E2)) ∈ closedRadialDomain (tubeRadius K) := by
    change ‖(0 : E2)‖ ≤ tubeRadius K
    simpa only [norm_zero] using (tubeRadius_pos K).le
  have he : tubeMap K (x : Source) = tubeMap K (s, (0 : E2)) := by
    rw [tubeMap_zero]
    exact hs.symm
  have hi := tubeMap_injOn_closed K hx hz he
  exact x.property.2 (congrArg Prod.snd hi)

/-- Literal native map to the actual fixed complement, on its true open domain. -/
def nativeTubeParam (K : Representative) (x : nativeTubeSourceOpen K) : Complement K :=
  ⟨tubeMap K (x : Source), nativeTubeSource_not_mem_knot K x⟩

@[simp] theorem nativeTubeParam_coe (K : Representative) (x : nativeTubeSourceOpen K) :
    (nativeTubeParam K x : S3) = tubeMap K (x : Source) := rfl

theorem nativeTubeParam_contMDiff (K : Representative) :
    ContMDiff sourceModel (𝓡 3) ∞ (nativeTubeParam K) := by
  apply (ContMDiff.subtypeVal_comp_iff (complementOpen K) _).mp
  exact (tubeMap_contMDiff K).comp contMDiff_subtype_val

theorem nativeTubeParam_mem_puncturedTube (K : Representative) (x : nativeTubeSourceOpen K) :
    nativeTubeParam K x ∈ puncturedTube K :=
  (tubularHomeomorph K).map_source x.property.1

/-- Actual inverse equation on every point of the genuine punctured tube source. -/
theorem tubeInverse_nativeTubeParam (K : Representative) (x : nativeTubeSourceOpen K) :
    tubeInverse K (nativeTubeParam K x) = (x : Source) :=
  (tubularHomeomorph K).left_inv x.property.1

/-- Proved differential equivalence of the actual open-source inclusion.
It converts tangent representations explicitly instead of silently identifying them. -/
def nativeTubeSourceDerivativeEquiv (K : Representative) (x : nativeTubeSourceOpen K) :
    TangentSpace sourceModel x ≃L[ℝ] TangentSpace sourceModel (x : Source) :=
  (LinearMap.linearEquivOfInjective
    (mfderiv sourceModel sourceModel (fun y : nativeTubeSourceOpen K => (y : Source)) x).toLinearMap
    ((TauCeti.SmoothEmbedding.ofOpens (I := sourceModel) (n := ∞) (nativeTubeSourceOpen K)).isImmersion.mfderiv_injective
      (by simp) x) rfl).toContinuousLinearEquiv

@[simp] theorem nativeTubeSourceDerivativeEquiv_apply (K : Representative) (x : nativeTubeSourceOpen K)
    (u : TangentSpace sourceModel x) :
    nativeTubeSourceDerivativeEquiv K x u =
      mfderiv sourceModel sourceModel (fun y : nativeTubeSourceOpen K => (y : Source)) x u := rfl

/-- The actual native tangent vectors induced by the literal angular/Cartesian source basis. -/
def nativeTubeTangent (K : Representative) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    TangentSpace (𝓡 3) (nativeTubeParam K x) :=
  mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x
    ((nativeTubeSourceDerivativeEquiv K x).symm (tubeSourceBasis (x : Source) i))

end KnotHolonomy.Dots.Development.SphereIntegration
