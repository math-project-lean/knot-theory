import KnotHolonomy.Dots.Development.SphereIntegration.NativePositiveFrameHodge
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeFrameMetric
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeRegularity

/-! Actual native Hodge rows in the signed true-speed longitude/radial/angular tube frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The concrete true-speed tube frame has exactly the positive cyclic Hodge rows. -/
theorem patchedConeHodgeTwo_nativeTubeFrame (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K)
    (W : TangentSpace (𝓡 3) (nativeTubeParam K x) →L[ℝ]
      TangentSpace (𝓡 3) (nativeTubeParam K x) →L[ℝ] V)
    (hW : ∀ u, W u u = 0) (i : Fin 3) :
    patchedConeHodgeTwo K nu z₀ (nativeTubeParam K x) W (nativeTubeConeFrame K nu x i) =
      W (nativeTubeConeFrame K nu x (coneHodgeFirst i))
        (nativeTubeConeFrame K nu x (coneHodgeSecond i)) := by
  have hv := patchedConeVolumeForm_tubeFrame K hnu z₀ x hx
  let e := nativePositiveFrameBasis K nu z₀ (nativeTubeParam K x) (nativeTubeConeFrame K nu x) hv
  have he (j : Fin 3) : e j = nativeTubeConeFrame K nu x j := nativePositiveFrameBasis_apply _ _ _ _ _ _ j
  have ho (j k : Fin 3) : patchedConeInner K nu (nativeTubeParam K x) (e j) (e k) =
      if j = k then 1 else 0 := by
    rw [he, he]
    exact nativeTubeConeFrame_orthonormal K hnu.ne' x hx j k
  have hev : patchedConeVolumeForm K nu z₀ (nativeTubeParam K x) e = 1 := by
    convert hv using 1
    exact congrArg (patchedConeVolumeForm K nu z₀ (nativeTubeParam K x)) (funext he)
  simpa only [he] using patchedConeHodgeTwo_positiveBasis K hnu.ne' z₀ (nativeTubeParam K x) e ho hev W hW i

/-- The constructed actual smooth curl uses those same native tube rows; no four-dimensional factor is inserted. -/
theorem nativeSmoothHodgeD1_nativeTubeFrame (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ContMDiffSection (𝓡 3) (EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] V))
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) (i : Fin 3) :
    nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov α (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) =
      nativeSmoothD1 cov α (nativeTubeParam K x)
        (nativeTubeConeFrame K nu x (coneHodgeFirst i))
        (nativeTubeConeFrame K nu x (coneHodgeSecond i)) := by
  rw [nativeSmoothHodgeD1_apply]
  exact patchedConeHodgeTwo_nativeTubeFrame K hnu z₀ x hx _ (nativeSmoothD1_self cov α _) i

end KnotHolonomy.Dots.Development.SphereIntegration
