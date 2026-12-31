import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeGramRegularity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The existing patched native cone metric, bundled on its actual complement.
The tensor is the old constructed tensor literally, not an arbitrary metric
supplied with a later equality assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.FullContracts20261013.BoundaryConeMetric

/-- Bilinearity of the already constructed tangent pairing, without changing
any tangent-space norm or carrier. -/
def bilinear (K : Representative) (nu : ℝ) (p : Complement K) :
    TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (patchedConeInner K nu p)
    (patchedConeInner_add_left K nu p)
    (by intro c u v; exact patchedConeInner_smul_left K nu c p u v)
    (patchedConeInner_add_right K nu p)
    (by intro c u v; exact patchedConeInner_smul_right K nu c p u v)

/-- The literal native metric tensor as two continuous-linear arguments. -/
def tensor (K : Representative) (nu : ℝ) (p : Complement K) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (bilinear K nu p)).toContinuousLinearMap

@[simp] theorem tensor_apply (K : Representative) (nu : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    tensor K nu p u v = patchedConeInner K nu p u v := rfl

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- An inverse-chart derivative applied to a constant vector is a smooth
map into the actual tangent bundle on the chart target. -/
theorem chartPushVector_contMDiffOn (a : M) (w : Model n) :
    ContMDiffOn 𝓘(ℝ, Model n) (𝓡 n).tangent ∞
      (fun x : Model n =>
        (⟨(extChartAt (𝓡 n) a).symm x,
          mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)⟩ :
          TangentBundle (𝓡 n) M))
      (extChartAt (𝓡 n) a).target := by
  let s := (extChartAt (𝓡 n) a).target
  let f := (extChartAt (𝓡 n) a).symm
  let V : Model n → TangentBundle 𝓘(ℝ, Model n) (Model n) :=
    fun x => ⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩
  have hs : IsOpen s := isOpen_extChartAt_target a
  have hf : ContMDiffOn 𝓘(ℝ, Model n) (𝓡 n) ∞ f s := contMDiffOn_extChartAt_symm a
  have hV : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent ∞ V := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  have hT := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn
  have hc := hT.comp hV.contMDiffOn (show Set.MapsTo V s
      (Bundle.TotalSpace.proj ⁻¹' s) from fun x hx => hx)
  apply hc.congr
  intro x hx
  have hfx : MDifferentiableAt 𝓘(ℝ, Model n) (𝓡 n) f x :=
    ((hf x hx).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hs.mem_nhds hx)
  change tangentMap 𝓘(ℝ, Model n) (𝓡 n) f (V x) =
    tangentMapWithin 𝓘(ℝ, Model n) (𝓡 n) f s (V x)
  exact (tangentMapWithin_eq_tangentMap (I := 𝓘(ℝ, Model n)) (I' := 𝓡 n)
    (f := f) (s := s) (p := V x) (hs.uniqueMDiffOn x hx) hfx).symm

/-- Smooth chart coefficients of the literal patched cone tensor. -/
theorem tensor_coefficients_smooth (K : Representative) (nu : ℝ)
    (a : Complement K) (i j : Fin 3) :
    ContDiffOn ℝ ∞
      (fun x : Model 3 => tensor K nu ((extChartAt (𝓡 3) a).symm x)
        (chartFrame a x i) (chartFrame a x j))
      (extChartAt (𝓡 3) a).target := by
  have hc (w : Model 3) : ContDiffOn ℝ ∞
      (fun x : Model 3 => patchedConeInner K nu ((extChartAt (𝓡 3) a).symm x)
        (mfderiv 𝓘(ℝ, Model 3) (𝓡 3) (extChartAt (𝓡 3) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model 3) (𝓡 3) (extChartAt (𝓡 3) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 3) a).target :=
    ((patchedConeInner_quadratic_contMDiff K nu).comp_contMDiffOn
      (chartPushVector_contMDiffOn a w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin 3) ℝ i +
      EuclideanSpace.basisFun (Fin 3) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 3) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 3) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simp only [tensor_apply, map_add]
  exact patchedConeInner_polarization K nu _ (chartFrame a x i) (chartFrame a x j)

/-- The original three-dimensional native cone metric as an actual smooth
positive-definite tangent metric. Only the original nonzero-angle condition
is required. -/
def metric (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) :
    SmoothMetric (n := 3) (Complement K) where
  tensor := tensor K nu
  symmetric := patchedConeInner_symmetric K nu
  positive := patchedConeInner_self_pos K hnu
  coefficients_smooth := tensor_coefficients_smooth K nu

@[simp] theorem metric_tensor_apply (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (p : Complement K) (u v : TangentSpace (𝓡 3) p) :
    (metric K nu hnu).tensor p u v = patchedConeInner K nu p u v := rfl

end KnotHolonomy.FullContracts20261013.BoundaryConeMetric
