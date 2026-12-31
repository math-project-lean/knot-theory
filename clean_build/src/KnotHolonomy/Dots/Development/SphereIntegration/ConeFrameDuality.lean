import KnotHolonomy.Dots.Development.SphereIntegration.NativePositiveFrameHodge
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.ConeDivergenceGeometry

/-! Genuine dual coefficients in any native cone-orthonormal basis, for moving-frame divergence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- Basis coefficients equal actual metric contractions, without a tangent norm identification. -/
theorem patchedConeBasis_repr (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p))
    (ho : ∀ i j, patchedConeInner K nu p (e i) (e j) = if i = j then 1 else 0)
    (u : TangentSpace (𝓡 3) p) (i : Fin 3) :
    e.repr u i = patchedConeInner K nu p (e i) u := by
  have h := congrArg (patchedConeFlat K nu z₀ p (e i)) (e.sum_repr u)
  simpa only [map_sum, map_smul, patchedConeFlat_apply, ho, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h

/-- Intrinsic sharp is the exact expansion in every actual orthonormal basis. -/
theorem patchedConeSharp_basis (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p))
    (ho : ∀ i j, patchedConeInner K nu p (e i) (e j) = if i = j then 1 else 0)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeSharp K nu z₀ p a = ∑ j : Fin 3, a (e j) • e j := by
  have h := e.sum_repr (patchedConeSharp K nu z₀ p a)
  simp only [patchedConeBasis_repr K nu z₀ p e ho, patchedConeInner_symmetric K nu p,
    patchedConeInner_sharp K hnu] at h
  exact h.symm

/-- Exact actual coordinate coefficients of the moving native tube fields. -/
def nativeTubeFrameCoordinates (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (j i : Fin 3) : ℝ :=
  nativeCoordinateCovector K z₀ p i (nativeTubeConeVectorField K nu j p)

/-- Their regularity follows from the true native tangent field and actual coordinate differential. -/
theorem nativeTubeFrameCoordinates_contMDiffAt (K : Representative) (nu : ℝ) (z₀ : Circle)
    {p : Complement K} (hp : p ∈ puncturedTube K) (j i : Fin 3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => nativeTubeFrameCoordinates K nu z₀ q j i) p := by
  let X : Complement K → TangentBundle (𝓡 3) (Complement K) :=
    fun q => ⟨q, nativeTubeConeVectorField K nu j q⟩
  let f : TangentBundle (𝓡 3) (Complement K) → ℝ :=
    fun u => nativeCoordinateCovector K z₀ u.proj i u.2
  have hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ X p :=
    nativeTubeConeVectorField_contMDiffAt K nu hp j
  have hf : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞ f (X p) :=
    nativeCoordinateCovector_contMDiff K z₀ i (X p)
  change ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ X) p
  exact hf.comp p hX

end KnotHolonomy.Dots.Development.SphereIntegration
