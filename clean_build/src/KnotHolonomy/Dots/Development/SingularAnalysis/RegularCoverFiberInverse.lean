import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverFiberMap
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeDeckCoefficients

/-! Smooth actual inverse physical fiber transformations for native test descent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover

/-- Genuine smoothness on each constant physical input, derived from the actual
native reconstructed smooth section. -/
theorem regularCoverFiberMap_apply_contMDiff (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (v : RealForm) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (fun x => regularCoverFiberMap K n ell z₀ x v) := by
  let u := scalarTestField K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀
    (fun _ => (1 : ℝ)) contMDiff_const v
  have he : (fun x => regularCoverFiberMap K n ell z₀ x v) =
      (fun x => regularCoverCoefficients K n ell (smoothNativeField K u) x) := by
    funext x
    have hc := scalarTestField_coordinates K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀
      (fun _ => (1 : ℝ)) contMDiff_const v
    have hv : fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K u)
        (nativeTubeCoveredParam K n x) = v := by
      rw [hc]
      exact one_smul ℝ v
    rw [← hv, regularCoverFiberMap_field K hn]
  rw [he]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.mpr fun i => regularCoverCoefficients_component_contMDiff K n ell u i)

/-- The entire actual finite-dimensional operator-valued fiber map is smooth. -/
theorem regularCoverFiberMap_contMDiff (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm →L[ℝ] RealForm) ∞ (regularCoverFiberMap K n ell z₀) := by
  let d := Module.finrank ℝ RealForm
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e1 := ContinuousLinearEquiv.ofFinrankEq hd
  let e2 := (e1.arrowCongr (1 : RealForm ≃L[ℝ] RealForm)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp (regularCoverFiberMap K n ell z₀), ← e2.symm_comp_self]
  exact e2.symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.mpr fun i => regularCoverFiberMap_apply_contMDiff K hn ell z₀ _)

/-- The genuine physical adjoint, which is the inverse on the inner tube. -/
def regularCoverFiberInverse (K : Representative) (n ell : ℕ) (z₀ : Circle)
    (x : nativeTubeSourceOpen K) : RealForm →L[ℝ] RealForm :=
  ContinuousLinearMap.adjoint (regularCoverFiberMap K n ell z₀ x)

theorem regularCoverFiberInverse_left (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) (v : RealForm) :
    regularCoverFiberInverse K n ell z₀ x (regularCoverFiberMap K n ell z₀ x v) = v := by
  let e : RealForm →ₗᵢ[ℝ] RealForm := {
    toLinearMap := (regularCoverFiberMap K n ell z₀ x).toLinearMap
    norm_map' := regularCoverFiberMap_norm K hn ell z₀ x hx }
  apply ext_inner_left ℝ
  intro w
  rw [regularCoverFiberInverse, ContinuousLinearMap.adjoint_inner_right]
  exact e.inner_map_map w v

theorem regularCoverFiberInverse_right (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) (v : RealForm) :
    regularCoverFiberMap K n ell z₀ x (regularCoverFiberInverse K n ell z₀ x v) = v := by
  let e : RealForm →ₗᵢ[ℝ] RealForm := {
    toLinearMap := (regularCoverFiberMap K n ell z₀ x).toLinearMap
    norm_map' := regularCoverFiberMap_norm K hn ell z₀ x hx }
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective (f := e.toLinearMap) e.injective v
  change regularCoverFiberMap K n ell z₀ x w = v at hw
  rw [← hw,regularCoverFiberInverse_left K hn ell z₀ x hx]

/-- The inverse family is genuinely smooth on the punctured source; no cover
or gauge map is extended smoothly across the axis. -/
theorem regularCoverFiberInverse_contMDiff (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm →L[ℝ] RealForm) ∞ (regularCoverFiberInverse K n ell z₀) :=
  (ContinuousLinearMap.adjoint : (RealForm →L[ℝ] RealForm) ≃ₗᵢ[ℝ] (RealForm →L[ℝ] RealForm)).toContinuousLinearEquiv.contDiff.contMDiff.comp
    (regularCoverFiberMap_contMDiff K hn ell z₀)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
