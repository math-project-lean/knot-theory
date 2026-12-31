import KnotHolonomy.Geometry.SurfaceRelativeMorse
import KnotHolonomy.Geometry.HalfSpace2Localization
import TauCeti.Analysis.Calculus.Morse.NormalForm
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Actual signed quadratic Morse charts on smooth surfaces

All charts below belong to the genuine ordinary-model intrinsic interior.
The original surface retains its actual half-plane model. Quadratic-form
isometry equivalences preserve quadratic forms, not Euclidean norms; their
underlying finite-dimensional linear equivalences supply both continuous
coordinate directions. No collar, handle or genus data is an input.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
universe u
namespace KnotHolonomy.Geometry.SurfaceMorseCharts
open SurfaceLocalGeometry SurfaceRelativeMorse

/-- A genuine existing plateau cutoff produces a global smooth representative
of an actual open Euclidean smooth germ, regardless of off-domain values. -/
theorem exists_global_smooth_germ_on_open
    {g : Plane → ℝ} {V : Set Plane} (hV : IsOpen V)
    (hg : ContDiffOn ℝ ∞ g V) {x : Plane} (hx : x ∈ V) :
    ∃ G : Plane → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x] g := by
  obtain ⟨φ, hφ, _, hφV, _, W, hW, hxW, _, hOne⟩ :=
    HalfSpace2Localization.exists_smooth_cutoff_near_point V hV x hx
  refine ⟨fun y => φ y * g y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport φ
    · exact hφ.contDiffAt.mul (hg.contDiffAt (hV.mem_nhds (hφV hy)))
    · have he : (fun z => φ z * g z) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        simp only [hz, Pi.zero_apply, zero_mul]
      exact ContDiffAt.congr_of_eventuallyEq
        (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Plane => (0 : ℝ)) y) he
  · filter_upwards [hW.mem_nhds hxW] with y hy
    rw [hOne hy, one_mul]

/-- Actual function germs preserve the value and both genuine derivatives. -/
theorem germ_value_derivative_hessian_eq {G g : Plane → ℝ} {x : Plane}
    (he : G =ᶠ[𝓝 x] g) :
    G x = g x ∧ fderiv ℝ G x = fderiv ℝ g x ∧
      fderiv ℝ (fderiv ℝ G) x = fderiv ℝ (fderiv ℝ g) x :=
  ⟨he.eq_of_nhds, he.fderiv_eq, he.fderiv.fderiv_eq⟩

/-- The signed coordinates come from actual quadratic-form preservation.
No Euclidean norm isometry is asserted: continuity in both directions follows
from the underlying finite-dimensional linear equivalence. -/
theorem exists_hessian_signed_coordinates
    (H : Plane →L[ℝ] (Plane →L[ℝ] ℝ))
    (hS : ∀ v w : Plane, H v w = H w v)
    (hI : H.IsInvertible) :
    ∃ s : Fin 2 → ℝ, (∀ i, s i = -1 ∨ s i = 1) ∧
      ∃ L : Plane ≃L[ℝ] Plane,
        ∀ z : Plane, (2 : ℝ)⁻¹ * H z z =
          ∑ i : Fin 2, s i * (L z i) ^ 2 := by
  let B : LinearMap.BilinForm ℝ Plane := (2 : ℝ)⁻¹ • H.toBilinForm
  let Q : QuadraticForm ℝ Plane := B.toQuadraticMap
  have hBS : ∀ v w : Plane, B v w = B w v := by
    intro v w
    change (2 : ℝ)⁻¹ * H v w = (2 : ℝ)⁻¹ * H w v
    rw [hS]
  have hBinj : Injective B := by
    intro v w hvw
    apply hI.injective
    ext z
    have he := congrArg (fun l : Plane →ₗ[ℝ] ℝ => l z) hvw
    change (2 : ℝ)⁻¹ * H v z = (2 : ℝ)⁻¹ * H w z at he
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) he
  have hBsep : B.SeparatingLeft := by
    rw [LinearMap.separatingLeft_iff_ker_eq_bot, LinearMap.ker_eq_bot]
    exact hBinj
  have hAssoc : QuadraticMap.associated (R := ℝ) Q = B :=
    QuadraticMap.associated_left_inverse ℝ hBS
  have hQsep : (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft := by
    rw [hAssoc]
    exact hBsep
  have hDiag : ∃ s : Fin 2 → ℝ, (∀ i, s i = -1 ∨ s i = 1) ∧
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ s) := by
    have h := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared Q hQsep
    change (∃ s : Fin (Module.finrank ℝ Plane) → ℝ,
      (∀ i, s i = -1 ∨ s i = 1) ∧
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ s)) at h
    have hr : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    rw [hr] at h
    exact h
  obtain ⟨s, hs, ⟨e⟩⟩ := hDiag
  let L : Plane ≃L[ℝ] Plane := e.toLinearEquiv.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
  refine ⟨s, hs, L, ?_⟩
  intro z
  change (2 : ℝ)⁻¹ * H z z = ∑ i : Fin 2, s i * (e z i) ^ 2
  have hQ : Q z = (2 : ℝ)⁻¹ * H z z := rfl
  rw [← hQ, ← e.map_app' z, QuadraticMap.weightedSumSquares_apply]
  simp only [smul_eq_mul, pow_two]
  rfl


variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

/-- Actual signed quadratic charts in any original-surface neighborhood. Both
smooth coordinate directions and the old half-plane-model inverse are proved.
The source is genuinely restricted to the original open coordinate target,
the equality germ and the prescribed original-surface neighborhood. -/
theorem exists_surface_morse_chart_within
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p)
    (U : Set S) (hU : U ∈ 𝓝 (p : S)) :
    ∃ (s : Fin 2 → ℝ)
      (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane),
      (∀ i, s i = -1 ∨ s i = 1) ∧
      p ∈ ψ.source ∧ ψ p = 0 ∧
      IsOpen ((Subtype.val : SurfaceInterior S → S) '' ψ.source) ∧
      ((Subtype.val : SurfaceInterior S → S) '' ψ.source) ⊆ U ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
      ContMDiffOn ordinaryModel boundaryModel ∞
        (fun y : Plane => (ψ.symm y : S)) ψ.target ∧
      (∀ q ∈ ψ.source,
        f (q : S) = f (p : S) +
          ∑ i : Fin 2, s i * (ψ q i) ^ 2) := by
  let e := interiorChart p
  let x := e p
  let g := coordinateFunction f p
  have hpE : p ∈ e.source := mem_chart_source Plane p
  have hxE : x ∈ e.target := e.map_source hpE
  have hg : ContDiffOn ℝ ∞ g e.target := fun y hy =>
    (coordinateFunction_contDiffAt f.contMDiff p hy).contDiffWithinAt
  obtain ⟨G, hG, he⟩ := exists_global_smooth_germ_on_open e.open_target hg hxE
  have hpG : TauCeti.IsNondegenerateCriticalPoint G x := hp.congr_of_eventuallyEq he.symm
  have hGjet := germ_value_derivative_hessian_eq he
  have hgbase : g x = f (p : S) := by
    change f ((e.symm (e p) : SurfaceInterior S) : S) = f (p : S)
    rw [e.left_inv hpE]
  have hGbase : G x = f (p : S) := hGjet.1.trans hgbase
  have hHg : fderiv ℝ (fderiv ℝ G) x = coordinateHessian f p p := hGjet.2.2
  obtain ⟨θ, hxθ, hθx, hθF, hθI, hθeq⟩ := hpG.exists_morse_chart hG
  obtain ⟨W, hWG, hWopen, hxW⟩ := mem_nhds_iff.mp he
  let η := θ.restrOpen (e.target ∩ W) (e.open_target.inter hWopen)
  have hxη : x ∈ η.source := ⟨hxθ, hxE, hxW⟩
  have hηF : ContMDiffOn ordinaryModel ordinaryModel ∞ η η.source :=
    (hθF.mono (fun _ hy => hy.1)).contMDiffOn
  have hηI : ContMDiffOn ordinaryModel ordinaryModel ∞ η.symm η.target :=
    (hθI.mono (fun _ hy => hy.1)).contMDiffOn
  have hHS : ∀ v w : Plane, coordinateHessian f p p v w = coordinateHessian f p p w v := by
    intro v w
    exact ((coordinateFunction_contDiffAt f.contMDiff p hxE).isSymmSndFDerivAt (by simp)).eq v w
  obtain ⟨s, hs, L, hL⟩ := exists_hessian_signed_coordinates (coordinateHessian f p p) hHS hp.isInvertible
  let τ := e.trans η
  have hpτ : p ∈ τ.source := ⟨hpE, hxη⟩
  have heF : ContMDiffOn ordinaryModel ordinaryModel ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      (I := ordinaryModel) (n := ∞) p)
  have heI : ContMDiffOn ordinaryModel ordinaryModel ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      (I := ordinaryModel) (n := ∞) p)
  have hτF : ContMDiffOn ordinaryModel ordinaryModel ∞ τ τ.source :=
    hηF.comp (heF.mono (fun _ hq => hq.1)) (fun _ hq => hq.2)
  have hτI : ContMDiffOn ordinaryModel ordinaryModel ∞ τ.symm τ.target :=
    heI.comp (hηI.mono (fun _ hy => hy.1)) (fun _ hy => hy.2)
  let ζ := τ.transHomeomorph L.toHomeomorph
  have hζF : ContMDiffOn ordinaryModel ordinaryModel ∞ ζ ζ.source :=
    L.contDiff.contMDiff.comp_contMDiffOn hτF
  have hζI : ContMDiffOn ordinaryModel ordinaryModel ∞ ζ.symm ζ.target :=
    hτI.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
  obtain ⟨U₀, hU₀U, hU₀open, hpU₀⟩ := mem_nhds_iff.mp hU
  let V₀ : Set (SurfaceInterior S) := Subtype.val ⁻¹' U₀
  have hV₀ : IsOpen V₀ := hU₀open.preimage continuous_subtype_val
  let ψ := ζ.restrOpen V₀ hV₀
  have hpψ : p ∈ ψ.source := ⟨hpτ, hpU₀⟩
  have hψF : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source :=
    hζF.mono (fun _ hq => hq.1)
  have hψI : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target :=
    hζI.mono (fun _ hy => hy.1)
  refine ⟨s, ψ, hs, hpψ, ?_, ?_, ?_, hψF, hψI, ?_, ?_⟩
  · change L (θ (e p)) = 0
    rw [hθx, map_zero]
  · exact interior_inclusion_isOpenEmbedding.isOpenMap ψ.source ψ.open_source
  · rintro q ⟨r, hr, rfl⟩
    exact hU₀U hr.2
  · exact interior_inclusion_contMDiff.comp_contMDiffOn hψI
  · intro q hq
    have hqe : q ∈ e.source := hq.1.1
    have hqη : e q ∈ η.source := hq.1.2
    have hqθ : e q ∈ θ.source := hqη.1
    have hqW : e q ∈ W := hqη.2.2
    have hqg : g (e q) = f (q : S) := by
      change f ((e.symm (e q) : SurfaceInterior S) : S) = f (q : S)
      rw [e.left_inv hqe]
    have hqG : G (e q) = f (q : S) := (hWG hqW).trans hqg
    have hnormal := hθeq (e q) hqθ
    rw [hqG, hGbase, hHg] at hnormal
    change f (q : S) = f (p : S) + ∑ i : Fin 2, s i * (L (θ (e q)) i) ^ 2
    rw [hnormal, hL]

variable [T2Space S] [CompactSpace S]

/-- The already proved whole native relative Morse existence generates actual
signed quadratic charts at every actual critical point, in any actual original
neighborhood. No chart, decomposition or genus existence field is an input. -/
theorem exists_relative_morse_with_signed_charts :
    ∃ f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯,
      RelativeBoundaryConditions f ∧ IsInteriorMorse f ∧
      (criticalLocus f).Finite ∧ InjOn f (criticalLocus f) ∧
      ∀ p : SurfaceInterior S, IsCritical f (p : S) →
        ∀ U : Set S, U ∈ 𝓝 (p : S) →
          ∃ (s : Fin 2 → ℝ)
            (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane),
            (∀ i, s i = -1 ∨ s i = 1) ∧
            p ∈ ψ.source ∧ ψ p = 0 ∧
            IsOpen ((Subtype.val : SurfaceInterior S → S) '' ψ.source) ∧
            ((Subtype.val : SurfaceInterior S → S) '' ψ.source) ⊆ U ∧
            ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
            ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
            ContMDiffOn ordinaryModel boundaryModel ∞
              (fun y : Plane => (ψ.symm y : S)) ψ.target ∧
            (∀ q ∈ ψ.source,
              f (q : S) = f (p : S) +
                ∑ i : Fin 2, s i * (ψ q i) ^ 2) := by
  obtain ⟨f, hBC, hM, hfin, hinj⟩ := exists_relative_morse_distinct (S := S)
  exact ⟨f, hBC, hM, hfin, hinj, fun p hp U hU =>
    exists_surface_morse_chart_within f p (hM p hp) U hU⟩
end KnotHolonomy.Geometry.SurfaceMorseCharts