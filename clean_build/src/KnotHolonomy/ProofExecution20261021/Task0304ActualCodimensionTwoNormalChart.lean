import KnotHolonomy.Geometry.SurfaceLocalGeometry
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
A local chart for the literal map `(u,t) ↦ f u + N t` in the actual E4.
The complement N is chosen in the orthogonal complement of the actual tangent
map at the centre. It is constant in this coordinate patch, not a global normal
frame and not a claim that N is normal to the surface at every other point.
The final zero-section statement concerns precisely the displayed local patch.
Isolating this patch from other parts of an embedded surface remains a caller's
embedding argument; no assertion about the entire original Sigma is hidden here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Function Filter
open scoped Topology ContDiff InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCodimensionTwoNormalChart

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Unknotting

private theorem tangent_orthogonal_completion
    (L : Plane →L[ℝ] SphereChart.E4) (hL : Injective L) :
    ∃ A : (Plane × Plane) ≃L[ℝ] SphereChart.E4,
      (∀ u, A (u,0) = L u) ∧
      (∀ u v, inner ℝ (L u) (A (0,v)) = 0) := by
  classical
  let p : Submodule ℝ SphereChart.E4 := LinearMap.range L.toLinearMap
  let q : Submodule ℝ SphereChart.E4 := pᗮ
  let eT : Plane ≃ₗ[ℝ] p := LinearEquiv.ofInjective L.toLinearMap hL
  have hp : Module.finrank ℝ p = 2 := by
    simpa only [p, Plane, finrank_euclideanSpace_fin] using
      (LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL)
  have hq : Module.finrank ℝ q = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal' (K := p) (n := 2)
    simp only [hp, SphereChart.E4, finrank_euclideanSpace_fin]
  let eN : Plane ≃ₗ[ℝ] q := LinearEquiv.ofFinrankEq Plane q (by
    simp only [Plane, finrank_euclideanSpace_fin, hq])
  let A : (Plane × Plane) ≃L[ℝ] SphereChart.E4 :=
    ((eT.prodCongr eN).trans
      (p.prodEquivOfIsCompl q p.isCompl_orthogonal)).toContinuousLinearEquiv
  refine ⟨A,?_,?_⟩
  · intro u
    change (eT u : SphereChart.E4) + (eN 0 : SphereChart.E4) = L u
    simp only [map_zero, Submodule.coe_zero, add_zero]
    rfl
  · intro u v
    change inner ℝ (L u) ((eT 0 : SphereChart.E4) + (eN v : SphereChart.E4)) = 0
    simp only [map_zero, Submodule.coe_zero, zero_add]
    exact p.inner_right_of_mem_orthogonal
      (show L u ∈ p from ⟨u,rfl⟩) (eN v).property

/-- Pointwise codimension-two geometry for an actual smooth local parameterization.
The returned ambient chart is the inverse of the literal transverse extension.
No global normal frame, orientation, whole-surface isolation, meridian or W is asserted. -/
theorem actual_codimension_two_normal_chart
    (f : Plane → SphereChart.E4) (U : Set Plane)
    (hU : IsOpen U) (h0 : (0 : Plane) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (L : Plane →L[ℝ] SphereChart.E4)
    (hder : HasFDerivAt f L 0) (hinj : Injective L) :
    ∃ N : Plane →L[ℝ] SphereChart.E4,
      Injective N ∧ (∀ u v, inner ℝ (L u) (N v) = 0) ∧
      ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
        f 0 ∈ E.source ∧ E (f 0) = (0,0) ∧
        (∀ z, E.symm z = f z.1 + N z.2) ∧
        E.target ⊆ Prod.fst ⁻¹' U ∧
        ContDiffOn ℝ ∞ E E.source ∧
        ContDiffOn ℝ ∞ E.symm E.target ∧
        _root_.Topology.IsOpenEmbedding
          (fun z : ↥E.target => f z.val.1 + N z.val.2) ∧
        (∀ y ∈ E.source,
          y ∈ f '' {u : Plane | (u,0) ∈ E.target} ↔ (E y).2 = 0) := by
  classical
  obtain ⟨A,hA,hAorth⟩ := tangent_orthogonal_completion L hinj
  let N : Plane →L[ℝ] SphereChart.E4 :=
    A.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Plane Plane)
  have hN (v : Plane) : N v = A (0,v) := rfl
  have hNinj : Injective N := by
    intro v w h
    exact congrArg Prod.snd (A.injective h)
  let Phi : Plane × Plane → SphereChart.E4 := fun z => f z.1 + N z.2
  have hPhiAt (z : Plane × Plane) (hz : z.1 ∈ U) : ContDiffAt ℝ ∞ Phi z := by
    exact (((hf z.1 hz).contDiffAt (hU.mem_nhds hz)).comp z contDiffAt_fst).add
      (N.contDiff.contDiffAt.comp z contDiffAt_snd)
  have hlin :
      L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
        N.comp (ContinuousLinearMap.snd ℝ Plane Plane) = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    change L z.1 + N z.2 = A z
    rw [hN, ← hA]
    rw [← map_add]
    exact congrArg A (Prod.ext (add_zero z.1) (zero_add z.2))
  have hPhiDer : HasFDerivAt Phi A.toContinuousLinearMap (0,0) := by
    rw [← hlin]
    exact (hder.comp (0,0) (hasFDerivAt_fst (p := (0,0)))).add
      (N.hasFDerivAt.comp (0,0) (hasFDerivAt_snd (p := (0,0))))
  have hPhi0 := hPhiAt (0,0) h0
  let e0 : OpenPartialHomeomorph (Plane × Plane) SphereChart.E4 :=
    hPhi0.toOpenPartialHomeomorph Phi hPhiDer (by simp)
  have hInv0 : fderiv ℝ Phi (0,0) ∈
      range ((↑) : ((Plane × Plane) ≃L[ℝ] SphereChart.E4) →
        ((Plane × Plane) →L[ℝ] SphereChart.E4)) :=
    ⟨A,hPhiDer.fderiv.symm⟩
  have hInvNear : ∀ᶠ z in 𝓝 ((0,0) : Plane × Plane), fderiv ℝ Phi z ∈
      range ((↑) : ((Plane × Plane) ≃L[ℝ] SphereChart.E4) →
        ((Plane × Plane) →L[ℝ] SphereChart.E4)) :=
    (hPhi0.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearEquiv.isOpen.eventually_mem hInv0)
  obtain ⟨V,hVsub,hVopen,hV0⟩ := mem_nhds_iff.mp hInvNear
  let S : Set (Plane × Plane) := V ∩ Prod.fst ⁻¹' U
  have hS : IsOpen S := hVopen.inter (hU.preimage continuous_fst)
  let e : OpenPartialHomeomorph (Plane × Plane) SphereChart.E4 := e0.restrOpen S hS
  have hefun : (e : (Plane × Plane) → SphereChart.E4) = Phi := rfl
  have he0 : ((0,0) : Plane × Plane) ∈ e.source := by
    change (0,0) ∈ e0.source ∧ (0,0) ∈ S
    exact ⟨hPhi0.mem_toOpenPartialHomeomorph_source hPhiDer (by simp),hV0,h0⟩
  have heU : e.source ⊆ Prod.fst ⁻¹' U := fun _ hz => hz.2.2
  have heSmooth : ContDiffOn ℝ ∞ e e.source := by
    intro z hz
    change ContDiffWithinAt ℝ ∞ Phi e.source z
    exact (hPhiAt z (heU hz)).contDiffWithinAt
  have heInvSmooth : ContDiffOn ℝ ∞ e.symm e.target := by
    intro y hy
    have hz : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨B,hB⟩ := hVsub hz.2.1
    have hBd : HasFDerivAt e (B : (Plane × Plane) →L[ℝ] SphereChart.E4) (e.symm y) := by
      change HasFDerivAt Phi (B : (Plane × Plane) →L[ℝ] SphereChart.E4) (e.symm y)
      rw [hB]
      exact ((hPhiAt (e.symm y) (heU hz)).differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm (f₀' := B) hy hBd (hPhiAt (e.symm y) (heU hz))).contDiffWithinAt
  refine ⟨N,hNinj,?_,e.symm,?_,?_,?_,heU,heInvSmooth,heSmooth,?_,?_⟩
  · intro u v
    exact hAorth u v
  · simpa only [OpenPartialHomeomorph.symm_source, hefun, Phi, map_zero, add_zero] using e.map_source he0
  · simpa only [hefun, Phi, map_zero, add_zero] using e.left_inv he0
  · intro z
    rfl
  · exact e.isOpenEmbedding_restrict
  · intro y hy
    constructor
    · rintro ⟨u,hu,huy⟩
      have hleft := e.left_inv hu
      have hval : e (u,0) = f u := by simp only [hefun, Phi, map_zero, add_zero]
      rw [hval,huy] at hleft
      exact congrArg Prod.snd hleft
    · intro hn
      have hz : e.symm y ∈ e.source := e.map_target hy
      have hp : ((e.symm y).1,(0 : Plane)) = e.symm y := by
        exact Prod.ext rfl hn.symm
      refine ⟨(e.symm y).1,?_,?_⟩
      · change ((e.symm y).1,(0 : Plane)) ∈ e.symm.target
        rw [OpenPartialHomeomorph.symm_target, hp]
        exact hz
      · calc
          f (e.symm y).1 = e (e.symm y) := by simp only [hefun, Phi, hn, map_zero, add_zero]
          _ = y := e.right_inv hy

end KnotHolonomy.ProofExecution20261021.Task0304ActualCodimensionTwoNormalChart
