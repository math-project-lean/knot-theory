import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
open Bundle Manifold Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff Manifold
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereHasItsActualDeterminantNormalizedCharts

set_option linter.unusedVariables false in
def ExpectedWholeB2500 : Prop :=
  (∀ p : S4, Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)) ∧
  ∀ (Zr : VectorBundleCore ℝ S4 ASDSectors.SU2Model Bool)
    (Zc : VectorBundleCore ℂ S4 ASDSectors.SU2Model Bool)
    (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (Δ : ASDSectors.SU2Model [⋀^Fin 2]→L[ℂ] ℂ),
    Zr.toFiberBundleCore = Zc.toFiberBundleCore →
    N.Fiber = Zr.Fiber →
    HEq N.totalTopology Zr.toTopologicalSpace →
    HEq N.fiberBundle Zr.fiberBundle →
    HEq N.complexVectorBundle Zc.vectorBundle →
    (∀ p, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup ASDSectors.SU2Model)) →
    (∀ p, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ ASDSectors.SU2Model)) →
    (∀ p, HEq (N.determinant p) Δ) →
    (∀ v w : ASDSectors.SU2Model, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) →
    (∀ (i j : Bool) (p : S4), p ∈ Zc.baseSet i → p ∈ Zc.baseSet j →
      ∀ v w : ASDSectors.SU2Model,
        Δ ![Zc.coordChange i j p v, Zc.coordChange i j p w] = Δ ![v,w]) →
    ∀ (a p : S4),
      let chart := S4LocalTwistedCharts.fundamentalChart N a
      ∀ hp : p ∈ chart.baseSet,
        (∀ (v w : N.Fiber p),
          let vc := (chart (⟨p,v⟩ : Bundle.TotalSpace ASDSectors.SU2Model N.Fiber)).2
          let wc := (chart (⟨p,w⟩ : Bundle.TotalSpace ASDSectors.SU2Model N.Fiber)).2
          N.determinant p ![v,w] = vc 0 * wc 1 - vc 1 * wc 0) ∧
        ∀ v w : ASDSectors.SU2Model,
          N.determinant p ![chart.symmL ℂ p v,chart.symmL ℂ p w] = v 0 * w 1 - v 1 * w 0

private theorem sphere_tangent_isometry (p : S4) :
    Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ) := by
  have hp : (p : E5) ≠ 0 := by
    intro hz
    have hn := mem_sphere_zero_iff_norm.mp p.property
    simp [hz] at hn
  let _ : Fact (finrank ℝ E5 = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hdim := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 4) hp
  exact ⟨((stdOrthonormalBasis ℝ _).reindex (finCongr hdim)).repr.symm⟩

theorem the_original_selected_sphere_has_its_actual_determinant_normalized_charts :
    ExpectedWholeB2500 := by
  refine ⟨sphere_tangent_isometry, ?_⟩
  intro Zr Zc N Δ hCore hF hTop hBundle _hComplex hNorm hInner hDet hΔ hTransition
  rcases N with @⟨V, nV, iV, rV, tower, top, fB, cB, rB, smB, hSq, det, hDetNe,
    hDetNorm, hDetSmooth⟩
  dsimp only at hF hTop hBundle hNorm hInner hDet ⊢
  subst V
  have hn : nV = fun _ => inferInstanceAs (NormedAddCommGroup ASDSectors.SU2Model) :=
    funext fun p => eq_of_heq (hNorm p)
  subst nV
  have hi : iV = fun _ => inferInstanceAs (InnerProductSpace ℂ ASDSectors.SU2Model) :=
    funext fun p => eq_of_heq (hInner p)
  subst iV
  have ht : top = Zr.toTopologicalSpace := eq_of_heq hTop
  subst top
  have hb : fB = Zr.fiberBundle := eq_of_heq hBundle
  subst fB
  intro a p hp
  let t := Zr.localTriv (Zr.indexAt a)
  have hp' : p ∈ Zc.baseSet (Zr.indexAt a) := by
    change p ∈ Zc.toFiberBundleCore.baseSet (Zr.indexAt a)
    rw [← congrArg FiberBundleCore.baseSet hCore]
    exact hp
  have hRead (v : Zr.Fiber p) :
      (t (⟨p, v⟩ : Zr.TotalSpace)).2 = Zc.coordChange (Zc.indexAt p) (Zr.indexAt a) p v :=
    congrArg (fun Z : FiberBundleCore Bool S4 ASDSectors.SU2Model =>
      Z.coordChange (Z.indexAt p) (Zr.indexAt a) p v) hCore
  have hDetp : det p = Δ := eq_of_heq (hDet p)
  have hForward (v w : Zr.Fiber p) :
      det p ![v,w] =
        (t (⟨p,v⟩ : Zr.TotalSpace)).2 0 * (t (⟨p,w⟩ : Zr.TotalSpace)).2 1 -
        (t (⟨p,v⟩ : Zr.TotalSpace)).2 1 * (t (⟨p,w⟩ : Zr.TotalSpace)).2 0 := by
    rw [hDetp, hRead v, hRead w, ← hΔ]
    exact (hTransition (Zc.indexAt p) (Zr.indexAt a) p (Zc.mem_baseSet_at p) hp' v w).symm
  refine ⟨hForward, ?_⟩
  intro v w
  let _ : ∀ x : S4, Module ℂ (Zr.Fiber x) :=
    fun _ => inferInstanceAs (Module ℂ ASDSectors.SU2Model)
  let _ : VectorBundle ℂ ASDSectors.SU2Model Zr.Fiber := cB
  let _ : MemTrivializationAtlas t := ⟨⟨Zr.indexAt a, rfl⟩⟩
  change det p ![t.symmL ℂ p v, t.symmL ℂ p w] = v 0 * w 1 - v 1 * w 0
  have htBase : p ∈ t.baseSet := hp
  rw [t.symmL_apply (R := ℂ) htBase v, t.symmL_apply (R := ℂ) htBase w]
  simpa only [t.apply_mk_symm htBase] using hForward (t.symm p v) (t.symm p w)

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereHasItsActualDeterminantNormalizedCharts
