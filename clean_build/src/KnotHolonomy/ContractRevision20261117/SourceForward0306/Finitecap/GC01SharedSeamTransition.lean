import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryOverlapSmooth
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Two seam charts using the SAME collar cancel that collar on their exact
overlap. The transition is the boundary chart change times the unchanged
signed normal. No smoothness of an arbitrary seam map is assumed. -/
theorem sharedSeamTransition_smooth {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (P : OpenPartialHomeomorph Z (B × ℝ))
    (a b : OpenPartialHomeomorph B (Fin 3 → ℝ))
    (hab : ContDiffOn ℝ ∞ (fun u => b (a.symm u)) (a.target ∩ a.symm ⁻¹' b.source)) :
    let A := a.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
    let B' := b.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
    let C := P.trans A
    let D := P.trans B'
    ContDiffOn ℝ ∞ (fun u => D (C.symm u)) (C.target ∩ C.symm ⁻¹' D.source) := by
  let A := a.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let B' := b.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let C := P.trans A
  let D := P.trans B'
  let S := C.target ∩ C.symm ⁻¹' D.source
  have hmap : MapsTo (fun u : (Fin 3 → ℝ) × ℝ => u.1) S (a.target ∩ a.symm ⁻¹' b.source) := by
    intro u hu
    have hpt : A.symm u ∈ P.target := hu.1.2
    have hB : P (P.symm (A.symm u)) ∈ B'.source := hu.2.2
    rw [P.right_inv hpt] at hB
    exact ⟨hu.1.1.1,hB.1⟩
  have hrep : ∀ u ∈ S, D (C.symm u) = (b (a.symm u.1),u.2) := by
    intro u hu
    have hpt : A.symm u ∈ P.target := hu.1.2
    change B' (P (P.symm (A.symm u))) = _
    rw [P.right_inv hpt]
    rfl
  have hc : ContDiffOn ℝ ∞ (fun u : (Fin 3 → ℝ) × ℝ => b (a.symm u.1)) S :=
    hab.comp contDiff_fst.contDiffOn hmap
  have hprod : ContDiffOn ℝ ∞ (fun u : (Fin 3 → ℝ) × ℝ => (b (a.symm u.1),u.2)) S :=
    hc.prodMk contDiff_snd.contDiffOn
  exact hprod.congr hrep

#print axioms sharedSeamTransition_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
