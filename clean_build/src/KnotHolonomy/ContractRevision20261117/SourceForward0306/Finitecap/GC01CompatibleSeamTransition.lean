import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SharedSeamTransition
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Two seam representatives agreeing on the first source cancel on their exact
overlap. The transition is the boundary chart change times the unchanged
signed normal. No smoothness of an arbitrary seam map is assumed. -/
theorem compatibleSeamTransition_smooth {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (P Q : OpenPartialHomeomorph Z (B × ℝ))
    (hQP : Set.EqOn Q P P.source)
    (a b : OpenPartialHomeomorph B (Fin 3 → ℝ))
    (hab : ContDiffOn ℝ ∞ (fun u => b (a.symm u)) (a.target ∩ a.symm ⁻¹' b.source)) :
    let A := a.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
    let B' := b.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
    let C := P.trans A
    let D := Q.trans B'
    ContDiffOn ℝ ∞ (fun u => D (C.symm u)) (C.target ∩ C.symm ⁻¹' D.source) := by
  let A := a.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let B' := b.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let C := P.trans A
  let D := Q.trans B'
  let S := C.target ∩ C.symm ⁻¹' D.source
  have hmap : MapsTo (fun u : (Fin 3 → ℝ) × ℝ => u.1) S (a.target ∩ a.symm ⁻¹' b.source) := by
    intro u hu
    have hpt : A.symm u ∈ P.target := hu.1.2
    have hcancel : Q (P.symm (A.symm u)) = A.symm u :=
      (hQP (P.map_target hpt)).trans (P.right_inv hpt)
    have hB : Q (P.symm (A.symm u)) ∈ B'.source := hu.2.2
    rw [hcancel] at hB
    exact ⟨hu.1.1.1,hB.1⟩
  have hrep : ∀ u ∈ S, D (C.symm u) = (b (a.symm u.1),u.2) := by
    intro u hu
    have hpt : A.symm u ∈ P.target := hu.1.2
    have hcancel : Q (P.symm (A.symm u)) = A.symm u :=
      (hQP (P.map_target hpt)).trans (P.right_inv hpt)
    change B' (Q (P.symm (A.symm u))) = _
    rw [hcancel]
    rfl
  have hc : ContDiffOn ℝ ∞ (fun u : (Fin 3 → ℝ) × ℝ => b (a.symm u.1)) S :=
    hab.comp contDiff_fst.contDiffOn hmap
  have hprod : ContDiffOn ℝ ∞ (fun u : (Fin 3 → ℝ) × ℝ => (b (a.symm u.1),u.2)) S :=
    hc.prodMk contDiff_snd.contDiffOn
  exact hprod.congr hrep

#print axioms compatibleSeamTransition_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
