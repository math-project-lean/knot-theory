import LocalPair
import NaturalLine

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Knot036.Tail

open Set
open Knot036.Chart
open scoped ContDiff Matrix RealInnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem gradient_lift (f : Plane → W) (hf : ContDiff ℝ ∞ f) :
    ∃ s : Plane → NativeOrdered 4 1 W, ContDiff ℝ ∞ s ∧ tsupport s ⊆ tsupport f ∧
      (∀ z v, s z ![v] = fderiv ℝ f z v) ∧
      (∀ z u v, fderiv ℝ s z u ![v] = fderiv ℝ s z v ![u]) := by
  let e := continuousMultilinearCurryFin1 ℝ Plane W
  let s : Plane → NativeOrdered 4 1 W := fun z => e.symm (fderiv ℝ f z)
  let P : NativeOrdered 4 1 W →L[ℝ] Plane →L[ℝ] W := Knot036.Cutoff.asLine
  have hs : ContDiff ℝ ∞ s := e.symm.contDiff.comp (hf.fderiv_right (by simp))
  have hSupport : tsupport s ⊆ tsupport (fderiv ℝ f) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    exact subset_tsupport _ (fun hZero => hz (by simp [s, hZero]))
  have hRead : (fun z => P (s z)) = fderiv ℝ f := by
    funext z
    exact e.apply_symm_apply (fderiv ℝ f z)
  refine ⟨s, hs, hSupport.trans (tsupport_fderiv_subset ℝ), ?_, ?_⟩
  · intro z v
    calc
      _ = P (s z) v := (Knot036.Cutoff.asLine_apply _ _).symm
      _ = _ := congrArg (fun G : Plane →L[ℝ] W => G v) (congrFun hRead z)
  · intro z u v
    have hDiff : fderiv ℝ (fderiv ℝ f) z = P.comp (fderiv ℝ s z) := by
      rw [← hRead]
      exact (P.hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt).fderiv
    have hSlot (d w : Plane) :
        fderiv ℝ s z d ![w] = fderiv ℝ (fderiv ℝ f) z d w := by
      calc
        _ = P (fderiv ℝ s z d) w := (Knot036.Cutoff.asLine_apply _ _).symm
        _ = _ := congrArg (fun G : Plane →L[ℝ] Plane →L[ℝ] W => G d w) hDiff.symm
    rw [hSlot u v, hSlot v u]
    exact hf.contDiffAt.isSymmSndFDerivAt (by simp) u v

theorem gradient_pair_read [CompleteSpace W] (L : W →L[ℝ] ℂ) (b : Plane → W)
    (z : Plane) (hb : DifferentiableAt ℝ b z) (f : Plane → ℂ) (hf : DifferentiableAt ℝ f z)
    (v : Plane) :
    inner ℝ (fderiv ℝ (L.adjoint ∘ f) z v) (fderiv ℝ b z v) =
      inner ℝ (fderiv ℝ f z v) (fderiv ℝ (L ∘ b) z v) := by
  have hLeft : fderiv ℝ (L.adjoint ∘ f) z = L.adjoint.comp (fderiv ℝ f z) :=
    (L.adjoint.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hRight : fderiv ℝ (L ∘ b) z = L.comp (fderiv ℝ b z) :=
    (L.hasFDerivAt.comp z hb.hasFDerivAt).fderiv
  rw [hLeft, hRight]
  exact L.adjoint_inner_left (fderiv ℝ b z v) (fderiv ℝ f z v)

#print axioms gradient_lift
#print axioms gradient_pair_read

end Knot036.Tail
end
