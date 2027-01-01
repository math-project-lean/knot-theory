/-
The three proof bodies below adapt the corresponding inversion arguments from
Mathlib/Analysis/Calculus/ContDiff/Operations.lean, mathlib4 commit
c55e6e786f49471c72fbddbec5415808896aec1e.
Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel, Floris van Doorn.
Released under the Apache 2.0 license; the original source and LICENSE are preserved.
This is a separate, narrowly checked supplier, not an unchanged build of that file.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceSmoothLinearInverse

universe u uE uF uR
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {n : WithTop ℕ∞}

theorem ringInverse_contDiffAt {R : Type uR} [NormedRing R] [NormedAlgebra 𝕜 R]
    [HasSummableGeomSeries R] (x : Rˣ) :
    ContDiffAt 𝕜 n Ring.inverse (x : R) := by
  have h := AnalyticOnNhd.contDiffOn (analyticOnNhd_inverse (𝕜 := 𝕜) (A := R)) (n := n)
    Units.isOpen.uniqueDiffOn x x.isUnit
  exact h.contDiffAt (Units.isOpen.mem_nhds x.isUnit)

theorem linearInverse_contDiffAt [CompleteSpace E] (e : E ≃L[𝕜] F) :
    ContDiffAt 𝕜 n ContinuousLinearMap.inverse (e : E →L[𝕜] F) := by
  nontriviality E
  let O₁ : (E →L[𝕜] E) → F →L[𝕜] E := fun f => f.comp (e.symm : F →L[𝕜] E)
  let O₂ : (E →L[𝕜] F) → E →L[𝕜] E := fun f => (e.symm : F →L[𝕜] E).comp f
  have he : ContinuousLinearMap.inverse=O₁ ∘ Ring.inverse ∘ O₂ :=
    funext (ContinuousLinearMap.inverse_eq_ringInverse e)
  rw [he]
  have h₁ : ContDiff 𝕜 n O₁ := contDiff_id.clm_comp contDiff_const
  have h₂ : ContDiff 𝕜 n O₂ := contDiff_const.clm_comp contDiff_id
  refine h₁.contDiffAt.comp _ (ContDiffAt.comp _ ?_ h₂.contDiffAt)
  convert! ringInverse_contDiffAt (𝕜 := 𝕜) (1 : (E →L[𝕜] E)ˣ)
  simp [O₂,ContinuousLinearMap.one_def]

theorem invertibleLinearInverse_contDiffAt [CompleteSpace E] {L : E →L[𝕜] F}
    (hL : L.IsInvertible) : ContDiffAt 𝕜 n ContinuousLinearMap.inverse L := by
  obtain ⟨e,rfl⟩ := hL
  exact linearInverse_contDiffAt e

#print axioms ringInverse_contDiffAt
#print axioms linearInverse_contDiffAt
#print axioms invertibleLinearInverse_contDiffAt
end KnotHolonomy.ContractRevision20261109.SourceSmoothLinearInverse
