import LocalPair
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1250000

open Filter Topology
open scoped BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

section Ordered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tensorColour {d q : ℕ} (L : E →L[ℝ] E) :
    NativeOrdered d q E →L[ℝ] NativeOrdered d q E :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q => NativeE d) E E L

theorem tensorColour_apply {d q : ℕ} (L : E →L[ℝ] E) (T : NativeOrdered d q E)
    (v : Fin q → NativeE d) : tensorColour L T v = L (T v) := rfl

theorem derivative_colour (L : E →L[ℝ] E) (f g : Plane → NativeOrdered 4 1 E)
    (z : Plane) (hf : DifferentiableAt ℝ f z)
    (he : ∀ᶠ x in 𝓝 z, g x = tensorColour L (f x)) :
    orderedDerivativeTensor g z = tensorColour L (orderedDerivativeTensor f z) := by
  let F : NativeOrdered 4 1 E →L[ℝ] NativeOrdered 4 1 E := tensorColour L
  have hF : HasFDerivAt (fun x => F (f x)) (F.comp (fderiv ℝ f z)) z :=
    F.hasFDerivAt.comp z hf.hasFDerivAt
  have heq : g =ᶠ[𝓝 z] (fun x => F (f x)) := he
  have hg : fderiv ℝ g z = F.comp (fderiv ℝ f z) :=
    (heq.fderiv_eq (𝕜 := ℝ)).trans hF.fderiv
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [orderedDerivativeTensor_apply, hg, ContinuousLinearMap.comp_apply, F, tensorColour_apply]

end Ordered

theorem tangent_colour {M : Type*} [TopologicalSpace M] {A : NativeAtlasData M} [T2Space M]
    {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (C : LocalConnectionCoefficients A V) {q : ℕ} (i : A.Chart) (x : A.Model)
    (L : V i →L[ℝ] V i) (T : NativeOrdered A.dimension q (V i)) :
    tangentConnectionTensor C i x (tensorColour L T) =
      tensorColour L (tangentConnectionTensor C i x T) := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [tangentConnectionTensor_slotSum, tensorColour_apply, map_sum]

#print axioms tensorColour
#print axioms tensorColour_apply
#print axioms derivative_colour
#print axioms tangent_colour

end Knot036.Chart

end
