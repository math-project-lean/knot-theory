import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A genuine local inverse for a smooth finite dimensional coordinate map.
The derivative hypothesis is ordinary injectivity, which the actual product
metric supplies. The inverse and its smoothness are constructed by the fixed
inverse function theorem, without a new inverse-map input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace P053.SmoothLocalInverse
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  (U : Set E) (hU : IsOpen U) (F : E → E)
  (hF : ContDiffOn ℝ ∞ F U)
  (hD : ∀ z, z ∈ U → Function.Injective (fderiv ℝ F z))

def derivativeEquiv (z : E) (hz : z ∈ U) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap
    ⟨hD z hz, (LinearMap.injective_iff_surjective).mp (hD z hz)⟩).toContinuousLinearEquiv

theorem derivativeEquiv_eq (z : E) (hz : z ∈ U) :
    (derivativeEquiv U F hD z hz).toContinuousLinearMap = fderiv ℝ F z := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

def localMap (z : E) (hz : z ∈ U) : OpenPartialHomeomorph E E :=
  ((hF.contDiffAt (hU.mem_nhds hz)).toOpenPartialHomeomorph F
    (show HasFDerivAt F (derivativeEquiv U F hD z hz).toContinuousLinearMap z from by
      rw [derivativeEquiv_eq]
      exact ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt)
    (by simp)).restrOpen U hU

theorem localMap_apply (z : E) (hz : z ∈ U) (y : E) :
    localMap U hU F hF hD z hz y = F y := rfl

theorem localMap_center (z : E) (hz : z ∈ U) :
    z ∈ (localMap U hU F hF hD z hz).source := by
  constructor
  · exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  · exact hz

theorem localMap_source (z : E) (hz : z ∈ U) :
    (localMap U hU F hF hD z hz).source ⊆ U := fun _ hy => hy.2

theorem localMap_smooth (z : E) (hz : z ∈ U) :
    ContDiffOn ℝ ∞ (localMap U hU F hF hD z hz)
      (localMap U hU F hF hD z hz).source :=
  hF.mono (localMap_source U hU F hF hD z hz)

theorem localMap_inverse_smooth (z : E) (hz : z ∈ U) :
    ContDiffOn ℝ ∞ (localMap U hU F hF hD z hz).symm
      (localMap U hU F hF hD z hz).target := by
  let e := localMap U hU F hF hD z hz
  intro y hy
  have hx := localMap_source U hU F hF hD z hz (e.map_target hy)
  have hs := hF.contDiffAt (hU.mem_nhds hx)
  exact (e.contDiffAt_symm hy
    (show HasFDerivAt e (derivativeEquiv U F hD (e.symm y) hx).toContinuousLinearMap
        (e.symm y) from by
      rw [derivativeEquiv_eq]
      exact (hs.differentiableAt (by simp)).hasFDerivAt)
    hs).contDiffWithinAt

def diffeomorph (z : E) (hz : z ∈ U) : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞ where
  toPartialEquiv := (localMap U hU F hF hD z hz).toPartialEquiv
  open_source := (localMap U hU F hF hD z hz).open_source
  open_target := (localMap U hU F hF hD z hz).open_target
  contMDiffOn_toFun := (localMap_smooth U hU F hF hD z hz).contMDiffOn
  contMDiffOn_invFun := (localMap_inverse_smooth U hU F hF hD z hz).contMDiffOn

theorem diffeomorph_apply (z : E) (hz : z ∈ U) (y : E) :
    diffeomorph U hU F hF hD z hz y = F y := rfl

theorem diffeomorph_center (z : E) (hz : z ∈ U) :
    z ∈ (diffeomorph U hU F hF hD z hz).source :=
  localMap_center U hU F hF hD z hz

theorem diffeomorph_source (z : E) (hz : z ∈ U) :
    (diffeomorph U hU F hF hD z hz).source ⊆ U :=
  localMap_source U hU F hF hD z hz

theorem diffeomorph_target (z : E) (hz : z ∈ U) (V : Set E)
    (hFV : MapsTo F U V) : (diffeomorph U hU F hF hD z hz).target ⊆ V := by
  intro y hy
  let e := diffeomorph U hU F hF hD z hz
  have hx : e.symm y ∈ U := diffeomorph_source U hU F hF hD z hz (e.map_target hy)
  have hf : F (e.symm y) ∈ V := hFV hx
  have he : F (e.symm y) = y := e.right_inv hy
  exact he ▸ hf

#print axioms localMap_inverse_smooth
#print axioms diffeomorph
#print axioms diffeomorph_center
#print axioms diffeomorph_target
end P053.SmoothLocalInverse
