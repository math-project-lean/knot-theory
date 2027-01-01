import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedExteriorDerivative
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
abbrev CAM (k : ℕ) := E4 [⋀^Fin k]→L[ℝ] ℂ

def postmapAltCLM (L : ℂ →L[ℝ] ℂ) (k : ℕ) : CAM k →L[ℝ] CAM k := by
  let f : CAM k →ₗ[ℝ] CAM k :=
    { toFun := L.compContinuousAlternatingMap
      map_add' := fun A B => by ext v; exact L.map_add (A v) (B v)
      map_smul' := fun c A => by ext v; exact L.map_smul c (A v) }
  exact f.mkContinuous ‖L‖ (fun A => L.norm_compContinuousAlternatingMap_le A)

theorem postmapAltCLM_eval (L : ℂ →L[ℝ] ℂ) (k : ℕ)
    (A : CAM k) (v : Fin k → E4) :
    postmapAltCLM L k A v = L (A v) := rfl

theorem extDerivWithin_postmap
    (L : ℂ →L[ℝ] ℂ) (k : ℕ) (a : E4 → CAM k) (U : Set E4) (x : E4)
    (ha : DifferentiableWithinAt ℝ a U x) (hU : UniqueDiffWithinAt ℝ U x) :
    extDerivWithin (postmapAltCLM L k ∘ a) U x =
      postmapAltCLM L (k+1) (extDerivWithin a U x) := by
  have hpa : DifferentiableWithinAt ℝ (postmapAltCLM L k ∘ a) U x :=
    (postmapAltCLM L k).differentiableAt.comp_differentiableWithinAt x ha
  ext v
  rw [extDerivWithin_apply hpa hU,postmapAltCLM_eval,extDerivWithin_apply ha hU,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let A : E4 → ℂ := fun z => a z (i.removeNth v)
  have hA : DifferentiableWithinAt ℝ A U x :=
    (ContinuousAlternatingMap.apply ℝ E4 ℂ (i.removeNth v)).differentiableAt.comp_differentiableWithinAt x ha
  have hLD : fderivWithin ℝ (L ∘ A) U x = L.comp (fderivWithin ℝ A U x) :=
    (L.hasFDerivAt.comp_hasFDerivWithinAt x hA.hasFDerivWithinAt).fderivWithin hU
  change (-1 : ℤ) ^ (i : ℕ) • (fderivWithin ℝ (L ∘ A) U x (v i)) =
    L ((-1 : ℤ) ^ (i : ℕ) • fderivWithin ℝ A U x (v i))
  rw [hLD,map_zsmul]
  rfl

#print axioms extDerivWithin_postmap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
