import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ZeroCartan
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07WithinIntegralSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11LinearPullbackNaturality
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Banach
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open ContinuousAlternatingMap
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]


theorem prismK_within_signed_zero {S : Set X} (hD : UniqueDiffOn ℝ S)
    (A : X × ℝ → TimeForms (X := X) 0)
    (hA : ContDiffOn ℝ ∞ A (subSlab S)) {x : X} (hx : x ∈ S) :
    prismK 0 (extDerivWithin A (subSlab S)) x =
      restrictTime 0 (A (x,1)) - restrictTime 0 (A (x,0)) := by
  let D := fun t : ℝ => fderivWithin ℝ A (subSlab S) (x,t)
  have hprod : UniqueDiffOn ℝ (subSlab S) := hD.prod uniqueDiffOn_univ
  have hDt (t : ℝ) : HasFDerivWithinAt A (D t) (subSlab S) (x,t) :=
    (hA.differentiableOn (by simp) (x,t) ⟨hx,mem_univ _⟩).hasFDerivWithinAt
  have hD' : Continuous D := continuousOn_univ.mp
    ((hA.fderivWithin hprod (m := ∞) (by simp)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hx,mem_univ _⟩))
  let g := fun t : ℝ => restrictTime 0 (A (x,t))
  have hg (t : ℝ) : HasDerivAt g (restrictTime 0 (D t (0,1))) t := by
    have ht : HasDerivAt (fun t : ℝ => (x,t)) (0,1) t := by
      simpa using ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt
    have hG := (restrictTime (X := X) 0).hasFDerivAt.comp_hasFDerivWithinAt (x,t) (hDt t)
    have hp : ∀ᶠ s : ℝ in 𝓝 t, (x,s) ∈ subSlab S :=
      Filter.Eventually.of_forall (fun s => ⟨hx,mem_univ s⟩)
    simpa [g, Function.comp_def] using (hG.comp_hasFDerivAt t ht.hasFDerivAt hp).hasDerivAt
  have hint : Continuous (fun t : ℝ => restrictTime 0 (D t (0,1))) :=
    (restrictTime 0).continuous.comp (hD'.clm_apply continuous_const)
  calc
    _ = ∫ t in (0:ℝ)..1, restrictTime 0 (D t (0,1)) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact contractTime_zero_alt (D t)
    _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hint.intervalIntegrable 0 1)

#print axioms prismK_within_signed_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
