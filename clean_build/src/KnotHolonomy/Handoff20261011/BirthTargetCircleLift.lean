import KnotHolonomy.Handoff20261011.BirthTargetOpenInterval
import KnotHolonomy.Dots.Development.SmoothTorusDescent.LocalLift
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# A genuine smooth real phase on the whole target interval

The real lift is produced by the actual Circle exponential covering, with a
prescribed initial value. Its smoothness follows from the existing native
rotated-argument local section and local injectivity of that covering. No
global principal logarithm or arbitrary continuation is asserted to be smooth.
This is a circle phase lift; it does not assert the later CS/absolute-grade lift.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.SmoothTorusDescent

namespace KnotHolonomy.Handoff20261011

/-- Any continuous real lift of a native smooth Circle-valued map is smooth.
The proof compares it locally with the proved genuine smooth local section. -/
theorem continuousCircleLift_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → Circle) (hf : ContMDiff I (𝓡 1) ∞ f)
    (F : M → ℝ) (hF : Continuous F) (hproj : ∀ x, Circle.exp (F x) = f x) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ F := by
  intro a
  have hsec : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleLocalLift (F a)) (f a) := by
    rw [← hproj a]
    exact circleLocalLift_contMDiffAt (F a)
  have hlocal : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => circleLocalLift (F a) (f x)) a :=
    hsec.comp a (hf a)
  have hcenter : circleLocalLift (F a) (f a) = F a := by
    rw [← hproj a, circleLocalLift_center]
  obtain ⟨s, hs, has, hinj⟩ :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (F a)
  have hnearF : ∀ᶠ x in 𝓝 a, F x ∈ s :=
    hF.continuousAt.eventually (hs.mem_nhds has)
  have hnearL : ∀ᶠ x in 𝓝 a, circleLocalLift (F a) (f x) ∈ s :=
    hlocal.continuousAt.eventually (hs.mem_nhds (by
      change circleLocalLift (F a) (f a) ∈ s
      rw [hcenter]
      exact has))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hnearF, hnearL] with x hxF hxL
  exact hinj hxF hxL ((hproj x).trans (circleLocalLift_projects (F a) (f x)).symm)

/-- Actual contractibility of the full open interval, with its existing subtype
topology and the already proved zero point. -/
theorem fullBirthParameter_contractible (m : ℕ) (hm : 2 ≤ m) :
    ContractibleSpace (fullBirthParameterOpen m hm) := by
  exact (convex_Ioo (-fullBirthParameterRadius m hm)
    (birthTargetTerminalParameter m hm + fullBirthParameterRadius m hm)).contractibleSpace
      ⟨0, zero_mem_fullBirthParameterOpen m hm⟩

/-- A smooth real phase is produced on the entire full interval and retains
the specified honest initial real phase, rather than choosing it independently. -/
theorem exists_fullBirthParameter_smoothCircleLift (m : ℕ) (hm : 2 ≤ m)
    (f : fullBirthParameterOpen m hm → Circle)
    (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ f)
    (θ0 : ℝ) (h0 : Circle.exp θ0 = f ⟨0, zero_mem_fullBirthParameterOpen m hm⟩) :
    ∃ F : fullBirthParameterOpen m hm → ℝ,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F ∧
      F ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ = θ0 ∧
      ∀ x, Circle.exp (F x) = f x := by
  letI : ContractibleSpace (fullBirthParameterOpen m hm) := fullBirthParameter_contractible m hm
  letI : LocallyPathConnectedSpace (fullBirthParameterOpen m hm) :=
    (fullBirthParameterOpen m hm).isOpen.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hFproj⟩, huniq⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨f, hf.continuous⟩ ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ θ0 h0
  have hproj : ∀ x, Circle.exp (F x) = f x := fun x => congrFun hFproj x
  exact ⟨F, continuousCircleLift_contMDiff 𝓘(ℝ, ℝ) f hf F F.continuous hproj, hF0, hproj⟩

end KnotHolonomy.Handoff20261011
