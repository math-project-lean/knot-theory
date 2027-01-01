import BasicShell036
import Band036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry
open SC01 Manifold
open scoped Manifold

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ, Plane)
local notation "rm" => 𝓘(ℝ, ℝ)

variable [IsManifold eu ∞ M] {ι : Type v}
variable (C : ι → Patch M) (R : ι → Plane → Frame4)

/-- Radial shells give smooth compactly supported bands when the radius has
compact sublevel sets and its smooth branch has squared gradient at most one. -/
theorem radial_band (r H : M → ℝ) (hr : Continuous r)
    (hk : ∀ t : ℝ, IsCompact {p | r p ≤ t}) (hs : ContMDiff eu rm ∞ H)
    (he : ∀ p, 0 < r p → r p = H p)
    (hg : ∀ i z, z ∈ (C i).target → 0 < r ((C i).symm z) →
      (∑ j, (gradient C R H i z j) ^ 2) ≤ 1) :
    has_bands C R r := by
  obtain ⟨B, hB, hBounds⟩ := shell_bound
  refine ⟨B, hB, fun t l ht hl ↦ ?_⟩
  let f : M → ℝ := shell t l ∘ r
  have hBelow (p : M) (hp : r p < t) : f =ᶠ[𝓝 p] (fun _ ↦ 1) := by
    filter_upwards [(isOpen_lt hr continuous_const).mem_nhds hp] with q hq
    exact ((hBounds t l (r q) hl).1 (show r q < t from hq).le).1
  have hAbove (p : M) (hp : 0 < r p) : f =ᶠ[𝓝 p] (shell t l ∘ H) := by
    filter_upwards [(isOpen_lt continuous_const hr).mem_nhds hp] with q hq
    exact congrArg (shell t l) (he q hq)
  have hComp : ContMDiff eu rm ∞ (shell t l ∘ H) :=
    (shell_smooth t l).contMDiff.comp hs
  have hf : ContMDiff eu rm ∞ f := by
    apply contMDiffOn_univ.mp
    intro p _
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hp : r p < t
    · exact contMDiffAt_const.congr_of_eventuallyEq (hBelow p hp)
    · have hPos : 0 < r p := by linarith only [ht, le_of_not_gt hp]
      exact (hComp.contMDiffAt (x := p)).congr_of_eventuallyEq (hAbove p hPos)
  have hCompact : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    apply (hk (t + l)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_le hr continuous_const)
    intro p hp
    by_contra h
    have hOutside : t + l ≤ r p := (lt_of_not_ge h).le
    exact hp ((hBounds t l (r p) hl).2.1 hOutside).1
  refine ⟨f, hf, hCompact, ?_⟩
  intro i z hz
  let p := (C i).symm z
  let d := deriv (shell t l) (r p)
  have hShell := hBounds t l (r p) hl
  have hChart : ContinuousAt (C i).symm z :=
    (C i).symm.contMDiffOn.continuousOn.continuousAt ((C i).open_target.mem_nhds hz)
  have hGradient : (d = 0 → gradient C R f i z = 0) ∧
      (∑ j, (gradient C R f i z j) ^ 2) ≤ B / l ^ 2 := by
    by_cases hp : 0 < r p
    · let g : Plane → ℝ := H ∘ (C i).symm
      have hgSmooth : ContDiffOn ℝ ∞ g (C i).target :=
        (hs.comp_contMDiffOn (C i).symm.contMDiffOn).contDiffOn
      have hgDiff : DifferentiableAt ℝ g z :=
        (hgSmooth.contDiffAt ((C i).open_target.mem_nhds hz)).differentiableAt (by simp)
      have hGerm : f ∘ (C i).symm =ᶠ[𝓝 z] (shell t l ∘ g) :=
        (hAbove p hp).comp_tendsto hChart
      have hAt : g z = r p := (he p hp).symm
      have hDerivative :
          fderiv ℝ (f ∘ (C i).symm) z =
            (fderiv ℝ (shell t l) (r p)).comp (fderiv ℝ g z) := by
        calc
          _ = fderiv ℝ (shell t l ∘ g) z := hGerm.fderiv_eq
          _ = (fderiv ℝ (shell t l) (g z)).comp (fderiv ℝ g z) :=
            fderiv_comp z ((shell_smooth t l).differentiable (by simp) (g z)) hgDiff
          _ = _ := by rw [hAt]
      have hRead (w : ℝ) : fderiv ℝ (shell t l) (r p) w = d * w := by
        calc
          _ = fderiv ℝ (shell t l) (r p) (w • (1 : ℝ)) := by simp
          _ = _ := by
            rw [map_smul, smul_eq_mul]
            exact mul_comm w d
      have hComponent (j : Fin 4) : gradient C R f i z j = d * gradient C R H i z j := by
        unfold gradient
        rw [hDerivative, ContinuousLinearMap.comp_apply]
        exact hRead _
      constructor
      · intro hd
        funext j
        simp only [hComponent, hd, zero_mul, Pi.zero_apply]
      · calc
          (∑ j, (gradient C R f i z j) ^ 2) =
              d ^ 2 * ∑ j, (gradient C R H i z j) ^ 2 := by
            simp only [hComponent, mul_pow, Finset.mul_sum]
          _ ≤ d ^ 2 * 1 := mul_le_mul_of_nonneg_left (hg i z hz hp) (sq_nonneg d)
          _ ≤ B / l ^ 2 := by simpa only [mul_one] using hShell.2.2
    · have hpSmall : r p < t := by linarith only [ht, le_of_not_gt hp]
      have hGerm : f ∘ (C i).symm =ᶠ[𝓝 z] (fun _ ↦ 1) :=
        (hBelow p hpSmall).comp_tendsto hChart
      have hZero : gradient C R f i z = 0 := by
        funext j
        unfold gradient
        rw [hGerm.fderiv_eq]
        simp
      exact ⟨fun _ ↦ hZero, by simpa [hZero] using div_nonneg hB (sq_nonneg l)⟩
  exact ⟨shell_nonneg t l (r p),
    fun h ↦ ⟨(hShell.1 h).1, hGradient.1 (hShell.1 h).2⟩,
    fun h ↦ ⟨(hShell.2.1 h).1, hGradient.1 (hShell.2.1 h).2⟩, hGradient.2⟩

#print axioms radial_band

end Knot036.Tail
end
