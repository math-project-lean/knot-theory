import KnotHolonomy.Dots.Development.SingularAnalysis.NativeDiagonalCutoff
import KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoffDifferential
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeScalarDifferential

/-! Actual native scalar differential and cone-cometric energy of the global
cutoff. Every inverse-tube derivative stays on the genuine punctured tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open ReferenceConnection SphereIntegration

/-- The target is a real covector, so the germ equality includes the canonical tangent conversion. -/
theorem scalar_mvfderiv_germ (K : Representative) {f g : Complement K → ℝ} {p : Complement K}
    (h : f =ᶠ[𝓝 p] g) : mvfderiv (𝓡 3) f p = mvfderiv (𝓡 3) g p := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

/-- Source normal-plane scalar differential, with zero longitudinal component. -/
theorem sourcePlaneCutoff_mvfderiv {L : ℝ} (hL : 0 < L) (x : Source) :
    mvfderiv sourceModel (fun y : Source => planeCutoff L y.2) x =
      (fderiv ℝ (planeCutoff L) x.2).comp (ContinuousLinearMap.snd ℝ _ _) := by
  have hs : MDifferentiableAt sourceModel 𝓘(ℝ, E2) (fun y : Source => y.2) x := mdifferentiableAt_snd
  have he := mvfderiv_comp x
    (((planeCutoff_contDiff hL).contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x.2))
    hs
  rw [mvfderiv_eq_fderiv, mfderiv_snd] at he
  exact he

/-- Actual true-speed source inverse metric for the normal scalar; no unit-speed assumption. -/
theorem sourcePlaneCutoff_cometric (K : Representative) {L : ℝ} (hL : 0 < L)
    (nu : ℝ) (x : Source) :
    tubeProductConeCometric K nu x
      (mvfderiv sourceModel (fun y : Source => planeCutoff L y.2) x)
      (mvfderiv sourceModel (fun y : Source => planeCutoff L y.2) x) = cutoffSlope L ‖x.2‖ ^ 2 := by
  rw [sourcePlaneCutoff_mvfderiv hL]
  change (fderiv ℝ (planeCutoff L) x.2) 0 * (fderiv ℝ (planeCutoff L) x.2) 0 /
    tubeLongitudinalSpeed K x.1 ^ 2 + NormalCone.cometric nu x.2
      (fderiv ℝ (planeCutoff L) x.2) (fderiv ℝ (planeCutoff L) x.2) = _
  rw [map_zero, zero_mul, zero_div, zero_add]
  exact planeCutoff_cometric hL nu x.2

/-- Exact native scalar energy in the true inner cone region. -/
theorem nativeCutoff_cometric_inner (K : Representative) {L nu : ℝ} (hL : 0 < L)
    (hnu : nu ≠ 0) (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) :
    patchedConeCometric K nu z₀ p (mvfderiv (𝓡 3) (nativeCutoff K L) p)
      (mvfderiv (𝓡 3) (nativeCutoff K L) p) = cutoffSlope L ‖(tubeInverse K p).2‖ ^ 2 := by
  rw [scalar_mvfderiv_germ K (nativeCutoff_tube_germ K L hp)]
  have hd : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ)
      (fun y : Source => planeCutoff L y.2) (tubeInverse K p) :=
    (((planeCutoff_contDiff hL).contMDiff.comp contMDiff_snd).mdifferentiable (by simp)).mdifferentiableAt
  change patchedConeCometric K nu z₀ p
    (mvfderiv (𝓡 3) (nativeTubeScalar K (fun y : Source => planeCutoff L y.2)) p)
    (mvfderiv (𝓡 3) (nativeTubeScalar K (fun y : Source => planeCutoff L y.2)) p) = _
  rw [patchedConeCometric_tubeScalar K hnu z₀ hp hr hd hd, sourcePlaneCutoff_cometric K hL]

/-- The plateau is a genuine constant germ whenever the normal radius is strictly above its threshold. -/
theorem nativeCutoff_one_germ (K : Representative) {L : ℝ} (hL : 0 < L)
    {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : Real.exp (-L) < ‖(tubeInverse K p).2‖) :
    nativeCutoff K L =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := by
  have hc : ContinuousAt (fun q : Complement K => ‖(tubeInverse K q).2‖) p :=
    (tubeInverse_contMDiffAt K hp).continuousAt.snd.norm
  filter_upwards [(puncturedTube_isOpen K).mem_nhds hp, hc.eventually (Ioi_mem_nhds hr)] with q hq hqr
  rw [nativeCutoff_eq_tube K L hq]
  exact planeCutoff_eq_one hL _ hqr.le

/-- Zero native differential outside a larger tube, proved from actual constant neighborhoods. -/
theorem nativeCutoff_mvfderiv_zero_outside (K : Representative) {L R : ℝ} (hL : 0 < L)
    (houter : Real.exp (-L) ≤ outerRadius K) (hR : R ≤ tubeRadius K)
    (hLR : Real.exp (-L) < R) {p : Complement K} (hp : p ∉ complementTubeBall K R) :
    mvfderiv (𝓡 3) (nativeCutoff K L) p = 0 := by
  have he : nativeCutoff K L =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := by
    by_cases ht : p ∈ puncturedTube K
    · apply nativeCutoff_one_germ K hL ht
      have hr : R ≤ ‖(tubeInverse K p).2‖ := by
        by_contra h
        exact hp ((mem_complementTubeBall_iff K hR p).mpr ⟨ht, lt_of_not_ge h⟩)
      exact hLR.trans_le hr
    · have hc : p ∉ cutoffRegion K := fun h => ht (cutoffRegion_subset_puncturedTube K h)
      filter_upwards [(cutoffRegion_isClosed K).isOpen_compl.mem_nhds hc] with q hq
      exact nativeCutoff_eq_one_outside K hL houter hq
  rw [scalar_mvfderiv_germ K he, mvfderiv_const]

end KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
