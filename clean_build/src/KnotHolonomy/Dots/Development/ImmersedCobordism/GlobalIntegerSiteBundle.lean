import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineSmoothBundle
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineExteriorTrivialization
import KnotHolonomy.Dots.Development.ImmersedCobordism.ActualNormalClutchingDegree

/-! # Actual integer cocycle line bundles on the unchanged global blowup

The chart domains are finite intersections of the actual site-line domains.
The transition coefficient is the literal finite product of integer powers of
the existing unitary transition coefficients. Openness, coverage, unitarity,
cocycle and smoothness are proved before constructing the actual vector-bundle
core. The all-exterior chart contains both unchanged retained collars.

The complete gates below were elaborated before proof development. The
construction gives actual complex line bundles from integer data. It does not
define the class of all relative bundles to be this family, classify all
admissible reducibles, or define a variational energy to equal a desired value.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
variable {K : Representative}

abbrev GlobalIntegerSiteChartIndex (d : ImmersedDisk K) := ActualDoublePoint d → Option Bool

def globalIntegerSiteBaseSet (d : ImmersedDisk K) (i : GlobalIntegerSiteChartIndex d) :
    Set (GlobalBlowup d) := {q | ∀ y, q ∈ globalSiteLineBaseSet d y (i y)}

def globalIntegerSiteTransitionCoefficient (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ)
    (i j : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d) : ℂ :=
  ∏ y : ActualDoublePoint d, (globalSiteLineTransitionCoefficient d y (i y) (j y) q) ^ n y

#check (∀ (d : ImmersedDisk K) (i : GlobalIntegerSiteChartIndex d),
  IsOpen (globalIntegerSiteBaseSet d i))

#check (∀ (d : ImmersedDisk K) (q : GlobalBlowup d),
  ∃ i : GlobalIntegerSiteChartIndex d, q ∈ globalIntegerSiteBaseSet d i)

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ)
  (i j : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d),
  q ∈ globalIntegerSiteBaseSet d i → q ∈ globalIntegerSiteBaseSet d j →
  Complex.normSq (globalIntegerSiteTransitionCoefficient d n i j q) = 1)

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ)
  (i : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d),
  q ∈ globalIntegerSiteBaseSet d i → globalIntegerSiteTransitionCoefficient d n i i q = 1)

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ)
  (i j k : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d),
  q ∈ globalIntegerSiteBaseSet d i → q ∈ globalIntegerSiteBaseSet d j →
  q ∈ globalIntegerSiteBaseSet d k →
  globalIntegerSiteTransitionCoefficient d n j k q * globalIntegerSiteTransitionCoefficient d n i j q =
    globalIntegerSiteTransitionCoefficient d n i k q)

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ)
  (i j : GlobalIntegerSiteChartIndex d),
  ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ (globalIntegerSiteTransitionCoefficient d n i j)
    (globalIntegerSiteBaseSet d i ∩ globalIntegerSiteBaseSet d j))

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ),
  ∃ core : VectorBundleCore ℂ (GlobalBlowup d) ℂ (GlobalIntegerSiteChartIndex d),
    core.baseSet = globalIntegerSiteBaseSet d ∧
    core.coordChange = fun i j q =>
      globalIntegerSiteTransitionCoefficient d n i j q • ContinuousLinearMap.id ℂ ℂ)

#check (∀ (d : ImmersedDisk K) (p : UnitS3 × CollarTime (globalCollarWidth d)),
  globalOuterCollar d p ∈ globalIntegerSiteBaseSet d (fun _ => none))

#check (∀ (d : ImmersedDisk K) (p : UnitS3 × CollarTime (globalCollarWidth d)),
  globalInnerCollar d p ∈ globalIntegerSiteBaseSet d (fun _ => none))

/-- Each product chart is an actual open subset of the unchanged blowup. -/
theorem globalIntegerSiteBaseSet_isOpen (d : ImmersedDisk K) (i : GlobalIntegerSiteChartIndex d) :
    IsOpen (globalIntegerSiteBaseSet d i) := by
  unfold globalIntegerSiteBaseSet
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun y => globalSiteLineBaseSet_isOpen d y (i y)

/-- Actual coverage follows by choosing one existing site chart for each finite site. -/
theorem globalIntegerSiteBaseSet_cover (d : ImmersedDisk K) (q : GlobalBlowup d) :
    ∃ i : GlobalIntegerSiteChartIndex d, q ∈ globalIntegerSiteBaseSet d i := by
  refine ⟨fun y => Classical.choose (globalSiteLineBaseSet_cover d y q), ?_⟩
  intro y
  exact Classical.choose_spec (globalSiteLineBaseSet_cover d y q)

/-- Every actual overlap transition is unitary, including negative integer powers. -/
theorem globalIntegerSiteTransitionCoefficient_normSq (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (i j : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d)
    (hi : q ∈ globalIntegerSiteBaseSet d i) (hj : q ∈ globalIntegerSiteBaseSet d j) :
    Complex.normSq (globalIntegerSiteTransitionCoefficient d n i j q) = 1 := by
  rw [globalIntegerSiteTransitionCoefficient, map_prod]
  apply Finset.prod_eq_one
  intro y _
  rw [map_zpow₀, globalSiteLineTransitionCoefficient_normSq d y (i y) (j y) q (hi y) (hj y)]
  simp

/-- The actual self-transition is the identity on its stated domain. -/
theorem globalIntegerSiteTransitionCoefficient_self (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (i : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d)
    (hi : q ∈ globalIntegerSiteBaseSet d i) :
    globalIntegerSiteTransitionCoefficient d n i i q = 1 := by
  unfold globalIntegerSiteTransitionCoefficient
  apply Finset.prod_eq_one
  intro y _
  rw [globalSiteLineTransitionCoefficient_self d y (i y) q (hi y)]
  simp

/-- The precise source-to-target coordinate cocycle is preserved by the integer products. -/
theorem globalIntegerSiteTransitionCoefficient_comp (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (i j k : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d)
    (hi : q ∈ globalIntegerSiteBaseSet d i) (hj : q ∈ globalIntegerSiteBaseSet d j)
    (hk : q ∈ globalIntegerSiteBaseSet d k) :
    globalIntegerSiteTransitionCoefficient d n j k q * globalIntegerSiteTransitionCoefficient d n i j q =
      globalIntegerSiteTransitionCoefficient d n i k q := by
  unfold globalIntegerSiteTransitionCoefficient
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro y _
  rw [← mul_zpow,
    globalSiteLineTransitionCoefficient_comp d y (i y) (j y) (k y) q (hi y) (hj y) (hk y)]

/-- Smoothness follows from the literal unitary factors, with no inverse taken at zero. -/
theorem globalIntegerSiteTransitionCoefficient_smoothOn (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (i j : GlobalIntegerSiteChartIndex d) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ (globalIntegerSiteTransitionCoefficient d n i j)
      (globalIntegerSiteBaseSet d i ∩ globalIntegerSiteBaseSet d j) := by
  letI : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨fun _ hz => (contDiffAt_inv ℝ hz).contMDiffAt⟩
  intro q hq
  unfold globalIntegerSiteTransitionCoefficient
  apply ContMDiffWithinAt.prod
  intro y _
  have hg : ContMDiffWithinAt (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞
      (globalSiteLineTransitionCoefficient d y (i y) (j y))
      (globalIntegerSiteBaseSet d i ∩ globalIntegerSiteBaseSet d j) q :=
    (globalSiteLineTransitionCoefficient_smoothOn d y (i y) (j y) q ⟨hq.1 y, hq.2 y⟩).mono
      (fun _ hp => ⟨hp.1 y, hp.2 y⟩)
  have hne : globalSiteLineTransitionCoefficient d y (i y) (j y) q ≠ 0 := by
    intro hz
    have hs := globalSiteLineTransitionCoefficient_normSq d y (i y) (j y) q (hq.1 y) (hq.2 y)
    simp only [hz, map_zero, zero_ne_one] at hs
  cases hn : n y with
  | ofNat k => simpa only [hn, Int.ofNat_eq_natCast, zpow_natCast] using hg.pow k
  | negSucc k =>
    simpa only [hn, zpow_negSucc] using (hg.pow (k + 1)).inv₀ (pow_ne_zero _ hne)

/-- The genuine global complex line bundle generated by the proved actual cocycle. -/
def globalIntegerSiteCore (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) :
    VectorBundleCore ℂ (GlobalBlowup d) ℂ (GlobalIntegerSiteChartIndex d) where
  baseSet := globalIntegerSiteBaseSet d
  isOpen_baseSet := globalIntegerSiteBaseSet_isOpen d
  indexAt := fun q => Classical.choose (globalIntegerSiteBaseSet_cover d q)
  mem_baseSet_at := fun q => Classical.choose_spec (globalIntegerSiteBaseSet_cover d q)
  coordChange := fun i j q => globalIntegerSiteTransitionCoefficient d n i j q • ContinuousLinearMap.id ℂ ℂ
  coordChange_self := by
    intro i q hq z
    change globalIntegerSiteTransitionCoefficient d n i i q * z = z
    rw [globalIntegerSiteTransitionCoefficient_self d n i q hq, one_mul]
  continuousOn_coordChange := fun i j =>
    (globalIntegerSiteTransitionCoefficient_smoothOn d n i j).continuousOn.smul continuousOn_const
  coordChange_comp := by
    intro i j k q hq z
    change globalIntegerSiteTransitionCoefficient d n j k q *
      (globalIntegerSiteTransitionCoefficient d n i j q * z) =
        globalIntegerSiteTransitionCoefficient d n i k q * z
    rw [← mul_assoc, globalIntegerSiteTransitionCoefficient_comp d n i j k q hq.1.1 hq.1.2 hq.2]

/-- The complete original construction gate is witnessed by the actual generated core. -/
theorem globalIntegerSiteCore_exists (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) :
    ∃ core : VectorBundleCore ℂ (GlobalBlowup d) ℂ (GlobalIntegerSiteChartIndex d),
      core.baseSet = globalIntegerSiteBaseSet d ∧
      core.coordChange = fun i j q =>
        globalIntegerSiteTransitionCoefficient d n i j q • ContinuousLinearMap.id ℂ ℂ :=
  ⟨globalIntegerSiteCore d n, rfl, rfl⟩

/-- Both collar trivializations use this same genuine all-exterior chart. -/
theorem globalIntegerSiteExterior_outer_collar (d : ImmersedDisk K)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalOuterCollar d p ∈ globalIntegerSiteBaseSet d (fun _ => none) :=
  fun y => globalSiteLineExterior_outer_collar d y p

theorem globalIntegerSiteExterior_inner_collar (d : ImmersedDisk K)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalInnerCollar d p ∈ globalIntegerSiteBaseSet d (fun _ => none) :=
  fun y => globalSiteLineExterior_inner_collar d y p

end KnotHolonomy.Dots.Development.ImmersedCobordism
