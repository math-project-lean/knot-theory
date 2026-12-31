import KnotHolonomy.FullContracts20261013.ASDSectorModels
import Mathlib.Topology.VectorBundle.Basic

noncomputable section

open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDSectors

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 65536
set_option maxHeartbeats 300000000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWholeUnitChartExtendsOverTheActualZeroIntegerSites

variable {K : Representative}

private abbrev zeroIndex (d : ImmersedDisk K) : ActualDoublePoint d → ℤ :=
  fun _ => -(0 : ℤ)

/-- The zero exponents give the same coefficient even away from chart overlaps. -/
private theorem coefficient_one (d : ImmersedDisk K)
    (i j : GlobalIntegerSiteChartIndex d) (q : GlobalBlowup d) :
    globalIntegerSiteTransitionCoefficient d (zeroIndex d) i j q = 1 := by
  unfold globalIntegerSiteTransitionCoefficient
  apply Finset.prod_eq_one
  intro y _
  change (globalSiteLineTransitionCoefficient d y (i y) (j y) q) ^ (-(0 : ℤ)) = 1
  rw [neg_zero, zpow_zero]

/-- Evaluate the actual preferred chart at any point of the total space.
The forward function of the core is defined even outside its source. -/
private theorem preferred_coordinate (d : ImmersedDisk K)
    (q : GlobalBlowup d) (p : GlobalIntegerSiteTotal d (zeroIndex d)) :
    ((trivializationAt ℂ (GlobalIntegerSiteFiber d (zeroIndex d)) q) p).2 =
      (p.2 : ℂ) := by
  let Z := globalIntegerSiteCore d (zeroIndex d)
  let z : ℂ := p.2
  change globalIntegerSiteTransitionCoefficient d (zeroIndex d)
    (Z.indexAt p.proj) (Z.indexAt q) p.proj * z = z
  rw [coefficient_one, one_mul]

/-- The scalar read on the original total topology. -/
private theorem continuous_scalar (d : ImmersedDisk K) :
    Continuous (fun p : GlobalIntegerSiteTotal d (zeroIndex d) => (p.2 : ℂ)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := (FiberBundle.continuousAt_totalSpace ℂ
    (fun z : GlobalIntegerSiteTotal d (zeroIndex d) => z)
    (x₀ := p)).mp continuousAt_id
  have heq :
      (fun z : GlobalIntegerSiteTotal d (zeroIndex d) =>
        ((trivializationAt ℂ (GlobalIntegerSiteFiber d (zeroIndex d)) p.proj) z).2) =
      (fun z => (z.2 : ℂ)) :=
    funext (preferred_coordinate d p.proj)
  rw [← heq]
  exact h.2

/-- Packaging a continuous base point and scalar in the actual site bundle. -/
private theorem continuous_site_pair (d : ImmersedDisk K)
    {X : Type} [TopologicalSpace X] (b : X → GlobalBlowup d) (z : X → ℂ)
    (hb : Continuous b) (hz : Continuous z) :
    Continuous (fun x => (⟨b x, z x⟩ : GlobalIntegerSiteTotal d (zeroIndex d))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (FiberBundle.continuousAt_totalSpace ℂ _).mpr
  refine ⟨hb.continuousAt, ?_⟩
  have heq :
      (fun y : X =>
        ((trivializationAt ℂ (GlobalIntegerSiteFiber d (zeroIndex d)) (b x))
          (⟨b y, z y⟩ : GlobalIntegerSiteTotal d (zeroIndex d))).2) = z := by
    funext y
    exact preferred_coordinate d (b x) ⟨b y, z y⟩
  exact (congrArg (fun f : X → ℂ => ContinuousAt f x) heq).mpr hz.continuousAt

/-- The distinguished exterior frame is computed only on its own domain. -/
private theorem exterior_value (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : q ∈ globalIntegerSiteBaseSet d (fun _ => none)) :
    @Eq ℂ (globalIntegerSiteUnitFrame d (zeroIndex d) (fun _ => none) q) 1 := by
  exact (globalIntegerSiteUnitFrame_value d (zeroIndex d) (fun _ => none) q hq).trans
    (coefficient_one d _ _ q)

section Chart

variable (d : ImmersedDisk K) (E : GlobalBlowup d → Type)
  [∀ q, AddCommGroup (E q)] [∀ q, Module ℂ (E q)]
  [∀ q, TopologicalSpace (E q)] [TopologicalSpace (TotalSpace ℂ E)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → GlobalBlowup d))
  [e.IsLinear ℂ] (he : ∀ q, q ∈ e.baseSet)

/-- The same chart gives the equivalence in every fiber, with the site
coordinate on the right. The two total topologies are retained separately. -/
private def chartIso :
    GlobalTopologicalLineBundleIso d E (GlobalIntegerSiteFiber d (zeroIndex d)) where
  fiberEquiv q := e.continuousLinearEquivAt ℂ q (he q)
  continuous_total := by
    have hc : Continuous (fun p : TotalSpace ℂ E => (e p).2) := by
      have h : Continuous (fun p : TotalSpace ℂ E => e p) :=
        e.continuousOn.comp_continuous continuous_id
          (fun p => e.mem_source.mpr (he p.proj))
      exact h.snd
    exact continuous_site_pair d (fun p : TotalSpace ℂ E => p.proj)
      (fun p => (e p).2) (FiberBundle.continuous_proj ℂ E) hc
  continuous_total_inverse := by
    have hpair : Continuous (fun p : GlobalIntegerSiteTotal d (zeroIndex d) =>
        (p.proj, (p.2 : ℂ))) :=
      (FiberBundle.continuous_proj ℂ (GlobalIntegerSiteFiber d (zeroIndex d))).prodMk
        (continuous_scalar d)
    exact e.continuousOn_symm.comp_continuous hpair
      (fun p => ⟨he p.proj, Set.mem_univ _⟩)

private theorem chartIso_value (q : GlobalBlowup d) (v : E q) :
    ((chartIso d E e he).fiberEquiv q v : ℂ) =
      (e (⟨q, v⟩ : TotalSpace ℂ E)).2 := by
  rfl

end Chart

/-- Extend the supplied whole chart without changing the underlying framed line. -/
theorem the_whole_unit_chart_extends_over_the_actual_zero_integer_sites :
    ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ L : ASDSectors.FramedLine.{0} d G,
    L.outer.baseSet = Set.univ → L.inner = L.outer →
    ∃ A : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)), A.toFramedLine = L := by
  intro K d G L hwhole hsame
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := L.line.normedFiber
  letI := L.line.hermitianFiber
  letI := L.line.totalTopology
  letI := L.line.fiberBundle
  letI := L.line.complexVectorBundle
  letI := L.outerLinear
  letI := L.innerLinear
  let core : C(GlobalBlowup d, Completion.Ambient d) := compactInclusion d
  let E := (core : GlobalBlowup d → Completion.Ambient d) *ᵖ L.line.Fiber
  letI : ∀ q, AddCommGroup (E q) :=
    fun q => (inferInstance : AddCommGroup (L.line.Fiber (core q)))
  letI : ∀ q, Module ℂ (E q) :=
    fun q => (inferInstance : Module ℂ (L.line.Fiber (core q)))
  letI : ∀ q, TopologicalSpace (E q) :=
    fun q => (inferInstance : TopologicalSpace (L.line.Fiber (core q)))
  letI : TopologicalSpace (TotalSpace ℂ E) :=
    Pullback.TotalSpace.topologicalSpace ℂ L.line.Fiber
      (core : GlobalBlowup d → Completion.Ambient d)
  letI : FiberBundle ℂ E :=
    FiberBundle.pullback (F := ℂ) (E := L.line.Fiber) core
  letI : VectorBundle ℂ ℂ E :=
    VectorBundle.pullback ℂ (F := ℂ) (E := L.line.Fiber) core

  have ho : ∀ x : Completion.Ambient d, x ∈ L.outer.baseSet := by
    intro x
    rw [hwhole]
    exact Set.mem_univ x
  let e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → GlobalBlowup d) :=
    L.outer.pullback core
  letI : e.IsLinear ℂ := Bundle.Trivialization.pullback_linear ℂ L.outer core
  have he : ∀ q, q ∈ e.baseSet := fun q => ho (core q)
  let I₀ : GlobalTopologicalLineBundleIso d E (GlobalIntegerSiteFiber d (zeroIndex d)) :=
    chartIso d E e he

  -- Evaluate the pulled-back chart on the original ambient unit, before
  -- imposing the domain condition for the all-exterior site chart.
  have hunit (q : GlobalBlowup d) :
      @Eq ℂ (I₀.fiberEquiv q (L.outer.symmL ℂ (core q) 1)) 1 := by
    refine (chartIso_value d E e he q (L.outer.symmL ℂ (core q) 1)).trans ?_
    change (L.outer (⟨core q, L.outer.symmL ℂ (core q) 1⟩ :
      TotalSpace ℂ L.line.Fiber)).2 = 1
    rw [L.outer.symmL_apply (ho (core q)), L.outer.apply_mk_symm (ho (core q))]

  have hboth (x : Completion.Ambient d) :
      L.inner.symmL ℂ x 1 = L.outer.symmL ℂ x 1 := by
    have hi : x ∈ L.inner.baseSet := by
      rw [hsame]
      exact ho x
    rw [L.inner.symmL_apply hi, L.outer.symmL_apply (ho x), hsame]

  have houter (s : UnitS3) :
      let q := globalOuterCollar d (s, globalCollarTimeZero d)
      I₀.fiberEquiv q (L.outer.symmL ℂ (core q) 1) =
        globalIntegerSiteUnitFrame d (zeroIndex d) (fun _ => none) q := by
    let p := (s, globalCollarTimeZero d)
    exact (hunit (globalOuterCollar d p)).trans
      (exterior_value d _ (globalIntegerSiteExterior_outer_collar d p)).symm

  have hinner (s : UnitS3) :
      let q := globalInnerCollar d (s, globalCollarTimeZero d)
      I₀.fiberEquiv q (L.inner.symmL ℂ (core q) 1) =
        globalIntegerSiteUnitFrame d (zeroIndex d) (fun _ => none) q := by
    let p := (s, globalCollarTimeZero d)
    let q := globalInnerCollar d p
    exact (congrArg (fun v : E q => I₀.fiberEquiv q v) (hboth (core q))).trans
      ((hunit q).trans (exterior_value d q (globalIntegerSiteExterior_inner_collar d p)).symm)

  let A : ExtendedLineSector.{0} d (Completion.Ambient d) core
      (Completion.outerEnd d) (Completion.innerEndMap d) (zeroIndex d) :=
    { toFramedLineData := L
      compactIso := I₀
      outer_compact_unit := houter
      inner_compact_unit := hinner }
  exact ⟨A, rfl⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ L : ASDSectors.FramedLine.{0} d G,
    L.outer.baseSet = Set.univ → L.inner = L.outer →
    ∃ A : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)), A.toFramedLine = L := the_whole_unit_chart_extends_over_the_actual_zero_integer_sites

end KnotHolonomy.ProofExecution20261113.OriginalTheWholeUnitChartExtendsOverTheActualZeroIntegerSites
