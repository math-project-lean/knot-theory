import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFibers
import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceCover
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.RootsOfUnity.Complex
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0

/-!
P003/B01 concrete geometry for the I01 full-boundary atlas bridge.
The concrete NativeAtlasData uses the literal original radius-preserving
normal cover, including its axis, and the original complement charts.
Every pair of lifts over the same physical point is joined by a retained
tagged arrow. No abstract atlas or transport package is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NormalCone CompatibleCover

@[simp] theorem normalCover_zero (n : ℕ) : NormalCone.coverMap n (0 : E2) = 0 := by
  simp [NormalCone.coverMap]

/-- The literal full cover is continuous at its branch axis as well as off-axis. -/
theorem normalCover_continuous (n : ℕ) : Continuous (NormalCone.coverMap n) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, normalCover_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousAt, NormalCone.coverMap_norm, norm_zero] using
      (continuous_norm.continuousAt : ContinuousAt (fun w : E2 => ‖w‖) 0)
  · exact (NormalCone.coverMap_contDiffAt n hz).continuousAt

/-- Surjectivity and exact radius preservation give the exact open ball image. -/
theorem normalCover_image_ball {n : ℕ} (hn : n ≠ 0) (r : ℝ) :
    NormalCone.coverMap n '' Metric.ball (0 : E2) r = Metric.ball (0 : E2) r := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [Metric.mem_ball, dist_zero_right, NormalCone.coverMap_norm] using hx
  · intro hy
    obtain ⟨x,hx⟩ := NormalCone.coverMap_surjective hn y
    refine ⟨x, ?_, hx⟩
    simpa only [Metric.mem_ball, dist_zero_right, ← hx, NormalCone.coverMap_norm] using hy

/-- The full radius-preserving cover is open. The branch point uses its
actual ball images; the punctured region uses its actual invertible derivative. -/
theorem normalCover_isOpenMap {n : ℕ} (hn : n ≠ 0) :
    IsOpenMap (NormalCone.coverMap n) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x,hx,rfl⟩
  by_cases hx0 : x = 0
  · subst x
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    rw [normalCover_zero]
    apply mem_of_superset (Metric.ball_mem_nhds (0 : E2) hr)
    rw [← normalCover_image_ball hn r]
    exact image_mono hball
  · have hd := NormalCone.coverMap_contDiffAt n hx0
    have hfd : HasStrictFDerivAt (NormalCone.coverMap n)
        (fderiv ℝ (NormalCone.coverMap n) x) x :=
      hd.hasStrictFDerivAt' (hd.differentiableAt (by simp)).hasFDerivAt (by simp)
    have hsurj : Surjective (fderiv ℝ (NormalCone.coverMap n) x) :=
      (LinearMap.injective_iff_surjective).mp (NormalCone.coverMap_fderiv_injective hn hx0)
    have hm := hfd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
    rw [← hm]
    exact image_mem_map (hU.mem_nhds hx)

/-- The original orbit/fibre identity, now explicitly including the axis. -/
theorem normalCover_fibres (n : ℕ) (z w : E2) :
    NormalCone.coverMap n w = NormalCone.coverMap n z ↔
      ∃ c : Circle, c^n = 1 ∧ w = normalRotation c z := by
  by_cases hz : z = 0
  · subst z
    constructor
    · intro hw
      have hn : ‖w‖ = 0 := by
        simpa only [NormalCone.coverMap_norm, norm_zero] using congrArg norm hw
      have hw0 : w = 0 := norm_eq_zero.mp hn
      refine ⟨1, one_pow n, ?_⟩
      simp [hw0]
    · rintro ⟨c,hc,rfl⟩
      simp
  · exact coverMap_fiber_iff n hz w

def primitiveDeckRoot (n : ℕ) : Circle := Circle.exp (2 * Real.pi / (n : ℝ))

theorem primitiveDeckRoot_coe (n : ℕ) :
    (primitiveDeckRoot n : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by
  rw [primitiveDeckRoot, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem primitiveDeckRoot_primitive {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (primitiveDeckRoot n) n := by
  have h : IsPrimitiveRoot (Circle.coeHom (primitiveDeckRoot n)) n := by
    change IsPrimitiveRoot (primitiveDeckRoot n : ℂ) n
    rw [primitiveDeckRoot_coe]
    exact Complex.isPrimitiveRoot_exp n hn
  exact h.of_map_of_injective (f := Circle.coeHom) Subtype.val_injective

/-- The group required by I01 is the original n-th-root rotation group,
indexed by ZMod n through its concrete positive primitive root. -/
def integerDeckRoot (n : ℕ) : ℤ →+ Additive Circle where
  toFun j := Additive.ofMul (primitiveDeckRoot n ^ j)
  map_zero' := by simp
  map_add' i j := by
    change primitiveDeckRoot n ^ (i+j) = primitiveDeckRoot n ^ i * primitiveDeckRoot n ^ j
    exact zpow_add _ _ _

def deckRootHom (n : ℕ) (hn : n ≠ 0) : ZMod n →+ Additive Circle :=
  ZMod.lift n ⟨integerDeckRoot n, by
    change primitiveDeckRoot n ^ (n : ℤ) = 1
    rw [zpow_natCast, (primitiveDeckRoot_primitive hn).pow_eq_one]⟩

def deckRoot (n : ℕ) (hn : n ≠ 0) (g : ZMod n) : Circle :=
  Additive.toMul (deckRootHom n hn g)

@[simp] theorem deckRoot_zero (n : ℕ) (hn : n ≠ 0) : deckRoot n hn 0 = 1 := by
  simp [deckRoot]

theorem deckRoot_add (n : ℕ) (hn : n ≠ 0) (g h : ZMod n) :
    deckRoot n hn (g+h) = deckRoot n hn g * deckRoot n hn h := by
  simp only [deckRoot, map_add]
  rfl

theorem deckRoot_intCast (n : ℕ) (hn : n ≠ 0) (j : ℤ) :
    deckRoot n hn (j : ZMod n) = primitiveDeckRoot n ^ j := by
  simp only [deckRoot, deckRootHom, ZMod.lift_coe]
  rfl

theorem deckRoot_natCast (n : ℕ) (hn : n ≠ 0) (j : ℕ) :
    deckRoot n hn (j : ZMod n) = primitiveDeckRoot n ^ j := by
  simpa only [Int.cast_natCast, zpow_natCast] using deckRoot_intCast n hn (j : ℤ)

theorem deckRoot_pow (n : ℕ) (hn : n ≠ 0) (g : ZMod n) :
    deckRoot n hn g ^ n = 1 := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective g
  rw [deckRoot_intCast, ← zpow_natCast, ← zpow_mul, Int.mul_comm, zpow_mul, zpow_natCast,
    (primitiveDeckRoot_primitive hn).pow_eq_one, one_zpow]

theorem deckRoot_surjective (n : ℕ) (hn : n ≠ 0) (c : Circle) (hc : c^n = 1) :
    ∃ g : ZMod n, deckRoot n hn g = c := by
  letI : NeZero n := ⟨hn⟩
  have hc' : (c : ℂ)^n = 1 := by
    simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) hc
  obtain ⟨j,hj,hpow⟩ := (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one hc'
  refine ⟨j, ?_⟩
  rw [deckRoot_natCast]
  apply Subtype.ext
  change (primitiveDeckRoot n : ℂ)^j = (c : ℂ)
  rw [primitiveDeckRoot_coe]
  exact hpow

theorem normalCover_fibres_zmod (n : ℕ) (hn : n ≠ 0) (z w : E2) :
    NormalCone.coverMap n w = NormalCone.coverMap n z ↔
      ∃ g : ZMod n, normalRotation (deckRoot n hn g) z = w := by
  rw [normalCover_fibres]
  constructor
  · rintro ⟨c,hc,hw⟩
    obtain ⟨g,hg⟩ := deckRoot_surjective n hn c hc
    exact ⟨g, by rw [hg, hw]⟩
  · rintro ⟨g,hg⟩
    exact ⟨deckRoot n hn g, deckRoot_pow n hn g, hg.symm⟩

/-! Actual three-dimensional source uniformizers. The first real coordinate
is a genuine chart of the original longitude Circle; the other two coordinates
are the original Cartesian E2 coordinates, including zero. -/

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev E3 := NativeE 3

def splitModel : E3 ≃L[ℝ] E1 × E2 :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 2)

def longitudeChart (s : Circle) : OpenPartialHomeomorph Circle E1 := chartAt E1 s

def fullChart (s : Circle) : OpenPartialHomeomorph Source E3 :=
  ((longitudeChart s).prod (OpenPartialHomeomorph.refl E2)).trans
    splitModel.symm.toHomeomorph.toOpenPartialHomeomorph

theorem fullChart_apply (s : Circle) (x : Source) :
    fullChart s x = splitModel.symm (longitudeChart s x.1, x.2) := rfl

theorem fullChart_symm_apply (s : Circle) (x : E3) :
    (fullChart s).symm x = ((longitudeChart s).symm (splitModel x).1, (splitModel x).2) := rfl

theorem mem_fullChart_target (s : Circle) (x : E3) :
    x ∈ (fullChart s).target ↔ (splitModel x).1 ∈ (longitudeChart s).target := by
  simp [fullChart, OpenPartialHomeomorph.trans_target]

def fullChartDomain (K : Representative) (s : Circle) : Set E3 :=
  (fullChart s).target ∩ {x | ‖(splitModel x).2‖ < tubeRadius K}

theorem fullChartDomain_open (K : Representative) (s : Circle) :
    IsOpen (fullChartDomain K s) :=
  (fullChart s).open_target.inter
    (isOpen_lt (continuous_snd.comp splitModel.continuous).norm continuous_const)

theorem fullChartDomain_lift (K : Representative) (s : Circle)
    {x : E3} (hx : x ∈ fullChartDomain K s) :
    (fullChart s).symm x ∈ tubeDomainOpen K := hx.2

def fullProjection (K : Representative) (n : ℕ) (s : Circle) (x : E3) : S3 :=
  tubeMap K (tubeSourceCover n ((fullChart s).symm x))

theorem sourceCover_continuous (n : ℕ) : Continuous (tubeSourceCover n) :=
  continuous_fst.prodMk ((normalCover_continuous n).comp continuous_snd)

theorem sourceCover_isOpenMap (n : ℕ) (hn : n ≠ 0) : IsOpenMap (tubeSourceCover n) :=
  (Homeomorph.refl Circle).isOpenMap.prodMap (normalCover_isOpenMap hn)

theorem sourceCover_mem_tube (K : Representative) (n : ℕ)
    {x : Source} (hx : x ∈ tubeDomainOpen K) :
    tubeSourceCover n x ∈ tubeDomainOpen K := by
  change ‖NormalCone.coverMap n x.2‖ < tubeRadius K
  rw [NormalCone.coverMap_norm]
  exact hx

theorem fullProjection_continuous (K : Representative) (n : ℕ) (s : Circle) :
    ContinuousOn (fullProjection K n s) (fullChartDomain K s) :=
  (tubeMap_contMDiff K).continuous.continuousOn.comp
    ((sourceCover_continuous n).continuousOn.comp
      ((fullChart s).continuousOn_symm.mono inter_subset_left) (mapsTo_univ _ _))
    (mapsTo_univ _ _)

theorem fullProjection_open (K : Representative) (n : ℕ) (hn : n ≠ 0) (s : Circle)
    (U : Set E3) (hU : IsOpen U) (hUD : U ⊆ fullChartDomain K s) :
    IsOpen (fullProjection K n s '' U) := by
  have h1 : IsOpen ((fullChart s).symm '' U) :=
    (fullChart s).isOpen_image_symm_of_subset_target hU (Subset.trans hUD inter_subset_left)
  have h2 := sourceCover_isOpenMap n hn _ h1
  have hsub : tubeSourceCover n '' ((fullChart s).symm '' U) ⊆
      (tubularHomeomorph K).source := by
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    exact sourceCover_mem_tube K n (fullChartDomain_lift K s (hUD hx))
  have h3 := (tubularHomeomorph K).isOpen_image_of_subset_source h2 hsub
  simpa only [image_image, fullProjection, tubularHomeomorph_apply, Function.comp_def] using h3

/-- Literal regular-complement coordinate projection, with no replacement
of the original boundary carrier by a quotient. -/
def regularChart (K : Representative) (p : Complement K) :
    OpenPartialHomeomorph (Complement K) E3 := chartAt E3 p

def regularProjection (K : Representative) (p : Complement K) (x : E3) : S3 :=
  ((regularChart K p).symm x).val

theorem regularProjection_continuous (K : Representative) (p : Complement K) :
    ContinuousOn (regularProjection K p) (regularChart K p).target :=
  continuous_subtype_val.comp_continuousOn (regularChart K p).continuousOn_symm

theorem regularProjection_injective (K : Representative) (p : Complement K) :
    InjOn (regularProjection K p) (regularChart K p).target := by
  intro x hx y hy hxy
  exact (regularChart K p).symm.injOn hx hy (Subtype.ext hxy)

theorem regularProjection_open (K : Representative) (p : Complement K)
    (U : Set E3) (hU : IsOpen U) (hUD : U ⊆ (regularChart K p).target) :
    IsOpen (regularProjection K p '' U) := by
  have h1 := (regularChart K p).isOpen_image_symm_of_subset_target hU hUD
  have h2 := (complementOpen K).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ h1
  simpa only [image_image, regularProjection, Function.comp_def] using h2

/-- The concrete finite rotation acts on the two normal coordinates only. -/
def fullDeck (n : ℕ) (hn : n ≠ 0) (g : ZMod n) : E3 ≃L[ℝ] E3 :=
  (splitModel.trans ((ContinuousLinearEquiv.refl ℝ E1).prodCongr
    (normalRotation (deckRoot n hn g)).toContinuousLinearEquiv)).trans splitModel.symm

theorem split_fullDeck (n : ℕ) (hn : n ≠ 0) (g : ZMod n) (x : E3) :
    splitModel (fullDeck n hn g x) =
      ((splitModel x).1, normalRotation (deckRoot n hn g) (splitModel x).2) := by
  simp [fullDeck]

theorem fullDeck_mem (K : Representative) (n : ℕ) (hn : n ≠ 0) (s : Circle)
    (g : ZMod n) {x : E3} (hx : x ∈ fullChartDomain K s) :
    fullDeck n hn g x ∈ fullChartDomain K s := by
  constructor
  · rw [mem_fullChart_target, split_fullDeck]
    exact (mem_fullChart_target s x).mp hx.1
  · change ‖(splitModel (fullDeck n hn g x)).2‖ < tubeRadius K
    rw [split_fullDeck, normalRotation_norm]
    exact hx.2

theorem fullDeck_zero (n : ℕ) (hn : n ≠ 0) (x : E3) :
    fullDeck n hn 0 x = x := by
  apply splitModel.injective
  rw [split_fullDeck, deckRoot_zero, normalRotation_one]

theorem fullDeck_add (n : ℕ) (hn : n ≠ 0) (g h : ZMod n) (x : E3) :
    fullDeck n hn (g+h) x = fullDeck n hn g (fullDeck n hn h x) := by
  apply splitModel.injective
  simp only [split_fullDeck, deckRoot_add, normalRotation_mul]

theorem fullProjection_deck (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (g : ZMod n) (x : E3) :
    fullProjection K n s (fullDeck n hn g x) = fullProjection K n s x := by
  have h := (normalCover_fibres_zmod n hn (splitModel x).2
    (normalRotation (deckRoot n hn g) (splitModel x).2)).mpr ⟨g,rfl⟩
  simp only [fullProjection, fullChart_symm_apply, split_fullDeck, tubeSourceCover]
  rw [h]

theorem fullProjection_fibres (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (x y : E3) (hx : x ∈ fullChartDomain K s)
    (hy : y ∈ fullChartDomain K s) :
    (fullProjection K n s x = fullProjection K n s y ↔
      ∃ g : ZMod n, fullDeck n hn g x = y) := by
  constructor
  · intro h
    have he := tubeMap_injOn K
      (sourceCover_mem_tube K n (fullChartDomain_lift K s hx))
      (sourceCover_mem_tube K n (fullChartDomain_lift K s hy)) h
    have hlong : (splitModel x).1 = (splitModel y).1 :=
      (longitudeChart s).symm.injOn
        ((mem_fullChart_target s x).mp hx.1)
        ((mem_fullChart_target s y).mp hy.1) (congrArg Prod.fst he)
    obtain ⟨g,hg⟩ := (normalCover_fibres_zmod n hn (splitModel x).2 (splitModel y).2).mp
      (congrArg Prod.snd he).symm
    refine ⟨g, splitModel.injective ?_⟩
    rw [split_fullDeck]
    exact Prod.ext hlong hg
  · rintro ⟨g,rfl⟩
    exact (fullProjection_deck K n hn s g x).symm

theorem fullDeck_derivative (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (g : ZMod n) (x : E3) (hx : x ∈ fullChartDomain K s) :
    (fullDeck n hn g).toContinuousLinearMap =
      fderivWithin ℝ (fullDeck n hn g) (fullChartDomain K s) x := by
  exact ((fullDeck n hn g).hasFDerivAt.hasFDerivWithinAt.fderivWithin
    ((fullChartDomain_open K s).uniqueDiffWithinAt hx)).symm

theorem axis_covered (K : Representative) (n : ℕ) (s : Circle) :
    ∃ x ∈ fullChartDomain K s, fullProjection K n s x = K s := by
  have hs : (s, (0 : E2)) ∈ (fullChart s).source := by
    simpa [fullChart, longitudeChart] using mem_chart_source E1 s
  refine ⟨fullChart s (s,0), ⟨(fullChart s).map_source hs, ?_⟩, ?_⟩
  · simp [fullChart_apply, tubeRadius_pos]
  · simp only [fullProjection, (fullChart s).left_inv hs, tubeSourceCover,
      normalCover_zero, tubeMap_zero]

theorem regular_covered (K : Representative) (p : Complement K) :
    ∃ x ∈ (regularChart K p).target, regularProjection K p x = p.val := by
  have hp : p ∈ (regularChart K p).source := mem_chart_source E3 p
  refine ⟨regularChart K p p, (regularChart K p).map_source hp, ?_⟩
  simp only [regularProjection, (regularChart K p).left_inv hp]

abbrev BoundaryChart (K : Representative) := Circle ⊕ Complement K

def chartDomain (K : Representative) : BoundaryChart K → Set E3
  | .inl s => fullChartDomain K s
  | .inr p => (regularChart K p).target

def chartProjection (K : Representative) (n : ℕ) : BoundaryChart K → E3 → S3
  | .inl s => fullProjection K n s
  | .inr p => regularProjection K p

def chartOrder {K : Representative} (n : ℕ) : BoundaryChart K → ℕ
  | .inl _ => n
  | .inr _ => 1

def chartDeck {K : Representative} (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) : ZMod (chartOrder n i) → E3 ≃L[ℝ] E3 :=
  match i with
  | .inl _ => fullDeck n hn
  | .inr _ => fun _ => ContinuousLinearEquiv.refl ℝ E3

theorem chartDomain_open (K : Representative) (i : BoundaryChart K) :
    IsOpen (chartDomain K i) := by
  cases i with
  | inl s => exact fullChartDomain_open K s
  | inr p => exact (regularChart K p).open_target

theorem chartDeck_mem (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (g : ZMod (chartOrder n i)) {x : E3}
    (hx : x ∈ chartDomain K i) : chartDeck n hn i g x ∈ chartDomain K i := by
  cases i with
  | inl s => exact fullDeck_mem K n hn s g hx
  | inr p => exact hx

theorem chartDeck_projection (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (g : ZMod (chartOrder n i)) (x : E3) :
    chartProjection K n i (chartDeck n hn i g x) = chartProjection K n i x := by
  cases i with
  | inl s => exact fullProjection_deck K n hn s g x
  | inr p => rfl

/-- Every actual local diffeomorphism preserving these exact projections is
retained as an arrow. No smooth field, core compatibility, or analytic result
is a field of this type. In particular, there is no external arrow package
or freely chosen overlap axiom among the atlas constructor's parameters. -/
structure ActualArrow (K : Representative) (n : ℕ) where
  source : BoundaryChart K
  target : BoundaryChart K
  domain : Set E3
  domain_open : IsOpen domain
  domain_subset : domain ⊆ chartDomain K source
  toFun : E3 → E3
  mapsTo : MapsTo toFun domain (chartDomain K target)
  projection : ∀ x ∈ domain, chartProjection K n target (toFun x) =
    chartProjection K n source x
  localDiffeomorph : ∀ x ∈ domain, IsLocalDiffeomorphAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) ∞ toFun x

def arrowDerivative {K : Representative} {n : ℕ} (a : ActualArrow K n) (x : E3) :
    E3 ≃L[ℝ] E3 := by
  classical
  exact if hx : x ∈ a.domain then
    (NormedSpace.fromTangentSpace x).symm.trans
      (((a.localDiffeomorph x hx).mfderivToContinuousLinearEquiv (by simp)).trans
        (NormedSpace.fromTangentSpace (a.toFun x)))
  else ContinuousLinearEquiv.refl ℝ E3

theorem arrowDerivative_eq {K : Representative} {n : ℕ} (a : ActualArrow K n)
    (x : E3) (hx : x ∈ a.domain) :
    (arrowDerivative a x).toContinuousLinearMap = fderivWithin ℝ a.toFun a.domain x := by
  rw [fderivWithin_of_isOpen a.domain_open hx]
  simp only [arrowDerivative, dif_pos hx]
  apply ContinuousLinearMap.ext
  intro v
  change (NormedSpace.fromTangentSpace (a.toFun x))
      (mfderiv 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun x ((NormedSpace.fromTangentSpace x).symm v)) = _
  rw [mfderiv_eq_fderiv]
  simp

theorem arrow_contDiffOn {K : Representative} {n : ℕ} (a : ActualArrow K n) :
    ContDiffOn ℝ ∞ a.toFun a.domain := fun x hx =>
  (a.localDiffeomorph x hx).contMDiffAt.contDiffAt.contDiffWithinAt

/-- Concrete geometry, on the ORIGINAL full S3, for I01. Axis charts have
order n, regular charts have order one, and all genuine smooth local changes
of these literal projections are retained. -/
def nativeAtlas (K : Representative) (n : ℕ) (hn : n ≠ 0) : NativeAtlasData S3 where
  dimension := 3
  Chart := BoundaryChart K
  domain := chartDomain K
  domain_open := chartDomain_open K
  projection := chartProjection K n
  projection_continuous := by
    intro i
    cases i with
    | inl s => exact fullProjection_continuous K n s
    | inr p => exact regularProjection_continuous K p
  projection_open := by
    intro i U hU hUD
    cases i with
    | inl s => exact fullProjection_open K n hn s U hU hUD
    | inr p => exact regularProjection_open K p U hU hUD
  covers := by
    intro p
    by_cases hp : p ∈ range K
    · obtain ⟨s,rfl⟩ := hp
      obtain ⟨x,hx,hp⟩ := axis_covered K n s
      exact ⟨.inl s, x, hx, hp⟩
    · let p' : Complement K := ⟨p,hp⟩
      obtain ⟨x,hx,hp⟩ := regular_covered K p'
      exact ⟨.inr p', x, hx, hp⟩
  order := chartOrder n
  order_pos := by
    intro i
    cases i with
    | inl s => exact Nat.pos_of_ne_zero hn
    | inr p => exact Nat.zero_lt_one
  deck := fun i g => chartDeck n hn i g
  deck_mem := by
    intro i g x hx
    exact chartDeck_mem K n hn i g hx
  deck_zero := by
    intro i x hx
    cases i with
    | inl s => exact fullDeck_zero n hn x
    | inr p => rfl
  deck_add := by
    intro i g h x hx
    cases i with
    | inl s => exact fullDeck_add n hn g h x
    | inr p => rfl
  deck_projection := fun i g x _ => chartDeck_projection K n hn i g x
  projection_fibres := by
    intro i x y hx hy
    cases i with
    | inl s => exact fullProjection_fibres K n hn s x y hx hy
    | inr p =>
      constructor
      · intro h
        exact ⟨0, regularProjection_injective K p hx hy h⟩
      · rintro ⟨g,hg⟩
        exact congrArg (regularProjection K p) hg
  deck_smooth := fun i g => (chartDeck n hn i g).contDiff.contDiffOn
  deckDerivative := fun i g _ => chartDeck n hn i g
  deckDerivative_eq := by
    intro i g x hx
    exact ((chartDeck n hn i g).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      ((chartDomain_open K i).uniqueDiffWithinAt hx)).symm
  Arrow := ActualArrow K n
  sourceChart := ActualArrow.source
  targetChart := ActualArrow.target
  arrowDomain := ActualArrow.domain
  arrowDomain_open := ActualArrow.domain_open
  arrowDomain_subset := ActualArrow.domain_subset
  arrow := ActualArrow.toFun
  arrow_mem := fun a x hx => a.mapsTo hx
  arrow_projection := ActualArrow.projection
  arrow_smooth := arrow_contDiffOn
  derivative := arrowDerivative
  derivative_eq := arrowDerivative_eq

def deckArrow (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (g : ZMod (chartOrder n i)) : ActualArrow K n where
  source := i
  target := i
  domain := chartDomain K i
  domain_open := chartDomain_open K i
  domain_subset := Subset.refl _
  toFun := chartDeck n hn i g
  mapsTo := fun _ hx => chartDeck_mem K n hn i g hx
  projection := fun x _ => chartDeck_projection K n hn i g x
  localDiffeomorph := fun x _ => (chartDeck n hn i g).toDiffeomorph.isLocalDiffeomorph x

theorem nativeAtlas_actualDeck (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (g : ZMod (chartOrder n i)) (x : E3) :
    (nativeAtlas K n hn).arrow (deckArrow K n hn i g) x =
      (nativeAtlas K n hn).deck i g x := rfl

/-- The actual punctured normal cover has an actual smooth local inverse.
The derivative is the original cover derivative, not additional input data. -/
theorem normalCover_localDiffeomorph (n : ℕ) (hn : n ≠ 0)
    (z : E2) (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (NormalCone.coverMap n) z := by
  have hd : ContDiffOn ℝ ∞ (NormalCone.coverMap n) ({0}ᶜ : Set E2) :=
    fun w hw => (NormalCone.coverMap_contDiffAt n hw).contDiffWithinAt
  have hnb : ({0}ᶜ : Set E2) ∈ 𝓝 z := isClosed_singleton.isOpen_compl.mem_nhds hz
  obtain ⟨G,hG,_,heq⟩ := hd.exists_contDiff_eventuallyEq_of_finiteDimensional hnb
  have hbij : Bijective (fderiv ℝ (NormalCone.coverMap n) z) :=
    ⟨NormalCone.coverMap_fderiv_injective hn hz,
      LinearMap.injective_iff_surjective.mp (NormalCone.coverMap_fderiv_injective hn hz)⟩
  let L : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective (fderiv ℝ (NormalCone.coverMap n) z).toLinearMap hbij).toContinuousLinearEquiv
  have hGD : HasFDerivAt G (L : E2 →L[ℝ] E2) z := by
    have h := (hG.differentiable (by simp) z).hasFDerivAt
    rw [heq.fderiv_eq] at h
    exact h
  obtain ⟨e,he,hez,hes,het⟩ := exists_smooth_inverse_chart hG L hGD
  obtain ⟨V,hVsub,hVopen,hzV⟩ := mem_nhds_iff.mp heq
  let e' := e.restrOpen V hVopen
  let Φ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) E2 E2 ∞ :=
    { toPartialEquiv := e'.toPartialEquiv
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := (hes.mono (fun _ hw => hw.1)).contMDiffOn
      contMDiffOn_invFun := (het.mono (fun _ hw => hw.1)).contMDiffOn }
  refine ⟨Φ, ⟨hez,hzV⟩, ?_⟩
  intro w hw
  change NormalCone.coverMap n w = e w
  rw [he w]
  exact (hVsub hw.2).symm

theorem sourceCover_localDiffeomorph (n : ℕ) (hn : n ≠ 0)
    (x : Source) (hx : x.2 ≠ 0) :
    IsLocalDiffeomorphAt sourceModel sourceModel ∞ (tubeSourceCover n) x := by
  obtain ⟨φ,hφx,hφeq⟩ := normalCover_localDiffeomorph n hn x.2 hx
  let Φ : PartialDiffeomorph sourceModel sourceModel Source Source ∞ :=
    { toPartialEquiv := (PartialEquiv.refl Circle).prod φ.toPartialEquiv
      open_source := isOpen_univ.prod φ.open_source
      open_target := isOpen_univ.prod φ.open_target
      contMDiffOn_toFun := contMDiffOn_fst.prodMk
        (φ.contMDiffOn_toFun.comp contMDiffOn_snd (fun _ h => h.2))
      contMDiffOn_invFun := contMDiffOn_fst.prodMk
        (φ.contMDiffOn_invFun.comp contMDiffOn_snd (fun _ h => h.2)) }
  refine ⟨Φ, ⟨mem_univ _,hφx⟩, ?_⟩
  intro y hy
  exact Prod.ext rfl (hφeq hy.2)

theorem fullChart_contMDiffOn (s : Circle) :
    ContMDiffOn sourceModel 𝓘(ℝ,E3) ∞ (fullChart s) (fullChart s).source := by
  have hc : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (longitudeChart s) (longitudeChart s).source :=
    contMDiffOn_chart
  have hp : ContMDiffOn sourceModel 𝓘(ℝ,E1 × E2) ∞
      (fun x : Source => (longitudeChart s x.1, x.2)) (fullChart s).source :=
    (hc.comp contMDiffOn_fst (by intro x hx; exact hx.1.1)).prodMk_space contMDiffOn_snd
  change ContMDiffOn sourceModel 𝓘(ℝ,E3) ∞
    (fun x : Source => splitModel.symm (longitudeChart s x.1, x.2)) (fullChart s).source
  exact splitModel.symm.contDiff.contMDiff.comp_contMDiffOn hp

theorem fullChart_symm_contMDiffOn (s : Circle) :
    ContMDiffOn 𝓘(ℝ,E3) sourceModel ∞ (fullChart s).symm (fullChart s).target := by
  have hc : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (longitudeChart s).symm (longitudeChart s).target :=
    contMDiffOn_chart_symm
  have hfst : ContMDiff 𝓘(ℝ,E3) (𝓡 1) ∞ (fun x => (splitModel x).1) :=
    ((ContinuousLinearMap.fst ℝ E1 E2).comp splitModel.toContinuousLinearMap).contMDiff
  have hsnd : ContMDiff 𝓘(ℝ,E3) 𝓘(ℝ,E2) ∞ (fun x => (splitModel x).2) :=
    ((ContinuousLinearMap.snd ℝ E1 E2).comp splitModel.toContinuousLinearMap).contMDiff
  have hfirst : ContMDiffOn 𝓘(ℝ,E3) (𝓡 1) ∞
      (fun x => (longitudeChart s).symm (splitModel x).1) (fullChart s).target :=
    hc.comp hfst.contMDiffOn
      (fun x hx => (mem_fullChart_target s x).mp hx)
  exact hfirst.prodMk hsnd.contMDiffOn

def fullChartPartial (s : Circle) :
    PartialDiffeomorph sourceModel 𝓘(ℝ,E3) Source E3 ∞ where
  toPartialEquiv := (fullChart s).toPartialEquiv
  open_source := (fullChart s).open_source
  open_target := (fullChart s).open_target
  contMDiffOn_toFun := fullChart_contMDiffOn s
  contMDiffOn_invFun := fullChart_symm_contMDiffOn s

def regularChartPartial (K : Representative) (p : Complement K) :
    PartialDiffeomorph (𝓡 3) 𝓘(ℝ,E3) (Complement K) E3 ∞ where
  toPartialEquiv := (regularChart K p).toPartialEquiv
  open_source := (regularChart K p).open_source
  open_target := (regularChart K p).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

def complementInclusionPartial (K : Representative) (p : Complement K) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (Complement K) S3 ∞ := by
  let e := (complementOpen K).openPartialHomeomorphSubtypeCoe ⟨p⟩
  refine
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := ?_ }
  intro y hy
  apply (ContMDiffWithinAt.subtypeVal_comp_iff (complementOpen K) e.symm e.target y).mp
  apply contMDiffWithinAt_id.congr
  · intro z hz
    exact e.right_inv hz
  · exact e.right_inv hy

def regularProjectionPartial (K : Representative) (p : Complement K) :
    PartialDiffeomorph 𝓘(ℝ,E3) (𝓡 3) E3 S3 ∞ :=
  (regularChartPartial K p).symm.trans (complementInclusionPartial K p)

theorem regularProjectionPartial_apply (K : Representative) (p : Complement K) (x : E3) :
    regularProjectionPartial K p x = regularProjection K p x := rfl

theorem regularProjectionPartial_source (K : Representative) (p : Complement K) :
    (regularProjectionPartial K p).source = (regularChart K p).target := by
  ext x
  change (x ∈ (regularChart K p).target ∧ True) ↔ _
  simp

theorem fullProjection_localDiffeomorph (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (x : E3) (hx : x ∈ fullChartDomain K s)
    (hx0 : (splitModel x).2 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E3) (𝓡 3) ∞ (fullProjection K n s) x := by
  have h1 := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,E3) sourceModel ∞
    (fullChartPartial s).symm hx.1
  have h2 := sourceCover_localDiffeomorph n hn ((fullChart s).symm x) hx0
  have h3 := tubeMap_isLocalDiffeomorphOn K
    ⟨tubeSourceCover n ((fullChart s).symm x),
      sourceCover_mem_tube K n (fullChartDomain_lift K s hx)⟩
  exact (h1.comp (K := sourceModel) (P := Source) h2).comp (K := 𝓡 3) (P := S3) h3

def mixedDomain (K : Representative) (n : ℕ) (s : Circle) (p : Complement K) : Set E3 :=
  (fullChartDomain K s ∩ {x | (splitModel x).2 ≠ 0}) ∩
    fullProjection K n s ⁻¹' (regularProjectionPartial K p).target

theorem mixedDomain_open (K : Representative) (n : ℕ) (s : Circle) (p : Complement K) :
    IsOpen (mixedDomain K n s p) :=
  ((fullProjection_continuous K n s).mono inter_subset_left).isOpen_inter_preimage
    ((fullChartDomain_open K s).inter
      (isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp splitModel.continuous)))
    (regularProjectionPartial K p).open_target

/-- The genuine full-to-regular overlap: actual branched cover followed by
the actual retained chart inverse. The domain is punctured exactly where
the physical regular chart lies. -/
def fullRegularArrow (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (p : Complement K) : ActualArrow K n where
  source := .inl s
  target := .inr p
  domain := mixedDomain K n s p
  domain_open := mixedDomain_open K n s p
  domain_subset := fun _ hx => hx.1.1
  toFun := (regularProjectionPartial K p).symm ∘ fullProjection K n s
  mapsTo := by
    intro x hx
    have h := (regularProjectionPartial K p).map_target hx.2
    rwa [regularProjectionPartial_source] at h
  projection := fun x hx => (regularProjectionPartial K p).right_inv hx.2
  localDiffeomorph := fun x hx =>
    (fullProjection_localDiffeomorph K n hn s x hx.1.1 hx.1.2).comp (K := 𝓘(ℝ,E3)) (P := E3)
      (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ,E3) ∞
        (regularProjectionPartial K p).symm hx.2)

/-- Every actual arrow has a concrete inverse branch at every source point.
This supplies all mixed inverse branches without assuming a global inverse
of the ramified cover. -/
def inverseArrowAt {K : Representative} {n : ℕ} (a : ActualArrow K n)
    (x : E3) (hx : x ∈ a.domain) : ActualArrow K n := by
  let ψ := (a.localDiffeomorph x hx).localInverse
  let D : Set E3 := (ψ.source ∩ ψ ⁻¹' a.domain) ∩ chartDomain K a.target
  have hD : IsOpen D :=
    (ψ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
      ψ.open_source a.domain_open).inter (chartDomain_open K a.target)
  refine
    { source := a.target
      target := a.source
      domain := D
      domain_open := hD
      domain_subset := fun _ hy => hy.2
      toFun := ψ
      mapsTo := fun _ hy => a.domain_subset hy.1.2
      projection := ?_
      localDiffeomorph := fun _ hy =>
        PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) ∞ ψ hy.1.1 }
  intro y hy
  have hr := (a.localDiffeomorph x hx).localInverse_right_inv hy.1.1
  have hp := a.projection (ψ y) hy.1.2
  rw [hr] at hp
  exact hp.symm

theorem inverseArrowAt_mem {K : Representative} {n : ℕ} (a : ActualArrow K n)
    (x : E3) (hx : x ∈ a.domain) :
    a.toFun x ∈ (inverseArrowAt a x hx).domain := by
  refine ⟨⟨(a.localDiffeomorph x hx).localInverse_mem_source, ?_⟩, a.mapsTo hx⟩
  change (a.localDiffeomorph x hx).localInverse (a.toFun x) ∈ a.domain
  rw [(a.localDiffeomorph x hx).localInverse_left_inv
    (a.localDiffeomorph x hx).localInverse_mem_target]
  exact hx

theorem inverseArrowAt_apply {K : Representative} {n : ℕ} (a : ActualArrow K n)
    (x : E3) (hx : x ∈ a.domain) :
    (inverseArrowAt a x hx).toFun (a.toFun x) = x :=
  (a.localDiffeomorph x hx).localInverse_left_inv
    (a.localDiffeomorph x hx).localInverse_mem_target

def regularRegularPartial (K : Representative) (p q : Complement K) :
    PartialDiffeomorph 𝓘(ℝ,E3) 𝓘(ℝ,E3) E3 E3 ∞ :=
  (regularChartPartial K p).symm.trans (regularChartPartial K q)

def regularRegularArrow (K : Representative) (n : ℕ) (p q : Complement K) : ActualArrow K n where
  source := .inr p
  target := .inr q
  domain := (regularRegularPartial K p q).source
  domain_open := (regularRegularPartial K p q).open_source
  domain_subset := fun _ hx => hx.1
  toFun := regularRegularPartial K p q
  mapsTo := fun _ hx => ((regularRegularPartial K p q).map_source hx).1
  projection := by
    intro x hx
    have hq : (regularChart K p).symm x ∈ (regularChart K q).source := hx.2
    change ((regularChart K q).symm (regularChart K q ((regularChart K p).symm x))).val = _
    rw [(regularChart K q).left_inv hq]
    rfl
  localDiffeomorph := fun _ hx =>
    PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) ∞
      (regularRegularPartial K p q) hx

def sourceRotation (c : Circle) : Diffeomorph sourceModel sourceModel Source Source ∞ :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
    (normalRotation c).toContinuousLinearEquiv.toDiffeomorph

theorem sourceRotation_apply (c : Circle) (x : Source) :
    sourceRotation c x = (x.1, normalRotation c x.2) := rfl

def fullFullPartial (n : ℕ) (hn : n ≠ 0) (s t : Circle) (g : ZMod n) :
    PartialDiffeomorph 𝓘(ℝ,E3) 𝓘(ℝ,E3) E3 E3 ∞ :=
  (fullChartPartial s).symm.trans
    ((sourceRotation (deckRoot n hn g)).toPartialDiffeomorph.trans (fullChartPartial t))

theorem fullFullPartial_apply (n : ℕ) (hn : n ≠ 0) (s t : Circle) (g : ZMod n) (x : E3) :
    fullFullPartial n hn s t g x =
      fullChart t (sourceRotation (deckRoot n hn g) ((fullChart s).symm x)) := rfl

def fullFullArrow (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s t : Circle) (g : ZMod n) : ActualArrow K n where
  source := .inl s
  target := .inl t
  domain := (fullFullPartial n hn s t g).source ∩ fullChartDomain K s
  domain_open := (fullFullPartial n hn s t g).open_source.inter (fullChartDomain_open K s)
  domain_subset := inter_subset_right
  toFun := fullFullPartial n hn s t g
  mapsTo := by
    intro x hx
    have ht : sourceRotation (deckRoot n hn g) ((fullChart s).symm x) ∈
        (fullChart t).source := hx.1.2.2
    refine ⟨(fullChart t).map_source ht, ?_⟩
    change ‖(splitModel (fullChart t
      (sourceRotation (deckRoot n hn g) ((fullChart s).symm x)))).2‖ < tubeRadius K
    simp only [fullChart_apply, ContinuousLinearEquiv.apply_symm_apply,
      sourceRotation_apply, fullChart_symm_apply, normalRotation_norm]
    exact hx.2.2
  projection := by
    intro x hx
    have ht : sourceRotation (deckRoot n hn g) ((fullChart s).symm x) ∈
        (fullChart t).source := hx.1.2.2
    change tubeMap K (tubeSourceCover n ((fullChart t).symm
      (fullChart t (sourceRotation (deckRoot n hn g) ((fullChart s).symm x))))) = _
    rw [(fullChart t).left_inv ht]
    apply congrArg (tubeMap K)
    apply Prod.ext
    · rfl
    · exact (normalCover_fibres_zmod n hn ((fullChart s).symm x).2
        (normalRotation (deckRoot n hn g) ((fullChart s).symm x).2)).mpr ⟨g,rfl⟩
  localDiffeomorph := fun _ hx =>
    PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) ∞
      (fullFullPartial n hn s t g) hx.1

/-- The concrete generating changes of the boundary atlas. They retain all
regular changes, all n deck choices between full charts, every mixed outward
change, and every actual inverse branch at every point of every mixed change. -/
inductive Transition (K : Representative) (n : ℕ) (hn : n ≠ 0) where
  | regular (p q : Complement K)
  | full (s t : Circle) (g : ZMod n)
  | outward (s : Circle) (p : Complement K)
  | inward (s : Circle) (p : Complement K) (x : E3) (hx : x ∈ mixedDomain K n s p)

def transitionArrow (K : Representative) (n : ℕ) (hn : n ≠ 0) :
    Transition K n hn → ActualArrow K n
  | .regular p q => regularRegularArrow K n p q
  | .full s t g => fullFullArrow K n hn s t g
  | .outward s p => fullRegularArrow K n hn s p
  | .inward s p x hx => inverseArrowAt (fullRegularArrow K n hn s p) x hx

def taggedAtlas (K : Representative) (n : ℕ) (hn : n ≠ 0) : NativeAtlasData S3 :=
  { nativeAtlas K n hn with
    Arrow := Transition K n hn
    sourceChart := fun a => (transitionArrow K n hn a).source
    targetChart := fun a => (transitionArrow K n hn a).target
    arrowDomain := fun a => (transitionArrow K n hn a).domain
    arrowDomain_open := fun a => (transitionArrow K n hn a).domain_open
    arrowDomain_subset := fun a => (transitionArrow K n hn a).domain_subset
    arrow := fun a => (transitionArrow K n hn a).toFun
    arrow_mem := fun a _ hx => (transitionArrow K n hn a).mapsTo hx
    arrow_projection := fun a => (transitionArrow K n hn a).projection
    arrow_smooth := fun a => arrow_contDiffOn (transitionArrow K n hn a)
    derivative := fun a => arrowDerivative (transitionArrow K n hn a)
    derivative_eq := fun a => arrowDerivative_eq (transitionArrow K n hn a) }

theorem regularRegular_lift (K : Representative) (n : ℕ)
    (p q : Complement K) (x y : E3) (hx : x ∈ (regularChart K p).target)
    (hy : y ∈ (regularChart K q).target)
    (h : regularProjection K p x = regularProjection K q y) :
    x ∈ (regularRegularArrow K n p q).domain ∧
      (regularRegularArrow K n p q).toFun x = y := by
  have he : (regularChart K p).symm x = (regularChart K q).symm y := Subtype.ext h
  constructor
  · refine ⟨hx, ?_⟩
    change (regularChart K p).symm x ∈ (regularChart K q).source
    rw [he]
    exact (regularChart K q).map_target hy
  · change regularChart K q ((regularChart K p).symm x) = y
    rw [he, (regularChart K q).right_inv hy]

theorem fullFull_lift (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s t : Circle) (x y : E3) (hx : x ∈ fullChartDomain K s)
    (hy : y ∈ fullChartDomain K t)
    (h : fullProjection K n s x = fullProjection K n t y) :
    ∃ g : ZMod n, x ∈ (fullFullArrow K n hn s t g).domain ∧
      (fullFullArrow K n hn s t g).toFun x = y := by
  have he := tubeMap_injOn K
    (sourceCover_mem_tube K n (fullChartDomain_lift K s hx))
    (sourceCover_mem_tube K n (fullChartDomain_lift K t hy)) h
  obtain ⟨g,hg⟩ := (normalCover_fibres_zmod n hn ((fullChart s).symm x).2
    ((fullChart t).symm y).2).mp (congrArg Prod.snd he).symm
  have hfirst : ((fullChart s).symm x).1 = ((fullChart t).symm y).1 := by
    simpa only [tubeSourceCover] using congrArg (fun q : Source => q.1) he
  have hr : sourceRotation (deckRoot n hn g) ((fullChart s).symm x) =
      (fullChart t).symm y := by
    apply Prod.ext
    · exact hfirst
    · exact hg
  refine ⟨g, ?_, ?_⟩
  · refine ⟨⟨hx.1, mem_univ _, ?_⟩, hx⟩
    change sourceRotation (deckRoot n hn g) ((fullChart s).symm x) ∈ (fullChart t).source
    rw [hr]
    exact (fullChart t).map_target hy.1
  · change fullChart t (sourceRotation (deckRoot n hn g) ((fullChart s).symm x)) = y
    rw [hr, (fullChart t).right_inv hy.1]

theorem fullRegular_lift (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (p : Complement K) (x y : E3) (hx : x ∈ fullChartDomain K s)
    (hy : y ∈ (regularChart K p).target)
    (h : fullProjection K n s x = regularProjection K p y) :
    x ∈ mixedDomain K n s p ∧ (fullRegularArrow K n hn s p).toFun x = y := by
  have hy' : y ∈ (regularProjectionPartial K p).source := by
    rwa [regularProjectionPartial_source]
  have hx0 : (splitModel x).2 ≠ 0 := by
    intro hz
    have ha : fullProjection K n s x = K ((fullChart s).symm x).1 := by
      simp only [fullProjection, fullChart_symm_apply, tubeSourceCover, hz,
        normalCover_zero, tubeMap_zero]
    exact ((regularChart K p).symm y).property ⟨_, ha.symm.trans h⟩
  constructor
  · refine ⟨⟨hx,hx0⟩, ?_⟩
    change fullProjection K n s x ∈ (regularProjectionPartial K p).target
    rw [h, ← regularProjectionPartial_apply]
    exact (regularProjectionPartial K p).map_source hy'
  · change (regularProjectionPartial K p).symm (fullProjection K n s x) = y
    rw [h, ← regularProjectionPartial_apply]
    exact (regularProjectionPartial K p).left_inv hy'

/-- Every actual pair of points over the same physical point is joined by
one retained tagged arrow. This includes every mixed inverse branch and
every deck-related lift at the axis, so no physical overlap is omitted. -/
theorem taggedAtlas_lift_complete (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i j : (taggedAtlas K n hn).Chart) (x y : E3)
    (hx : x ∈ (taggedAtlas K n hn).domain i)
    (hy : y ∈ (taggedAtlas K n hn).domain j)
    (h : (taggedAtlas K n hn).projection i x = (taggedAtlas K n hn).projection j y) :
    ∃ a : (taggedAtlas K n hn).Arrow,
      (taggedAtlas K n hn).sourceChart a = i ∧
      (taggedAtlas K n hn).targetChart a = j ∧
      x ∈ (taggedAtlas K n hn).arrowDomain a ∧
      (taggedAtlas K n hn).arrow a x = y := by
  cases i with
  | inl s =>
    cases j with
    | inl t =>
      obtain ⟨g,hg,he⟩ := fullFull_lift K n hn s t x y hx hy h
      exact ⟨.full s t g, rfl, rfl, hg, he⟩
    | inr p =>
      obtain ⟨hd,he⟩ := fullRegular_lift K n hn s p x y hx hy h
      exact ⟨.outward s p, rfl, rfl, hd, he⟩
  | inr p =>
    cases j with
    | inl s =>
      obtain ⟨hd,he⟩ := fullRegular_lift K n hn s p y x hy hx h.symm
      refine ⟨.inward s p y hd, rfl, rfl, ?_, ?_⟩
      · rw [← he]
        exact inverseArrowAt_mem (fullRegularArrow K n hn s p) y hd
      · rw [← he]
        exact inverseArrowAt_apply (fullRegularArrow K n hn s p) y hd
    | inr q =>
      obtain ⟨hd,he⟩ := regularRegular_lift K n p q x y hx hy h
      exact ⟨.regular p q, rfl, rfl, hd, he⟩

theorem fullChart_target (s : Circle) : (fullChart s).target = univ := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have h : (longitudeChart s).target = univ := by
    change (stereographic' (E := ℂ) 1 (-s)).target = univ
    simp
  ext x
  rw [mem_fullChart_target, h]
  simp

theorem fullChart_symm_contMDiff (s : Circle) :
    ContMDiff 𝓘(ℝ,E3) sourceModel ∞ (fullChart s).symm := by
  rw [← contMDiffOn_univ, ← fullChart_target s]
  exact fullChart_symm_contMDiffOn s

end KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas
