import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalRegularDiffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold ComplexConjugate InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform

variable {K : Representative}

/-- These are the ranges of the two actual differentials, not a chosen complement. -/
abbrev properTangentImage (d : ImmersedDisk K) (p : PuncturedSource d) :=
  LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap

abbrev immersedTangentImage (d : ImmersedDisk K) (p : PuncturedSource d) :=
  LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap

abbrev ProperNormal (d : ImmersedDisk K) (p : PuncturedSource d) :=
  TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ properTangentImage d p

abbrev ImmersedNormal (d : ImmersedDisk K) (p : PuncturedSource d) :=
  E4 ⧸ immersedTangentImage d p

abbrev blowdownDifferential (d : ImmersedDisk K) (p : PuncturedSource d) :=
  mvfderiv (𝓡∂ 4) (globalBlowdown d) (globalProperTransform d p)

private theorem opens_inclusion_bijective
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    (U : TopologicalSpace.Opens M) (z : U) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → M) z) := by
  have h := (IsImmersion.of_opens (I := 𝓡∂ 4) (n := ∞) U).mfderiv_injective (by simp) z
  exact ⟨h, LinearMap.surjective_of_injective
    (f := (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → M) z).toLinearMap) h⟩

private theorem regular_differential_bijective (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : globalBlowdown d q ∉ doubleImages d.map) :
    Bijective (mvfderiv (𝓡∂ 4) (globalBlowdown d) q) := by
  let U := globalRegularSource d
  let V := globalRegularTarget d
  let z : U := ⟨q, hq⟩
  let e := globalRegularDiffeomorph d
  let shell : PuncturedSpace d → E4 := Subtype.val
  let incl : V → PuncturedSpace d := Subtype.val
  let src : U → GlobalBlowup d := Subtype.val
  have hshell := (puncturedSpace_inclusion_immersion d).contMDiff
  have hsrc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ src := contMDiff_subtype_val
  have hincl : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ incl := contMDiff_subtype_val
  have hshellInj : Injective (mvfderiv (𝓡∂ 4) shell (incl (e z))) := by
    unfold mvfderiv
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (shell (incl (e z)))).injective.comp
      (((puncturedSpace_inclusion_immersion d).isDiffImmersionAt (by simp)
        (incl (e z))).mfderiv_injective)
  have hshellBij : Bijective (mvfderiv (𝓡∂ 4) shell (incl (e z))) :=
    ⟨hshellInj, LinearMap.surjective_of_injective
      (f := (mvfderiv (𝓡∂ 4) shell (incl (e z))).toLinearMap) hshellInj⟩
  have hde : Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) e z) := by
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe e (by simp)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) z).bijective
  have hfactor : globalBlowdown d ∘ src = ((shell ∘ incl) ∘ e) := by
    funext x
    change globalBlowdown d x.val = ((e x).val : E4)
    exact (congrArg (fun t : PuncturedSpace d => (t : E4))
      (globalRegularDiffeomorph_value d x)).symm
  have hleft := mvfderiv_comp z
    ((globalBlowdown_smooth d q).mdifferentiableAt (by simp))
    ((hsrc z).mdifferentiableAt (by simp))
  have hright := mvfderiv_comp z
    ((((hshell).comp hincl) (e z)).mdifferentiableAt (by simp))
    (e.mdifferentiable (by simp) z)
  have htarget := mvfderiv_comp (e z)
    ((hshell (incl (e z))).mdifferentiableAt (by simp))
    ((hincl (e z)).mdifferentiableAt (by simp))
  rw [hfactor, hright, htarget] at hleft
  apply (Function.Bijective.of_comp_iff
    (mvfderiv (𝓡∂ 4) (globalBlowdown d) q) (opens_inclusion_bijective U z)).mp
  change Bijective ((mvfderiv (𝓡∂ 4) (globalBlowdown d) (src z)).comp
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) src z))
  rw [← hleft]
  exact (hshellBij.comp (opens_inclusion_bijective V (e z))).comp hde

private theorem actual_blowdown_value (d : ImmersedDisk K) (p : PuncturedSource d) :
    globalBlowdown d (globalProperTransform d p) = d.map (p : E2) :=
  congrArg (fun z : PuncturedSpace d => (z : E4)) (globalProperTransform_blowdown d p)

private theorem physical_tangent_square (d : ImmersedDisk K) (p : PuncturedSource d) :
    (blowdownDifferential d p).comp
      (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p) =
    (fderiv ℝ d.map (p : E2)).comp
      (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p) := by
  have hlo := mvfderiv_comp p
    ((globalBlowdown_smooth d (globalProperTransform d p)).mdifferentiableAt (by simp))
    ((globalProperTransform_smooth d p).mdifferentiableAt (by simp))
  have hhi := mvfderiv_comp p
    ((d.smooth.differentiable (by simp) (p : E2)).mdifferentiableAt)
    ((puncturedSource_inclusion_smooth d p).mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv] at hhi
  rw [show globalBlowdown d ∘ globalProperTransform d =
    d.map ∘ (Subtype.val : PuncturedSource d → E2) from funext (actual_blowdown_value d)] at hlo
  exact hlo.symm.trans hhi

private theorem source_inclusion_surjective (d : ImmersedDisk K) (p : PuncturedSource d) :
    Surjective (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p) := by
  apply LinearMap.surjective_of_injective
    (f := (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p).toLinearMap)
  unfold mvfderiv
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E2)).injective.comp
    (((puncturedSource_inclusion_immersion d).isDiffImmersionAt (by simp) p).mfderiv_injective)

private theorem blowdown_maps_actual_tangent_range (d : ImmersedDisk K) (p : PuncturedSource d) :
    (properTangentImage d p).map (blowdownDifferential d p).toLinearMap =
      immersedTangentImage d p := by
  ext v
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p a,
      (congrArg (fun L => L a) (physical_tangent_square d p)).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := source_inclusion_surjective d p a
    refine ⟨_, ⟨b, rfl⟩, ?_⟩
    exact (congrArg (fun L => L b) (physical_tangent_square d p)).trans
      (congrArg (fderiv ℝ d.map (p : E2)) hb)

private def tangentEquiv (d : ImmersedDisk K) (p : PuncturedSource d)
    (hp : d.map (p : E2) ∉ doubleImages d.map) :
    TangentSpace (𝓡∂ 4) (globalProperTransform d p) ≃ₗ[ℝ] E4 :=
  LinearEquiv.ofBijective (blowdownDifferential d p).toLinearMap
    (regular_differential_bijective d (globalProperTransform d p)
      (by simpa only [actual_blowdown_value d p] using hp))

/-- The equivalence induced by the original ambient blowdown differential. -/
def normalBlowdown (d : ImmersedDisk K) (p : PuncturedSource d)
    (hp : d.map (p : E2) ∉ doubleImages d.map) : ProperNormal d p ≃L[ℝ] ImmersedNormal d p := by
  letI : IsClosed (properTangentImage d p : Set (TangentSpace (𝓡∂ 4) (globalProperTransform d p))) :=
    (properTangentImage d p).closed_of_finiteDimensional
  letI : IsClosed (immersedTangentImage d p : Set E4) :=
    (immersedTangentImage d p).closed_of_finiteDimensional
  exact (Submodule.Quotient.equiv (properTangentImage d p) (immersedTangentImage d p)
    (tangentEquiv d p hp) (blowdown_maps_actual_tangent_range d p)).toContinuousLinearEquiv

abbrev positiveVector (d : ImmersedDisk K) (p : PuncturedSource d) :=
  (Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d))
    (p : E2) (basis2 0)

/-- Pointwise pullback on the whole actual regular locus. No bundle topology is asserted. -/
def actualPositiveNormal (d : ImmersedDisk K) (p : PuncturedSource d)
    (hp : d.map (p : E2) ∉ doubleImages d.map) : ProperNormal d p :=
  (normalBlowdown d p hp).symm ((immersedTangentImage d p).mkQ (positiveVector d p))

theorem the_regular_normal_blowdown_reads_the_original_differential_and_positive_vector :
    ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d)
      (hp : d.map (p : E2) ∉ doubleImages d.map),
    (∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      normalBlowdown d p hp ((properTangentImage d p).mkQ v) =
        (immersedTangentImage d p).mkQ (blowdownDifferential d p v)) ∧
    normalBlowdown d p hp (actualPositiveNormal d p hp) =
      (immersedTangentImage d p).mkQ (positiveVector d p) ∧
    actualPositiveNormal d p hp ≠ 0 := by
  intro K d p hp
  classical
  refine ⟨fun _ => rfl, (normalBlowdown d p hp).apply_symm_apply _, ?_⟩
  intro hz
  have hn : (immersedTangentImage d p).mkQ (positiveVector d p) = 0 := by
    rw [← (normalBlowdown d p hp).apply_symm_apply
      ((immersedTangentImage d p).mkQ (positiveVector d p))]
    change normalBlowdown d p hp (actualPositiveNormal d p hp) = 0
    rw [hz, map_zero]
  have ht := (Submodule.Quotient.mk_eq_zero (p := immersedTangentImage d p)).mp hn
  let H := original_immersed_disk_has_its_actual_positive_radial_normal_frame d
  let R := Classical.choose (Classical.choose_spec H)
  have hF := (Classical.choose_spec (Classical.choose_spec H)) (p : E2) p.property.1
  have ho := (hF.2.2.1 (basis2 0))
  have hv : positiveVector d p = 0 :=
    inner_self_eq_zero.mp (((immersedTangentImage d p).mem_orthogonal _).mp ho _ ht)
  have hread := hF.2.2.2.1 (basis2 0)
  change R (p : E2) (positiveVector d p) = basis2 0 at hread
  rw [hv, map_zero] at hread
  have hz' := congrArg (fun v : E2 => v 0) hread
  simp [basis2] at hz'

abbrev branchChart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :=
  ((sheetComplexChart b).subtypeRestr ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
    (globalLocalSiteInclusion_isOpenEmbedding d y)

abbrev branchOrder (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans
    ((sheetFiberCorrection (disjointDoublePointSites d y) b).prodCongr
      (sheetFiberCorrection (disjointDoublePointSites d y) b))

abbrev orderedBranchInverse (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :=
  fun q : ℂ × ℂ => (branchChart d y b).symm (branchOrder d y b q)

abbrev branchTarget (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :=
  fun q : ℂ × ℂ => normalizedSiteChart (disjointDoublePointSites d y)
    (complexFour (if b then branchOrder d y b q else q))

abbrev branchNumerator (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :=
  fun u : ℂ => ((fderiv ℝ (branchTarget d y b) (u, 0)).inverse
    (positiveVector d ((sourceSheetComplexChart d y b).symm u))).2

private theorem ordered_inverse_mdifferentiable (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (orderedBranchInverse d y b) (u, 0) := by
  let c := sourceSheetComplexChart d y b
  let e := branchChart d y b
  let a := branchOrder d y b
  let p := c.symm u
  let x := properTransformSheetLocal d (y, b) ⟨p, c.map_target hu⟩
  let loc := (sheetComplexChart b).subtypeRestr ⟨globalExceptionalLocal d y (northSphere 0)⟩
  have hx : x ∈ loc.source := by
    simp only [loc, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
    change siteSourceLift (disjointDoublePointSites d y) b (p : E2) ∈ (sheetComplexChart b).source
    exact siteSourceLift_mem_sheetComplexChart _ b (p : E2)
  have hval : loc x = a (u, 0) := by
    change sheetComplexChart b (siteSourceLift (disjointDoublePointSites d y) b (p : E2)) = a (u, 0)
    rw [sheetComplexChart_siteSourceLift]
    have hcu : siteSheetCoordinate (disjointDoublePointSites d y) b (p : E2) = u := c.right_inv hu
    rw [hcu]
    change (0, sheetFiberCorrection (disjointDoublePointSites d y) b u) =
      (sheetFiberCorrection (disjointDoublePointSites d y) b 0,
        sheetFiberCorrection (disjointDoublePointSites d y) b u)
    rw [map_zero]
  have htar : a (u, 0) ∈ loc.target := by
    rw [← hval]
    exact loc.map_source hx
  have ha : sheetComplexChart b ∈ atlas (ℂ × ℂ) LocalBlowup := by
    change sheetComplexChart b ∈ ({northBlowupChart, southBlowupChart} : Set _)
    cases b <;> simp [sheetComplexChart]
  have hloc : loc ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ (globalLocalOpen d y) :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas ha ⟨globalExceptionalLocal d y (northSphere 0)⟩
  have hchange : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞
      (id : globalLocalOpen d y → globalLocalOpen d y) := by
    apply (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
    have hval' : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (Subtype.val : globalLocalOpen d y → LocalBlowup) := contMDiff_subtype_val
    exact localBlowup_model_forward_smooth.comp hval'
  have hlocinv : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ loc.symm (a (u, 0)) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hloc) _ htar).contMDiffAt (loc.open_target.mem_nhds htar)
  have hre : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e.symm (a (u, 0)) :=
    (((globalLocalSiteInclusion_smooth d y).comp hchange) (loc.symm (a (u, 0)))).comp _ hlocinv
  exact (hre.comp _ (a.contDiff.contMDiff (u, 0))).mdifferentiableAt (by simp)

/-- The actual ordered inverse chart differentiates to the same quotient class,
with exactly the inverse branch coefficient of the original positive frame. -/
theorem the_ordered_inverse_chart_reads_the_regular_positive_normal :
    ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
      (u : ℂ), u ∈ (sourceSheetComplexChart d y b).target → u ≠ 0 →
    let p := (sourceSheetComplexChart d y b).symm u
    let q := globalProperTransform d p
    let g := orderedBranchInverse d y b
    let G := globalBlowdown d ∘ g
    let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u, 0)
    ∀ (hp : d.map (p : E2) ∉ doubleImages d.map),
      g (u, 0) = q ∧
      (∀ v : ℂ × ℂ, blowdownDifferential d p (E v) = fderiv ℝ G (u, 0) v) ∧
      ∀ w : ℂ, (properTangentImage d p).mkQ (E (0, w)) = actualPositiveNormal d p hp ↔
        w = u⁻¹ * branchNumerator d y b u := by
  intro K d y b u hu hne p q g G E hp
  have hchart : g (u, 0) = q :=
    ((the_original_ordered_branch_blowdown_reads_its_physical_normal_differential d y b).2.2 u hu).1
  have hchain : ∀ v : ℂ × ℂ, blowdownDifferential d p (E v) = fderiv ℝ G (u, 0) v := by
    intro v
    have h := mvfderiv_comp_apply_of_eq (u, 0)
      ((globalBlowdown_smooth d q).mdifferentiableAt (by simp))
      (ordered_inverse_mdifferentiable d y b u hu) hchart v
    rw [mvfderiv_eq_fderiv] at h
    exact h.symm
  refine ⟨hchart, hchain, ?_⟩
  intro w
  have hN := the_regular_normal_blowdown_reads_the_original_differential_and_positive_vector d p hp
  have hM := (the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient d y b).2 u hu
  have hread : normalBlowdown d p hp ((properTangentImage d p).mkQ (E (0, w))) =
      (immersedTangentImage d p).mkQ (fderiv ℝ G (u, 0) (0, w)) :=
    (hN.1 (E (0, w))).trans
      (congrArg (fun z : E4 => (immersedTangentImage d p).mkQ z) (hchain (0, w)))
  have hcoeff :
      (immersedTangentImage d p).mkQ (fderiv ℝ G (u, 0) (0, w)) =
        (immersedTangentImage d p).mkQ (positiveVector d p) ↔
          w = u⁻¹ * branchNumerator d y b u :=
    hM.2.2.2.2.2.2 hne w
  constructor
  · intro heq
    exact hcoeff.mp (hread.symm.trans
      ((congrArg (fun ξ : ProperNormal d p => normalBlowdown d p hp ξ) heq).trans hN.2.1))
  · intro heq
    apply (normalBlowdown d p hp).injective
    exact hread.trans ((hcoeff.mpr heq).trans hN.2.1.symm)

/-- One regular quotient pullback with both its complete physical derivative
square and its exact coefficient in each original punctured branch. -/
theorem the_same_actual_global_regular_normal_is_read_on_both_original_branches :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let PT := fun p : PuncturedSource d =>
    LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
  let IT := fun p : PuncturedSource d =>
    LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
  let D := fun p : PuncturedSource d =>
    mvfderiv (𝓡∂ 4) (globalBlowdown d) (globalProperTransform d p)
  let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
  ∃ (L : ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
        (TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ PT p) ≃L[ℝ] (E4 ⧸ IT p))
    (S : ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
        TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ PT p),
    (∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
      (∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
        L p hp ((PT p).mkQ v) = (IT p).mkQ (D p v)) ∧
      L p hp (S p hp) = (IT p).mkQ (F (p : E2) (basis2 0)) ∧ S p hp ≠ 0) ∧
    ∀ (y : ActualDoublePoint d) (b : Bool) (u : ℂ),
      u ∈ (sourceSheetComplexChart d y b).target → u ≠ 0 →
      let s := disjointDoublePointSites d y
      let p := (sourceSheetComplexChart d y b).symm u
      let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
      let e := ((sheetComplexChart b).subtypeRestr
        ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
        (globalLocalSiteInclusion_isOpenEmbedding d y)
      let g := fun q : ℂ × ℂ => e.symm (A q)
      let C := fun q : ℂ × ℂ => normalizedSiteChart s (complexFour (if b then A q else q))
      let J := fderiv ℝ C (u, 0)
      let h := (J.inverse (F (p : E2) (basis2 0))).2
      let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u, 0)
      ∀ (hp : d.map (p : E2) ∉ doubleImages d.map),
        g (u, 0) = globalProperTransform d p ∧
        (∀ v : ℂ × ℂ, D p (E v) = fderiv ℝ (globalBlowdown d ∘ g) (u, 0) v) ∧
        ∀ w : ℂ, (PT p).mkQ (E (0, w)) = S p hp ↔ w = u⁻¹ * h := by
  intro K d PT IT D F
  exact ⟨normalBlowdown d, actualPositiveNormal d,
    the_regular_normal_blowdown_reads_the_original_differential_and_positive_vector d,
    the_ordered_inverse_chart_reads_the_regular_positive_normal d⟩

end KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
