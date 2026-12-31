import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
M462 SOURCE-ONLY private fragment. No Lean/import/printer/probe execution.
The carrier is the EXISTING product topology on Sigma x Ici 0. This file constructs
actual local halfspace charts on that product, not charts on an already identified W.
E2 is definitionally the existing C1 SurfaceLocalGeometry.Plane (line 22).
Every later physical-collar/W identification is a separate actual geometric duty.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0304SigmaProductBoundaryManifold

universe u

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev NonnegativeRay := Set.Ici (0 : ℝ)

/-- The radial coordinate is coordinate ZERO, followed by the two Sigma coordinates.
This is a continuous linear equivalence; it is not asserted to preserve the product norm. -/
private def radialFirstLinear : (E2 × ℝ) ≃L[ℝ] E3 :=
  (ContinuousLinearEquiv.prodComm ℝ E2 ℝ).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ))).trans
      ((Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)).trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm))

private theorem radialFirstLinear_zero (q : E2 × ℝ) :
    radialFirstLinear q 0 = q.2 := by
  simp [radialFirstLinear]

private theorem radialFirstLinear_succ (q : E2 × ℝ) (j : Fin 2) :
    radialFirstLinear q j.succ = q.1 j := by
  simp [radialFirstLinear]

private theorem radialFirstLinear_symm_radial (z : E3) :
    (radialFirstLinear.symm z).2 = z 0 := by
  calc
    (radialFirstLinear.symm z).2 = radialFirstLinear (radialFirstLinear.symm z) 0 :=
      (radialFirstLinear_zero _).symm
    _ = z 0 := congrArg (fun y : E3 => y 0) (radialFirstLinear.apply_symm_apply z)

private theorem radialFirstLinear_symm_tangential (z : E3) (j : Fin 2) :
    (radialFirstLinear.symm z).1 j = z j.succ := by
  calc
    (radialFirstLinear.symm z).1 j = radialFirstLinear (radialFirstLinear.symm z) j.succ :=
      (radialFirstLinear_succ _ j).symm
    _ = z j.succ :=
      congrArg (fun y : E3 => y j.succ) (radialFirstLinear.apply_symm_apply z)

/-- Restriction of the ACTUAL linear reindexing, with inherited subtype/product topology. -/
private def productHalfspaceHomeomorph : (E2 × NonnegativeRay) ≃ₜ EuclideanHalfSpace 3 where
  toFun q := ⟨radialFirstLinear (q.1, q.2.val), by
    rw [radialFirstLinear_zero]
    exact q.2.property⟩
  invFun z := ((radialFirstLinear.symm z.val).1,
    ⟨(radialFirstLinear.symm z.val).2, by
      rw [radialFirstLinear_symm_radial]
      exact z.property⟩)
  left_inv q := by
    have h := radialFirstLinear.symm_apply_apply (q.1, q.2.val)
    apply Prod.ext
    · change (radialFirstLinear.symm (radialFirstLinear (q.1, q.2.val))).1 = q.1
      exact congrArg (fun v : E2 × ℝ => v.1) h
    · apply Subtype.ext
      change (radialFirstLinear.symm (radialFirstLinear (q.1, q.2.val))).2 = q.2.val
      exact congrArg (fun v : E2 × ℝ => v.2) h
  right_inv z := by
    apply Subtype.ext
    change radialFirstLinear ((radialFirstLinear.symm z.val).1,
      (radialFirstLinear.symm z.val).2) = z.val
    exact radialFirstLinear.apply_symm_apply z.val
  continuous_toFun :=
    (radialFirstLinear.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
        (fun q => by
          change (0 : ℝ) ≤ radialFirstLinear (q.1, q.2.val) 0
          rw [radialFirstLinear_zero]
          exact q.2.property)
  continuous_invFun :=
    (continuous_fst.comp (radialFirstLinear.symm.continuous.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp
        (radialFirstLinear.symm.continuous.comp continuous_subtype_val)).subtype_mk
          (fun z => by
            change (0 : ℝ) ≤ (radialFirstLinear.symm z.val).2
            rw [radialFirstLinear_symm_radial]
            exact z.property))

private theorem productHalfspaceHomeomorph_radial (q : E2 × NonnegativeRay) :
    (productHalfspaceHomeomorph q).val 0 = q.2.val := by
  simpa only [productHalfspaceHomeomorph, Homeomorph.homeomorph_mk_coe,
    Equiv.coe_fn_mk] using radialFirstLinear_zero (q.1, q.2.val)

private theorem productHalfspaceHomeomorph_tangential (q : E2 × NonnegativeRay) (j : Fin 2) :
    (productHalfspaceHomeomorph q).val j.succ = q.1 j := by
  simpa only [productHalfspaceHomeomorph, Homeomorph.homeomorph_mk_coe,
    Equiv.coe_fn_mk] using radialFirstLinear_succ (q.1, q.2.val) j

section ActualSigmaChart

variable {Sigma : Type u} [TopologicalSpace Sigma]

/-- e is the actual given Sigma chart, on its original type/topology. No W/atlas provider. -/
private def sigmaHalfspaceChart (e : OpenPartialHomeomorph Sigma E2) :
    OpenPartialHomeomorph (Sigma × NonnegativeRay) (EuclideanHalfSpace 3) :=
  (e.prod (OpenPartialHomeomorph.refl NonnegativeRay)).transHomeomorph
    productHalfspaceHomeomorph

private theorem sigmaHalfspaceChart_source (e : OpenPartialHomeomorph Sigma E2)
    (q : Sigma × NonnegativeRay) :
    q ∈ (sigmaHalfspaceChart e).source ↔ q.1 ∈ e.source := by
  change (q.1 ∈ e.source ∧ q.2 ∈ (Set.univ : Set NonnegativeRay)) ↔ q.1 ∈ e.source
  simp

private theorem sigmaHalfspaceChart_target (e : OpenPartialHomeomorph Sigma E2)
    (y : EuclideanHalfSpace 3) :
    y ∈ (sigmaHalfspaceChart e).target ↔ (radialFirstLinear.symm y.val).1 ∈ e.target := by
  simp [sigmaHalfspaceChart, productHalfspaceHomeomorph,
    OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target]

private theorem sigmaHalfspaceChart_radial (e : OpenPartialHomeomorph Sigma E2)
    (q : Sigma × NonnegativeRay) :
    (sigmaHalfspaceChart e q).val 0 = q.2.val := by
  change (productHalfspaceHomeomorph (e q.1, q.2)).val 0 = q.2.val
  exact productHalfspaceHomeomorph_radial _

private theorem sigmaHalfspaceChart_tangential (e : OpenPartialHomeomorph Sigma E2)
    (q : Sigma × NonnegativeRay) (j : Fin 2) :
    (sigmaHalfspaceChart e q).val j.succ = e q.1 j := by
  change (productHalfspaceHomeomorph (e q.1, q.2)).val j.succ = e q.1 j
  exact productHalfspaceHomeomorph_tangential _ j

/-- This is the boundary of the Euclidean model RANGE, not a claimed intrinsic boundary of W. -/
private theorem sigmaHalfspaceChart_boundary_iff (e : OpenPartialHomeomorph Sigma E2)
    (q : Sigma × NonnegativeRay) :
    (𝓡∂ 3) (sigmaHalfspaceChart e q) ∈ frontier (Set.range (𝓡∂ 3)) ↔ q.2.val = 0 := by
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 = (sigmaHalfspaceChart e q).val 0) ↔ q.2.val = 0
  rw [sigmaHalfspaceChart_radial]
  exact eq_comm

private theorem sigmaHalfspaceChart_interior_iff (e : OpenPartialHomeomorph Sigma E2)
    (q : Sigma × NonnegativeRay) :
    (𝓡∂ 3) (sigmaHalfspaceChart e q) ∈ interior (Set.range (𝓡∂ 3)) ↔ 0 < q.2.val := by
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change (0 < (sigmaHalfspaceChart e q).val 0) ↔ 0 < q.2.val
  rw [sigmaHalfspaceChart_radial]

/-- The chart covers (p,r) for EVERY r>=0 whenever its actual base chart covers p. -/
private theorem actual_sigma_product_boundary_chart
    (e : OpenPartialHomeomorph Sigma E2) (p : Sigma) (hp : p ∈ e.source) :
    ∃ c : OpenPartialHomeomorph (Sigma × NonnegativeRay) (EuclideanHalfSpace 3),
      (∀ r : NonnegativeRay, (p,r) ∈ c.source) ∧
      (∀ q : Sigma × NonnegativeRay, q ∈ c.source ↔ q.1 ∈ e.source) ∧
      (∀ q : Sigma × NonnegativeRay, (c q).val 0 = q.2.val) ∧
      (∀ q : Sigma × NonnegativeRay,
        (𝓡∂ 3) (c q) ∈ frontier (Set.range (𝓡∂ 3)) ↔ q.2.val = 0) ∧
      (∀ q : Sigma × NonnegativeRay,
        (𝓡∂ 3) (c q) ∈ interior (Set.range (𝓡∂ 3)) ↔ 0 < q.2.val) := by
  refine ⟨sigmaHalfspaceChart e, ?_, sigmaHalfspaceChart_source e,
    sigmaHalfspaceChart_radial e, sigmaHalfspaceChart_boundary_iff e,
    sigmaHalfspaceChart_interior_iff e⟩
  intro r
  exact (sigmaHalfspaceChart_source e (p,r)).2 hp

/-- Actual product ChartedSpace from the EXISTING Sigma chart family and product topology.
This is only ChartedSpace DATA; an IsManifold (𝓡∂ 3) compatibility proof is NOT asserted. -/
private def sigmaProductHalfspaceChartedSpace [ChartedSpace E2 Sigma] :
    ChartedSpace (EuclideanHalfSpace 3) (Sigma × NonnegativeRay) where
  atlas := Set.range (fun p : Sigma => sigmaHalfspaceChart (chartAt E2 p))
  chartAt := fun q => sigmaHalfspaceChart (chartAt E2 q.1)
  mem_chart_source q :=
    (sigmaHalfspaceChart_source (chartAt E2 q.1) q).2 (mem_chart_source E2 q.1)
  chart_mem_atlas q := ⟨q.1, rfl⟩

/-- Only the physical FORMULA is defined; no injectivity or W-neighborhood assertion is hidden here. -/
private def physicalCollar (i nu : Sigma → E4) (q : Sigma × NonnegativeRay) : E4 :=
  i q.1 + q.2.val • nu q.1

private theorem physicalCollar_zero (i nu : Sigma → E4) (p : Sigma) :
    physicalCollar i nu (p, ⟨0, by simp only [NonnegativeRay, Set.mem_Ici, le_refl]⟩) = i p := by
  simp only [physicalCollar, zero_smul, add_zero]

/-- A full ambient extension in the THREE coordinate variables. Negative radial values are
allowed ONLY in this extension formula, not in the collar carrier. -/
private def physicalAmbientExtension (e : OpenPartialHomeomorph Sigma E2)
    (i nu : Sigma → E4) (z : E3) : E4 :=
  i (e.symm (radialFirstLinear.symm z).1) +
    (radialFirstLinear.symm z).2 • nu (e.symm (radialFirstLinear.symm z).1)

private theorem physicalCollar_chart_inverse_formula (e : OpenPartialHomeomorph Sigma E2)
    (i nu : Sigma → E4) (y : EuclideanHalfSpace 3) :
    physicalCollar i nu ((sigmaHalfspaceChart e).symm y) =
      i (e.symm (radialFirstLinear.symm y.val).1) +
        y.val 0 • nu (e.symm (radialFirstLinear.symm y.val).1) := by
  simp only [physicalCollar, sigmaHalfspaceChart, Function.comp_def,
    OpenPartialHomeomorph.transHomeomorph_symm_apply, OpenPartialHomeomorph.prod_symm_apply,
    OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    productHalfspaceHomeomorph, Homeomorph.homeomorph_mk_coe_symm,
    Equiv.coe_fn_symm_mk, id_eq, radialFirstLinear_symm_radial]

private theorem physicalCollar_chart_inverse_eq_extension (e : OpenPartialHomeomorph Sigma E2)
    (i nu : Sigma → E4) (y : EuclideanHalfSpace 3) :
    physicalCollar i nu ((sigmaHalfspaceChart e).symm y) =
      physicalAmbientExtension e i nu ((𝓡∂ 3) y) := by
  rw [physicalCollar_chart_inverse_formula]
  simp only [physicalAmbientExtension, modelWithCornersEuclideanHalfSpace_apply,
    radialFirstLinear_symm_radial]

/-- These are precise local smoothness duties of the ACTUAL embedding and ACTUAL inward vector.
They do not posit a desired boundary atlas, nor a global desired collar homeomorphism. -/
private theorem physicalAmbientExtension_contDiffOn (e : OpenPartialHomeomorph Sigma E2)
    (i nu : Sigma → E4)
    (hi : ContDiffOn ℝ ∞ (fun a : E2 => i (e.symm a)) e.target)
    (hnu : ContDiffOn ℝ ∞ (fun a : E2 => nu (e.symm a)) e.target) :
    ContDiffOn ℝ ∞ (physicalAmbientExtension e i nu)
      {z : E3 | (radialFirstLinear.symm z).1 ∈ e.target} := by
  have ht : ContDiff ℝ ∞ (fun z : E3 => (radialFirstLinear.symm z).1) :=
    radialFirstLinear.symm.contDiff.fst
  have hr : ContDiff ℝ ∞ (fun z : E3 => (radialFirstLinear.symm z).2) :=
    radialFirstLinear.symm.contDiff.snd
  have hi' : ContDiffOn ℝ ∞
      (fun z : E3 => i (e.symm (radialFirstLinear.symm z).1))
      {z : E3 | (radialFirstLinear.symm z).1 ∈ e.target} :=
    hi.comp ht.contDiffOn (fun _ hz => hz)
  have hnu' : ContDiffOn ℝ ∞
      (fun z : E3 => nu (e.symm (radialFirstLinear.symm z).1))
      {z : E3 | (radialFirstLinear.symm z).1 ∈ e.target} :=
    hnu.comp ht.contDiffOn (fun _ hz => hz)
  exact hi'.add (hr.contDiffOn.smul hnu')

private theorem actual_physical_boundary_parametrization
    (e : OpenPartialHomeomorph Sigma E2) (i nu : Sigma → E4)
    (hi : ContDiffOn ℝ ∞ (fun a : E2 => i (e.symm a)) e.target)
    (hnu : ContDiffOn ℝ ∞ (fun a : E2 => nu (e.symm a)) e.target) :
    ∃ F : E3 → E4,
      ContDiffOn ℝ ∞ F {z : E3 | (radialFirstLinear.symm z).1 ∈ e.target} ∧
      ∀ y ∈ (sigmaHalfspaceChart e).target,
        ((𝓡∂ 3) y) ∈ {z : E3 | (radialFirstLinear.symm z).1 ∈ e.target} ∧
        physicalCollar i nu ((sigmaHalfspaceChart e).symm y) = F ((𝓡∂ 3) y) := by
  refine ⟨physicalAmbientExtension e i nu, physicalAmbientExtension_contDiffOn e i nu hi hnu, ?_⟩
  intro y hy
  refine ⟨?_, physicalCollar_chart_inverse_eq_extension e i nu y⟩
  exact (sigmaHalfspaceChart_target e y).1 hy

/-!
M468 SOURCE-ONLY extension. The M462 declarations above are copied exactly except
for their enclosing namespace. The following helpers prove compatibility for the
SAME sigmaProductHalfspaceChartedSpace. No actual W/collar provider is introduced.
In particular, the copied M462 DATA-only constructor comment has its original scope:
this later extension, not that constructor, supplies the product IsManifold proof.
-/

private def halfspaceTransitionDomain (e d : OpenPartialHomeomorph Sigma E2) : Set E3 :=
  (𝓡∂ 3).symm ⁻¹'
      ((sigmaHalfspaceChart e).symm.trans (sigmaHalfspaceChart d)).source ∩
    Set.range (𝓡∂ 3)

private def halfspaceTransitionExtension (e d : OpenPartialHomeomorph Sigma E2)
    (z : E3) : E3 :=
  radialFirstLinear (((e.symm.trans d) (radialFirstLinear.symm z).1),
    (radialFirstLinear.symm z).2)

/-- This identity is used ONLY on the model range (radial coordinate >=0), including 0. -/
private theorem halfspace_model_symm_val (z : E3) (hz : z ∈ Set.range (𝓡∂ 3)) :
    ((𝓡∂ 3).symm z).val = z := by
  change (𝓡∂ 3) ((𝓡∂ 3).symm z) = z
  exact (𝓡∂ 3).right_inv hz

private theorem halfspaceTransition_tangential_mem
    (e d : OpenPartialHomeomorph Sigma E2) (z : E3)
    (hz : z ∈ halfspaceTransitionDomain e d) :
    (radialFirstLinear.symm z).1 ∈ (e.symm.trans d).source := by
  let y : EuclideanHalfSpace 3 := (𝓡∂ 3).symm z
  have hyval : y.val = z := halfspace_model_symm_val z hz.2
  have hmem : y ∈ (sigmaHalfspaceChart e).target ∧
      (sigmaHalfspaceChart e).symm y ∈ (sigmaHalfspaceChart d).source := by
    exact hz.1
  have he : (radialFirstLinear.symm y.val).1 ∈ e.target :=
    (sigmaHalfspaceChart_target e y).1 hmem.1
  have hd : ((sigmaHalfspaceChart e).symm y).1 ∈ d.source :=
    (sigmaHalfspaceChart_source d ((sigmaHalfspaceChart e).symm y)).1 hmem.2
  simp only [sigmaHalfspaceChart, Function.comp_def, OpenPartialHomeomorph.transHomeomorph_symm_apply,
    OpenPartialHomeomorph.prod_symm_apply, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, productHalfspaceHomeomorph,
    Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk, id_eq] at hd
  rw [hyval] at he hd
  change (radialFirstLinear.symm z).1 ∈ e.target ∧
    e.symm (radialFirstLinear.symm z).1 ∈ d.source
  exact ⟨he, hd⟩

/-- The full model-coordinate transition agrees with one ambient smooth extension on range I.
No equality or smoothness at negative ambient radial coordinates is assumed. -/
private theorem halfspaceTransition_eq_extension
    (e d : OpenPartialHomeomorph Sigma E2) (z : E3)
    (hz : z ∈ Set.range (𝓡∂ 3)) :
    (𝓡∂ 3) (((sigmaHalfspaceChart e).symm.trans (sigmaHalfspaceChart d))
        ((𝓡∂ 3).symm z)) = halfspaceTransitionExtension e d z := by
  let y : EuclideanHalfSpace 3 := (𝓡∂ 3).symm z
  have hyval : y.val = z := halfspace_model_symm_val z hz
  change (𝓡∂ 3) (((sigmaHalfspaceChart e).symm.trans (sigmaHalfspaceChart d)) y) =
    halfspaceTransitionExtension e d z
  simp only [modelWithCornersEuclideanHalfSpace_apply, OpenPartialHomeomorph.trans_apply,
    Function.comp_def, sigmaHalfspaceChart, OpenPartialHomeomorph.transHomeomorph_apply,
    OpenPartialHomeomorph.transHomeomorph_symm_apply, OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.prod_symm_apply, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, productHalfspaceHomeomorph,
    Homeomorph.homeomorph_mk_coe, Homeomorph.homeomorph_mk_coe_symm,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, id_eq]
  rw [hyval]
  simp only [halfspaceTransitionExtension, OpenPartialHomeomorph.trans_apply]

private theorem halfspaceTransitionExtension_contDiffOn
    (e d : OpenPartialHomeomorph Sigma E2)
    (hbase : ContDiffOn ℝ ∞ (e.symm.trans d) (e.symm.trans d).source) :
    ContDiffOn ℝ ∞ (halfspaceTransitionExtension e d)
      {z : E3 | (radialFirstLinear.symm z).1 ∈ (e.symm.trans d).source} := by
  have ht : ContDiff ℝ ∞ (fun z : E3 => (radialFirstLinear.symm z).1) :=
    radialFirstLinear.symm.contDiff.fst
  have hr : ContDiff ℝ ∞ (fun z : E3 => (radialFirstLinear.symm z).2) :=
    radialFirstLinear.symm.contDiff.snd
  have hT : ContDiffOn ℝ ∞
      (fun z : E3 => (e.symm.trans d) (radialFirstLinear.symm z).1)
      {z : E3 | (radialFirstLinear.symm z).1 ∈ (e.symm.trans d).source} :=
    hbase.comp ht.contDiffOn (fun _ hz => hz)
  exact radialFirstLinear.contDiff.fun_comp_contDiffOn (hT.prodMk hr.contDiffOn)

private theorem halfspaceTransition_contDiffOn
    (e d : OpenPartialHomeomorph Sigma E2)
    (hbase : ContDiffOn ℝ ∞ (e.symm.trans d) (e.symm.trans d).source) :
    ContDiffOn ℝ ∞
      (fun z : E3 => (𝓡∂ 3) (((sigmaHalfspaceChart e).symm.trans
        (sigmaHalfspaceChart d)) ((𝓡∂ 3).symm z)))
      (halfspaceTransitionDomain e d) := by
  have hF := halfspaceTransitionExtension_contDiffOn e d hbase
  have hsub : halfspaceTransitionDomain e d ⊆
      {z : E3 | (radialFirstLinear.symm z).1 ∈ (e.symm.trans d).source} := by
    intro z hz
    exact halfspaceTransition_tangential_mem e d z hz
  apply (hF.mono hsub).congr
  intro z hz
  exact halfspaceTransition_eq_extension e d z hz.2

/-- All actual preferred Sigma transitions are supplied by its EXISTING IsManifold instance. -/
private theorem sigma_preferred_transition_contDiffOn
    [ChartedSpace E2 Sigma] [IsManifold 𝓘(ℝ, E2) ∞ Sigma] (p q : Sigma) :
    ContDiffOn ℝ ∞ ((chartAt E2 p).symm.trans (chartAt E2 q))
      ((chartAt E2 p).symm.trans (chartAt E2 q)).source := by
  have hmem := IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (n := ∞) p)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (n := ∞) q)
  simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    using hmem.1

/-- The SAME constructed product ChartedSpace is now proved smooth with boundary.
The only smoothness input is the actual Sigma IsManifold instance; no desired
product compatibility/atlas/collar/W provider is an input. -/
private theorem actual_sigma_product_boundary_isManifold
    [ChartedSpace E2 Sigma] [IsManifold 𝓘(ℝ, E2) ∞ Sigma] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (Sigma × NonnegativeRay) :=
      sigmaProductHalfspaceChartedSpace
    IsManifold (𝓡∂ 3) ∞ (Sigma × NonnegativeRay) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (Sigma × NonnegativeRay) :=
    sigmaProductHalfspaceChartedSpace
  apply isManifold_of_contDiffOn (𝓡∂ 3) ∞ (Sigma × NonnegativeRay)
  intro e d he hd
  change e ∈ Set.range (fun p : Sigma => sigmaHalfspaceChart (chartAt E2 p)) at he
  change d ∈ Set.range (fun p : Sigma => sigmaHalfspaceChart (chartAt E2 p)) at hd
  rcases he with ⟨p, rfl⟩
  rcases hd with ⟨q, rfl⟩
  simpa only [halfspaceTransitionDomain, Function.comp_def] using
    halfspaceTransition_contDiffOn (chartAt E2 p) (chartAt E2 q)
      (sigma_preferred_transition_contDiffOn p q)

end ActualSigmaChart

/-! M473 public wrappers. Complete forall types use only literal public models.
The preserved private proofs supply these conclusions; no new W/provider input. -/

theorem sigma_product_boundary_manifold :
  ∀ (Sigma : Type u) [tSigma : TopologicalSpace Sigma]
  [cSigma : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sigma]
  [hSigma : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Sigma],
  ∃ cs3 : ChartedSpace (EuclideanHalfSpace 3) (Sigma × Set.Ici (0 : ℝ)),
    letI : ChartedSpace (EuclideanHalfSpace 3) (Sigma × Set.Ici (0 : ℝ)) := cs3
    IsManifold (𝓡∂ 3) ∞ (Sigma × Set.Ici (0 : ℝ)) ∧
    (∀ (x q : Sigma × Set.Ici (0 : ℝ)),
      q ∈ (chartAt (EuclideanHalfSpace 3) x).source ↔
        q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x.1).source) ∧
    (∀ (x q : Sigma × Set.Ici (0 : ℝ)),
      ((𝓡∂ 3) (chartAt (EuclideanHalfSpace 3) x q)) 0 = q.2.val) ∧
    (∀ (x q : Sigma × Set.Ici (0 : ℝ)) (j : Fin 2),
      ((𝓡∂ 3) (chartAt (EuclideanHalfSpace 3) x q)) j.succ =
        chartAt (EuclideanSpace ℝ (Fin 2)) x.1 q.1 j) ∧
    (∀ x : Sigma × Set.Ici (0 : ℝ),
      (𝓡∂ 3) (chartAt (EuclideanHalfSpace 3) x x) ∈
        frontier (Set.range (𝓡∂ 3)) ↔ x.2.val = 0) ∧
    (∀ x : Sigma × Set.Ici (0 : ℝ),
      (𝓡∂ 3) (chartAt (EuclideanHalfSpace 3) x x) ∈
        interior (Set.range (𝓡∂ 3)) ↔ 0 < x.2.val) := by
  intro Sigma tSigma cSigma hSigma
  let cs3 : ChartedSpace (EuclideanHalfSpace 3) (Sigma × Set.Ici (0 : ℝ)) :=
    sigmaProductHalfspaceChartedSpace
  refine ⟨cs3, ?_⟩
  letI : ChartedSpace (EuclideanHalfSpace 3) (Sigma × Set.Ici (0 : ℝ)) := cs3
  refine ⟨actual_sigma_product_boundary_isManifold, ?_, ?_, ?_, ?_, ?_⟩
  · intro x q
    exact sigmaHalfspaceChart_source (chartAt E2 x.1) q
  · intro x q
    exact sigmaHalfspaceChart_radial (chartAt E2 x.1) q
  · intro x q j
    exact sigmaHalfspaceChart_tangential (chartAt E2 x.1) q j
  · intro x
    exact sigmaHalfspaceChart_boundary_iff (chartAt E2 x.1) x
  · intro x
    exact sigmaHalfspaceChart_interior_iff (chartAt E2 x.1) x

theorem sigma_physical_boundary_parametrization :
  ∀ (Sigma : Type u) [tSigma : TopologicalSpace Sigma]
  (e : OpenPartialHomeomorph Sigma (EuclideanSpace ℝ (Fin 2)))
  (i nu : Sigma → EuclideanSpace ℝ (Fin 4))
  (hi : ContDiffOn ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 2) => i (e.symm a)) e.target)
  (hnu : ContDiffOn ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 2) => nu (e.symm a)) e.target),
  ∃ c : OpenPartialHomeomorph (Sigma × Set.Ici (0 : ℝ)) (EuclideanHalfSpace 3),
    (∀ q : Sigma × Set.Ici (0 : ℝ), q ∈ c.source ↔ q.1 ∈ e.source) ∧
    (∀ q : Sigma × Set.Ici (0 : ℝ), ((𝓡∂ 3) (c q)) 0 = q.2.val) ∧
    (∀ (q : Sigma × Set.Ici (0 : ℝ)) (j : Fin 2),
      ((𝓡∂ 3) (c q)) j.succ = e q.1 j) ∧
    ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4),
      ContDiffOn ℝ ∞ F
        {z : EuclideanSpace ℝ (Fin 3) |
          (WithLp.toLp 2 (fun j : Fin 2 => z j.succ) : EuclideanSpace ℝ (Fin 2)) ∈ e.target} ∧
      ∀ y ∈ c.target,
        ((𝓡∂ 3) y) ∈
          {z : EuclideanSpace ℝ (Fin 3) |
            (WithLp.toLp 2 (fun j : Fin 2 => z j.succ) : EuclideanSpace ℝ (Fin 2)) ∈ e.target} ∧
        (i ((c.symm y).1) + ((c.symm y).2.val) • nu ((c.symm y).1)) = F ((𝓡∂ 3) y) := by
  intro Sigma tSigma e i nu hi hnu
  obtain ⟨F, hF, hFormula⟩ := actual_physical_boundary_parametrization e i nu hi hnu
  have htail (z : E3) : (radialFirstLinear.symm z).1 =
      (WithLp.toLp 2 (fun j : Fin 2 => z j.succ) : E2) :=
    PiLp.ext (fun j => radialFirstLinear_symm_tangential z j)
  have hDomain : {z : E3 | (radialFirstLinear.symm z).1 ∈ e.target} =
      {z : E3 | (WithLp.toLp 2 (fun j : Fin 2 => z j.succ) : E2) ∈ e.target} := by
    ext z
    simp only [Set.mem_ofPred_eq, htail z]
  refine ⟨sigmaHalfspaceChart e, sigmaHalfspaceChart_source e, ?_, ?_, F, ?_, ?_⟩
  · intro q
    exact sigmaHalfspaceChart_radial e q
  · intro q j
    exact sigmaHalfspaceChart_tangential e q j
  · exact hDomain ▸ hF
  · intro y hy
    obtain ⟨hyDomain, hEq⟩ := hFormula y hy
    refine ⟨hDomain ▸ hyDomain, ?_⟩
    exact hEq


end KnotHolonomy.ProofExecution20261021.Task0304SigmaProductBoundaryManifold
