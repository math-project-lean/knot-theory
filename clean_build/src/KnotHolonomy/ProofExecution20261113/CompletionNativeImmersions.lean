import KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
import KnotHolonomy.ProofExecution20261113.CompletionSourceSmoothAtlas
import KnotHolonomy.ProofExecution20261113.CompletionSourceCollarDiffeomorphisms
import KnotHolonomy.ProofExecution20261113.CompletionSurfaceTopology
import Mathlib.Geometry.Manifold.Immersion

/-! Incomplete, unregistered draft. No Lean execution or kernel verification. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology IsManifold
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix Classical
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open KnotHolonomy.ProofExecution20261113.CompletionSourceCollarDiffeomorphisms
namespace KnotHolonomy.ProofExecution20261113.CompletionNativeImmersions
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
private local instance unitS3_nonempty : Nonempty UnitS3 :=
  ((NormedSpace.sphere_nonempty (x := (0 : E4)) (r := 1)).mpr (by norm_num)).coe_sort
private local instance circle_nonempty : Nonempty Circle := ⟨Circle.exp 0⟩
run_cmd do let e ← IO.getStderr; e.putStrLn "B97:BEGIN:NOT_PASS"; e.flush

/-- A normal chart transported by an actual partial diffeomorphism and an
    actual product-to-Euclidean linear equivalence is a maximal chart. -/
private theorem productRechart_mem_maximalAtlas
    {E E' M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace M] [ChartedSpace (ModelProd E ℝ) M]
    [IsManifold ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) ∞ M]
    [TopologicalSpace X] [ChartedSpace E' X] [IsManifold 𝓘(ℝ, E') ∞ X]
    (σ : PartialDiffeomorph ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') M X ∞)
    (α : OpenPartialHomeomorph M (ModelProd E ℝ))
    (hα : α ∈ IsManifold.maximalAtlas ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) ∞ M)
    (L : (E × ℝ) ≃L[ℝ] E') :
    (σ.symm.toOpenPartialHomeomorph.trans
      (α.trans L.toHomeomorph.toOpenPartialHomeomorph)) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ X := by
  let I := (𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)
  let c := σ.symm.toOpenPartialHomeomorph.trans
    (α.trans L.toHomeomorph.toOpenPartialHomeomorph)
  have hL : ContMDiff I 𝓘(ℝ, E') ∞ (fun z : ModelProd E ℝ => L z) := by
    exact L.contDiff.contMDiff
  have hLinv : @ContMDiff ℝ _ E' _ _ E' _ 𝓘(ℝ, E') E' _ _
      (E × ℝ) _ _ (ModelProd E ℝ) _ I (ModelProd E ℝ) _
      (chartedSpaceSelf (ModelProd E ℝ)) ∞ (fun z : E' => L.symm z) := by
    dsimp only [I]
    rw [← modelWithCornersSelf_prod]
    unfold ModelProd
    change ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E × ℝ) ∞ (L.symm : E' → E × ℝ)
    exact L.symm.contDiff.contMDiff
  apply c.mem_maximalAtlas_of_contMDiffOn
  · have hcomp : ContMDiffOn 𝓘(ℝ, E') I ∞
        (fun z => α (σ.symm z)) c.source := by
      apply (contMDiffOn_of_mem_maximalAtlas hα).comp
        (σ.contMDiffOn_invFun.mono (by intro z hz; exact hz.1))
      intro z hz
      simpa [c, OpenPartialHomeomorph.trans_source] using hz.2
    have hfinal := hL.comp_contMDiffOn hcomp
    simpa [c, OpenPartialHomeomorph.trans_source, Function.comp_def,
      PartialDiffeomorph.symm, PartialDiffeomorph.toOpenPartialHomeomorph] using hfinal
  · have hcomp : ContMDiffOn 𝓘(ℝ, E') I ∞
        (fun z => α.symm (L.symm z)) c.target := by
      apply (contMDiffOn_symm_of_mem_maximalAtlas hα).comp hLinv.contMDiffOn
      intro z hz
      simpa [c, OpenPartialHomeomorph.trans_target] using hz.1
    have hfinal := σ.contMDiffOn_toFun.comp hcomp (by intro z hz; exact hz.2)
    simpa [c, OpenPartialHomeomorph.trans_source, Function.comp_def,
      PartialDiffeomorph.symm, PartialDiffeomorph.toOpenPartialHomeomorph] using hfinal



/-- The upstream model inclusion lemma is restricted to finite regularity;
    its actual chart proof also gives precisely the smooth case needed here. -/
private theorem model_immersion_infty
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) :
    IsImmersionOfComplement PUnit.{1} I (𝓘(ℝ, E)) ∞ I := by
  intro x
  exact IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
    (by fun_prop) (.prodUnique ..) (by simp [Function.comp_def, chartAt_self_eq])

private def boundaryLinear (m : ℕ) :
    (Model m × Model 1) ≃L[ℝ] Model (1 + m) :=
  (ContinuousLinearEquiv.prodComm ℝ (Model m) (Model 1)).trans
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := m)).symm

private theorem boundaryLinear_zero (m : ℕ) (u : Model m) (v : Model 1) :
    boundaryLinear m (u, v) 0 = v 0 := by
  rfl

private theorem boundaryLinear_symm_zero (m : ℕ) (y : Model (1 + m)) :
    ((boundaryLinear m).symm y).2 0 = y 0 := by
  have h := boundaryLinear_zero m ((boundaryLinear m).symm y).1
    ((boundaryLinear m).symm y).2
  simpa using h.symm

/-- Actual product model and the original native half-space, with the normal
    coordinate moved to index zero. No equality of product and Euclidean norms. -/
private def boundaryModelHomeomorph (m : ℕ) :
    ModelProd (Model m) (EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace (1 + m) where
  toFun z := ⟨boundaryLinear m (z.1, z.2.val), by
    simpa [boundaryLinear_zero] using z.2.property⟩
  invFun y := (((boundaryLinear m).symm y.val).1,
    ⟨((boundaryLinear m).symm y.val).2, by
      simpa [boundaryLinear_symm_zero] using y.property⟩)
  left_inv z := by
    apply Prod.ext
    · simpa using congrArg Prod.fst ((boundaryLinear m).symm_apply_apply (z.1, z.2.val))
    · apply Subtype.ext
      simpa using congrArg Prod.snd ((boundaryLinear m).symm_apply_apply (z.1, z.2.val))
  right_inv y := by
    apply Subtype.ext
    exact (boundaryLinear m).apply_symm_apply y.val
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem boundaryModel_embed (m : ℕ) :
    (𝓡∂ (1 + m)) ∘ boundaryModelHomeomorph m =
      boundaryLinear m ∘ ((𝓡 m).prod (𝓡∂ 1)) := by
  funext z
  rfl

private theorem boundaryModel_embed_symm (m : ℕ) :
    ((𝓡 m).prod (𝓡∂ 1)) ∘ (boundaryModelHomeomorph m).symm =
      (boundaryLinear m).symm ∘ (𝓡∂ (1 + m)) := by
  funext z
  rfl

private theorem boundaryModel_smooth (m : ℕ) :
    ContMDiff ((𝓡 m).prod (𝓡∂ 1)) (𝓡∂ (1 + m)) ∞ (boundaryModelHomeomorph m) := by
  apply (ContMDiff.iff_comp_isImmersionOfComplement (model_immersion_infty (𝓡∂ (1 + m)))).2
  refine ⟨(boundaryModelHomeomorph m).continuous, ?_⟩
  rw [boundaryModel_embed]
  exact (boundaryLinear m).contDiff.contMDiff.comp ((𝓡 m).prod (𝓡∂ 1)).contMDiff

private theorem boundaryModel_symm_smooth (m : ℕ) :
    ContMDiff (𝓡∂ (1 + m)) ((𝓡 m).prod (𝓡∂ 1)) ∞ (boundaryModelHomeomorph m).symm := by
  apply (ContMDiff.iff_comp_isImmersionOfComplement
    (model_immersion_infty ((𝓡 m).prod (𝓡∂ 1)))).2
  refine ⟨(boundaryModelHomeomorph m).symm.continuous, ?_⟩
  rw [boundaryModel_embed_symm]
  exact (boundaryLinear m).symm.contDiff.contMDiff.comp (𝓡∂ (1 + m)).contMDiff

/-- A local diffeomorphism from a product model has the full strong normal
    form. The domain restriction is the actual source of the local witness. -/
private theorem productLocalDiffeomorph_strong
    {E E' M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace M] [ChartedSpace (ModelProd E ℝ) M]
    [IsManifold ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) ∞ M]
    [TopologicalSpace X] [ChartedSpace E' X] [IsManifold 𝓘(ℝ, E') ∞ X]
    (L : (E × ℝ) ≃L[ℝ] E') (f : M → X)
    (hf : IsLocalDiffeomorph ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ f) :
    IsImmersionOfComplement PUnit.{1} ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞ f := by
  intro x
  obtain ⟨σ, hxσ, hσ⟩ := hf x
  let a := chartAt (ModelProd E ℝ) x
  let D := a.source ∩ σ.source
  have hD : IsOpen D := a.open_source.inter σ.open_source
  have hxD : x ∈ D := ⟨mem_chart_source _ x, hxσ⟩
  let α := a.restr D
  have hα : α ∈ IsManifold.maximalAtlas ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) ∞ M :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hD
  let β := σ.symm.toOpenPartialHomeomorph.trans
    (α.trans L.toHomeomorph.toOpenPartialHomeomorph)
  have hβ := productRechart_mem_maximalAtlas σ α hα L
  let e := (ContinuousLinearEquiv.prodUnique ℝ (E × ℝ) PUnit.{1}).trans L
  refine IsImmersionAtOfComplement.mk_of_charts e α β ?_ ?_ hα hβ ?_ ?_
  · simpa [α, OpenPartialHomeomorph.restr_source' a D hD, hD.interior_eq] using ⟨hxD.1, hxD⟩
  · have hfx : f x = σ x := hσ hxσ
    rw [hfx]
    simp [β, OpenPartialHomeomorph.trans_source, hxσ, α,
      OpenPartialHomeomorph.restr_source' a D hD, hD.interior_eq, hxD, hxD.1]
  · intro z hz
    have hzD : z ∈ D := by
      exact (by simpa [α, OpenPartialHomeomorph.restr_source' a D hD, hD.interior_eq] using hz : z ∈ a.source ∩ D).2
    have hzσ : z ∈ σ.source := hzD.2
    have hfz : f z = σ z := hσ hzσ
    change f z ∈ β.source
    rw [hfz]
    simp [β, OpenPartialHomeomorph.trans_source, σ.toPartialEquiv.left_inv hzσ, hz, hzσ]
  · intro y hy
    have hyα : y ∈ α.target := by
      simpa [OpenPartialHomeomorph.extend_target, ModelWithCorners.prod,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hy
    let z := α.symm y
    have hz : z ∈ α.source := α.map_target hyα
    have hzD : z ∈ D := by
      exact (by simpa [α, OpenPartialHomeomorph.restr_source' a D hD, hD.interior_eq] using hz : z ∈ a.source ∩ D).2
    have hzσ : z ∈ σ.source := hzD.2
    have hyz : α z = y := α.right_inv hyα
    have hfz : f z = σ z := hσ hzσ
    have hinv : σ.symm (σ z) = z := σ.toPartialEquiv.left_inv hzσ
    change L (α (σ.symm (f z))) = L y
    rw [hfz, hinv, hyz]



/-- The actual original time coordinate and angular chart transported through
    the collar homeomorphism into the native half-space model. -/
private def collarNativeChart
    (m : ℕ) {X M : Type*} [TopologicalSpace X] [Nonempty X] [ChartedSpace (Model m) X]
    [TopologicalSpace M] {δ : ℝ} [Fact (0 < δ)]
    (c : X × CollarTime δ → M) (hc : IsOpenEmbedding c)
    (q : X × CollarTime δ) : OpenPartialHomeomorph M (EuclideanHalfSpace (1 + m)) :=
  (hc.toOpenPartialHomeomorph c).symm.trans
    ((chartAt (ModelProd (Model m) (EuclideanHalfSpace 1)) q).trans
      (boundaryModelHomeomorph m).toOpenPartialHomeomorph)

/-- Pointwise original-coordinate value of the transported native chart. -/
private theorem collarNativeChart_apply
    (m : ℕ) {X M : Type*} [TopologicalSpace X] [Nonempty X] [ChartedSpace (Model m) X]
    [TopologicalSpace M] {δ : ℝ} [Fact (0 < δ)]
    (c : X × CollarTime δ → M) (hc : IsOpenEmbedding c)
    (q w : X × CollarTime δ) :
    collarNativeChart m c hc q (c w) =
      boundaryModelHomeomorph m
        (chartAt (ModelProd (Model m) (EuclideanHalfSpace 1)) q w) := by
  simp [collarNativeChart, OpenPartialHomeomorph.trans_apply, hc.toOpenPartialHomeomorph_left_inv]


private def opensRetraction {M : Type*} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M) (q : U) (x : M) : U :=
  if hx : x ∈ U then ⟨x, hx⟩ else q

private theorem opensRetraction_smooth
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) (q : U) :
    ContMDiffAt I I ∞ (opensRetraction U q) q.val := by
  apply (ContMDiffAt.subtypeVal_comp_iff U (opensRetraction U q) q.val).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds q.property] with x hx
  change x ∈ U at hx
  simp [opensRetraction, hx]

/-- Maximality uses the actual collar diffeomorphism in both directions and
    the explicit product/native model comparison, including boundary points. -/
private theorem collarNativeChart_mem_maximalAtlas
    (m : ℕ) {X M : Type*} [TopologicalSpace X] [Nonempty X] [ChartedSpace (Model m) X]
    [IsManifold (𝓡 m) ∞ X]
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (1 + m)) M]
    [IsManifold (𝓡∂ (1 + m)) ∞ M] {δ : ℝ} [Fact (0 < δ)]
    (U : TopologicalSpace.Opens M)
    (C : Diffeomorph ((𝓡 m).prod (𝓡∂ 1)) (𝓡∂ (1 + m))
      (X × CollarTime δ) U ∞)
    (c : X × CollarTime δ → M) (hc : IsOpenEmbedding c)
    (hcC : ∀ w, (C w : M) = c w)
    (q : X × CollarTime δ) :
    collarNativeChart m c hc q ∈ IsManifold.maximalAtlas (𝓡∂ (1 + m)) ∞ M := by
  let P := chartAt (ModelProd (Model m) (EuclideanHalfSpace 1)) q
  let α := collarNativeChart m c hc q
  have hP := IsManifold.chart_mem_maximalAtlas
    (I := (𝓡 m).prod (𝓡∂ 1)) (n := ∞) q
  apply α.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    have hxrange : x ∈ range c := by
      have hx' := hx
      simp only [α, collarNativeChart, OpenPartialHomeomorph.trans_source] at hx'
      simpa using hx'.1
    obtain ⟨w, rfl⟩ := hxrange
    let z : U := C w
    let R := opensRetraction U z
    have hR := opensRetraction_smooth (𝓡∂ (1 + m)) U z
    have hcw : c w ∈ U := by rw [← hcC w]; exact (C w).property
    have hRz : R (c w) = z := by
      apply Subtype.ext
      simp [R, opensRetraction, hcw, z, hcC w]
    have hR' : ContMDiffAt (𝓡∂ (1 + m)) (𝓡∂ (1 + m)) ∞ R (c w) := by
      simpa [z, hcC w] using hR
    have hC := C.contMDiff_invFun.contMDiffAt.comp (c w) hR'
    have hCz : C.symm (R (c w)) = w := by rw [hRz]; exact C.left_inv w
    have hwP : w ∈ P.source := by
      simpa [P, α, collarNativeChart, OpenPartialHomeomorph.trans_source,
        hc.toOpenPartialHomeomorph_left_inv] using hx
    rw [← hCz] at hwP
    have hPc := (contMDiffAt_of_mem_maximalAtlas hP hwP).comp (c w) hC
    have hBc := (boundaryModel_smooth m).contMDiffAt.comp (c w) hPc
    apply ContMDiffAt.contMDiffWithinAt
    apply hBc.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds hcw] with y hy
    change y ∈ U at hy
    have hyR : R y = (⟨y, hy⟩ : U) := by
      apply Subtype.ext
      simp [R, opensRetraction, hy]
    have he : c (C.symm ⟨y, hy⟩) = y := by
      rw [← hcC]
      exact congrArg Subtype.val (C.apply_symm_apply ⟨y, hy⟩)
    simp only [Function.comp_apply, hyR]
    exact (congrArg α he).symm.trans
      (collarNativeChart_apply m c hc q (C.symm ⟨y, hy⟩))
  · intro y hy
    have hyP : (boundaryModelHomeomorph m).symm y ∈ P.target := by
      simpa [P, α, collarNativeChart, OpenPartialHomeomorph.trans_target] using hy
    have hB := (boundaryModel_symm_smooth m).contMDiffAt (x := y)
    have hPc := (contMDiffAt_symm_of_mem_maximalAtlas hP hyP).comp y hB
    have hCc := C.contMDiff_toFun.contMDiffAt.comp y hPc
    have hval := (contMDiff_subtype_val (U := U)).contMDiffAt.comp y hCc
    apply ContMDiffAt.contMDiffWithinAt
    apply hval.congr_of_eventuallyEq
    filter_upwards [α.open_target.mem_nhds hy] with z hz
    simp [α, collarNativeChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_apply, hcC]

/-- The original core at an interior point, using the actual B78 chart values
    and an actual open lift to the selected target atlas. -/
private theorem coreInterior_strong
    (n : ℕ) [NeZero n] {M X : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold (𝓡 n) ∞ X]
    (j : M → X) (hj : Continuous j)
    (x : M) (hx : (𝓡∂ n).IsInteriorPoint x)
    (hu : IsOpenEmbedding (fun p : InteriorManifoldCharting.InteriorCarrier n M => j p.val))
    (hchart : let P := InteriorManifoldCharting.interiorAtlasData n M; letI := P.charts;
      ∀ p : InteriorManifoldCharting.InteriorCarrier n M,
        (chartAt (Model n) p).lift_openEmbedding hu ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X) :
    IsImmersionAtOfComplement PUnit.{1} (𝓡∂ n) (𝓡 n) ∞ j x := by
  let P := InteriorManifoldCharting.interiorAtlasData n M
  letI := P.charts
  letI := P.manifold
  let p : InteriorManifoldCharting.InteriorCarrier n M := ⟨x, hx⟩
  let c := chartAt (Model n) p
  let a := chartAt (EuclideanHalfSpace n) x
  let D := (𝓡∂ n).interior M
  have hD : IsOpen D := (𝓡∂ n).isOpen_interior (n := ∞) (by simp)
  let α := a.restr D
  let β := c.lift_openEmbedding hu
  have hα : α ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hD
  have hβ : β ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X := hchart p
  have hxα : x ∈ α.source := by
    simpa [α, OpenPartialHomeomorph.restr_source' a D hD, hD.interior_eq] using
      (show x ∈ a.source ∩ D from ⟨mem_chart_source _ _, hx⟩)
  have hxβ : j x ∈ β.source := by
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨p, mem_chart_source _ _, rfl⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt hj.continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ (Model n) PUnit.{1}) α β hxα hxβ hα hβ ?_
  intro y hy
  let z := (α.extend (𝓡∂ n)).symm y
  have hz : z ∈ α.source := by simpa [z, OpenPartialHomeomorph.extend_source] using (α.extend (𝓡∂ n)).map_target hy
  have hzD : (𝓡∂ n).IsInteriorPoint z := by
    exact (by simpa [α, OpenPartialHomeomorph.restr_source' a D hD, hD.interior_eq] using hz : z ∈ a.source ∩ D).2
  have hza : z ∈ a.source := by
    exact (by simpa [α, OpenPartialHomeomorph.restr_source' a D hD, hD.interior_eq] using hz : z ∈ a.source ∩ D).1
  let q : InteriorManifoldCharting.InteriorCarrier n M := ⟨z, hzD⟩
  have hqc : q ∈ c.source := by rw [P.chart_source p]; exact hza
  have hcoord : c q = y := by
    rw [P.chart_apply p q]
    have h := (α.extend (𝓡∂ n)).right_inv hy
    simpa [α, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.restr_apply,
      extChartAt, z, q, p, a] using h
  change (β.extend (𝓡 n)) (j z) = _
  simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq]
  change β ((fun p : InteriorManifoldCharting.InteriorCarrier n M => j p.val) q) = y
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact hcoord

/- Scratch; no compilation. -/
private def boundarySignCoordinates (m : ℕ) :
    (Model m × Model 1) ≃L[ℝ] (Model m × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ (Model m)).prodCongr
    ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).trans (ContinuousLinearEquiv.neg ℝ))

private def boundaryNormalEquiv (m : ℕ)
    (L : (Model m × ℝ) ≃L[ℝ] Model (1 + m)) :
    (Model (1 + m) × PUnit.{1}) ≃L[ℝ] Model (1 + m) :=
  (ContinuousLinearEquiv.prodUnique ℝ (Model (1 + m)) PUnit.{1}).trans
    ((boundaryLinear m).symm.trans ((boundarySignCoordinates m).trans L))

private theorem boundaryNormalEquiv_apply (m : ℕ)
    (L : (Model m × ℝ) ≃L[ℝ] Model (1 + m))
    {δ : ℝ} (u : Model m) (r : CollarTime δ) :
    boundaryNormalEquiv m L (boundaryLinear m (u, (collarTimeCoordinate δ r).val), 0) =
      L (u, -(r : ℝ)) := by
  simp [boundaryNormalEquiv, boundarySignCoordinates, collarTimeCoordinate]


/- Scratch fragments, not imported or validated. Four original collar equations
   include zero; copied argument pattern from actual B79/B89 source. -/
private def negativeTime {K : Representative} (d : ImmersedDisk K)
    (t : CollarTime (globalCollarWidth d)) : Completion.SeamTime d :=
  ⟨-(t : ℝ), by change -globalCollarWidth d < -(t : ℝ); linarith [t.property.2]⟩

private theorem ambientOuter_collar_seam {K : Representative} (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    Completion.outerSeam d (w.1, negativeTime d w.2) =
      Completion.ambientCore d (globalOuterCollar d w) := by
  have ht : -((w.2 : CollarTime (globalCollarWidth d)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr w.2.property.1
  simp [Completion.outerSeam, negativeTime, Completion.compactSeamTime, ht]

private theorem ambientInner_collar_seam {K : Representative} (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (globalCollarWidth d)) :
    Completion.innerSeam d (w.1, negativeTime d w.2) =
      Completion.ambientCore d (globalInnerCollar d w) := by
  have ht : -((w.2 : CollarTime (globalCollarWidth d)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr w.2.property.1
  simp [Completion.innerSeam, negativeTime, Completion.compactSeamTime, ht]

private theorem surfaceOuter_collar_seam {K : Representative} (d : ImmersedDisk K)
    (w : Circle × CollarTime (globalCollarWidth d)) :
    Completion.outerSurfaceSeam d (w.1, negativeTime d w.2) =
      Completion.surfaceCore d (restrictedOuterSourceCollar d w) := by
  have ht : -((w.2 : CollarTime (globalCollarWidth d)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr w.2.property.1
  simp [Completion.outerSurfaceSeam, negativeTime, Completion.compactSeamTime, ht]

private theorem surfaceInner_collar_seam {K : Representative} (d : ImmersedDisk K)
    (w : Circle × CollarTime (globalCollarWidth d)) :
    Completion.innerSurfaceSeam d (w.1, negativeTime d w.2) =
      Completion.surfaceCore d (restrictedInnerSourceCollar d w) := by
  have ht : -((w.2 : CollarTime (globalCollarWidth d)) : ℝ) ≤ 0 :=
    neg_nonpos.mpr w.2.property.1
  simp [Completion.innerSurfaceSeam, negativeTime, Completion.compactSeamTime, ht]

private theorem ambientOriginalCore_cover {K : Representative} (d : ImmersedDisk K) (x : GlobalBlowup d) :
    (𝓡∂ 4).IsInteriorPoint x ∨ x ∈ globalOuterCollarOpen d ∨ x ∈ globalInnerCollarOpen d := by
  by_cases hi : (𝓡∂ 4).IsInteriorPoint x
  · exact Or.inl hi
  · have hb : x ∈ (𝓡∂ 4).boundary (GlobalBlowup d) := by
      change (𝓡∂ 4).IsBoundaryPoint x
      exact ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint x).mpr hi
    rw [global_boundary_collar_ends d] at hb
    rcases hb with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inr (Or.inl ⟨(s, globalCollarTimeZero d), hs⟩)
    · exact Or.inr (Or.inr ⟨(s, globalCollarTimeZero d), hs⟩)

private theorem surfaceOriginalCore_cover {K : Representative} (d : ImmersedDisk K) (x : PuncturedSource d) :
    (𝓡∂ 2).IsInteriorPoint x ∨ x ∈ outerRestrictedSourceOpen d ∨ x ∈ innerRestrictedSourceOpen d := by
  by_cases hi : (𝓡∂ 2).IsInteriorPoint x
  · exact Or.inl hi
  · have hb : x ∈ (𝓡∂ 2).boundary (PuncturedSource d) := by
      change (𝓡∂ 2).IsBoundaryPoint x
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).mpr hi
    rw [← source_boundary_parametrizations] at hb
    rcases hb with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inr (Or.inl ⟨(s, globalCollarTimeZero d), by simpa [restrictedOuterSourceCollar_zero] using hs⟩)
    · exact Or.inr (Or.inr ⟨(s, globalCollarTimeZero d), by simpa [restrictedInnerSourceCollar_zero] using hs⟩)

/- Scratch only, not imported or executed. -/

/-- The core collar at an arbitrary point of its original open range. Both the
    native boundary coordinate and signed seam time are literal parent values. -/
private theorem collarCore_strong
    {K : Representative} (d : ImmersedDisk K) (m : ℕ)
    {X M Y : Type*} [TopologicalSpace X] [Nonempty X] [ChartedSpace (Model m) X]
    [IsManifold (𝓡 m) ∞ X]
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (1 + m)) M]
    [IsManifold (𝓡∂ (1 + m)) ∞ M]
    [TopologicalSpace Y] [ChartedSpace (Model (1 + m)) Y]
    [IsManifold (𝓡 (1 + m)) ∞ Y]
    (U : TopologicalSpace.Opens M)
    (C : Diffeomorph ((𝓡 m).prod (𝓡∂ 1)) (𝓡∂ (1 + m))
      (X × CollarTime (globalCollarWidth d)) U ∞)
    (c : X × CollarTime (globalCollarWidth d) → M) (hc : IsOpenEmbedding c)
    (hcC : ∀ w, (C w : M) = c w)
    (j : M → Y) (hj : Continuous j)
    (b : X × Completion.SeamTime d → Y) (hb : IsOpenEmbedding b)
    (L : (Model m × ℝ) ≃L[ℝ] Model (1 + m))
    (hcollar : ∀ w, b (w.1, negativeTime d w.2) = j (c w))
    (hcharts : ∀ q : X × Completion.SeamTime d,
      ((chartAt (ModelProd (Model m) ℝ) q).trans L.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hb ∈
        IsManifold.maximalAtlas (𝓡 (1 + m)) ∞ Y)
    (x : M) (hx : x ∈ U) :
    IsImmersionAtOfComplement PUnit.{1} (𝓡∂ (1 + m)) (𝓡 (1 + m)) ∞ j x := by
  letI : Fact (0 < globalCollarWidth d) := ⟨(globalCollarWidth_properties d).1⟩
  let w := C.symm ⟨x, hx⟩
  let q := (w.1, negativeTime d w.2)
  let α₀ := collarNativeChart m c hc w
  let β := ((chartAt (ModelProd (Model m) ℝ) q).trans
    L.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hb
  have hxw : c w = x := by
    rw [← hcC]
    exact congrArg Subtype.val (C.apply_symm_apply ⟨x, hx⟩)
  have hxα : x ∈ α₀.source := by
    rw [← hxw]
    simp [α₀, collarNativeChart, OpenPartialHomeomorph.trans_source,
      hc.toOpenPartialHomeomorph_left_inv, mem_chart_source]
  have hxβ : j x ∈ β.source := by
    rw [← hxw, ← hcollar w, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨q, by simp [OpenPartialHomeomorph.trans_source, mem_chart_source], rfl⟩
  let D := α₀.source ∩ j ⁻¹' β.source
  have hD : IsOpen D := α₀.open_source.inter (hj.isOpen_preimage _ β.open_source)
  let α := α₀.restr D
  have hα₀ := collarNativeChart_mem_maximalAtlas m U C c hc hcC w
  have hα := restr_mem_maximalAtlas _ hα₀ hD
  have hβ := hcharts q
  have hxD : x ∈ D := ⟨hxα, hxβ⟩
  have hxα' : x ∈ α.source := by
    simp [α, OpenPartialHomeomorph.restr_source' α₀ D hD, hD.interior_eq, hxD, hxα]
  refine IsImmersionAtOfComplement.mk_of_charts (boundaryNormalEquiv m L) α β
    hxα' hxβ hα hβ ?_ ?_
  · intro z hz
    have hzD : z ∈ D :=
      (by simpa [α, OpenPartialHomeomorph.restr_source' α₀ D hD, hD.interior_eq] using hz :
        z ∈ α₀.source ∩ D).2
    exact hzD.2
  · intro y hy
    let z := (α.extend (𝓡∂ (1 + m))).symm y
    have hz : z ∈ α.source := by simpa [z, OpenPartialHomeomorph.extend_source] using (α.extend (𝓡∂ (1 + m))).map_target hy
    have hzD : z ∈ D :=
      (by simpa [α, OpenPartialHomeomorph.restr_source' α₀ D hD, hD.interior_eq] using hz :
        z ∈ α₀.source ∩ D).2
    have hzrange : z ∈ range c := by
      have hzα := hzD.1
      simp only [α₀, collarNativeChart, OpenPartialHomeomorph.trans_source] at hzα
      simpa using hzα.1
    obtain ⟨v, hv⟩ := hzrange
    have hzv : z = c v := hv.symm
    have hyv : y = (𝓡∂ (1 + m)) (α₀ (c v)) := by
      have h := (α.extend (𝓡∂ (1 + m))).right_inv hy
      simpa [z, α, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.restr_apply, ← hzv] using h.symm
    change (β.extend (𝓡 (1 + m))) (j z) = _
    rw [hzv]
    rw [hyv, collarNativeChart_apply]
    have hchart : chartAt (ModelProd (Model m) (EuclideanHalfSpace 1)) w v =
        (chartAt (Model m) w.1 v.1, collarTimeCoordinate (globalCollarWidth d) v.2) := by
      change (chartAt (Model m) w.1 v.1,
        ((collarTimeCoordinate_isOpenEmbedding (globalCollarWidth d)).toOpenPartialHomeomorph
          (collarTimeCoordinate (globalCollarWidth d))) v.2) = _
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    rw [hchart]
    have hseam : j (c v) = b (v.1, negativeTime d v.2) := (hcollar v).symm
    change (β.extend (𝓡 (1 + m))) (j (c v)) = _
    rw [hseam]
    change β (b (v.1, negativeTime d v.2)) = _
    have hβval : β (b (v.1, negativeTime d v.2)) =
        L (chartAt (ModelProd (Model m) ℝ) q (v.1, negativeTime d v.2)) := by
      change ((chartAt (ModelProd (Model m) ℝ) q).trans
        L.toHomeomorph.toOpenPartialHomeomorph).lift_openEmbedding hb
          (b (v.1, negativeTime d v.2)) = _
      rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
      rfl
    rw [hβval]
    change L (chartAt (Model m) w.1 v.1, -(v.2 : ℝ)) =
      boundaryNormalEquiv m L
        (boundaryLinear m (chartAt (Model m) w.1 v.1, (collarTimeCoordinate (globalCollarWidth d) v.2).val), 0)
    exact (boundaryNormalEquiv_apply m L (chartAt (Model m) w.1 v.1) v.2).symm

set_option pp.universes true in
private theorem ambientCore_interior {K : Representative} (d : ImmersedDisk K)
    (x : GlobalBlowup d) (hx : (𝓡∂ 4).IsInteriorPoint x) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d;
    letI := A.charts; letI := A.manifold;
    IsImmersionAtOfComplement PUnit.{1} (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) x := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  apply coreInterior_strong 4 (Completion.ambientCore d)
    (completion_core_embeddings d).1.continuous x hx
    (CompletionAmbientSmoothAtlas.ambientInteriorMap_open d)
  let P := InteriorManifoldCharting.interiorAtlasData 4 (GlobalBlowup d)
  letI := P.charts
  dsimp only
  intro p
  change CompletionAmbientSmoothAtlas.coreInteriorChart d p ∈
    IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d)
  exact A.core_charts p

set_option pp.universes true in
private theorem surfaceCore_interior {K : Representative} (d : ImmersedDisk K)
    (x : PuncturedSource d) (hx : (𝓡∂ 2).IsInteriorPoint x) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d;
    letI := S.charts; letI := S.manifold;
    IsImmersionAtOfComplement PUnit.{1} (𝓡∂ 2) (𝓡 2) ∞ (Completion.surfaceCore d) x := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  apply coreInterior_strong 2 (Completion.surfaceCore d)
    (completion_core_embeddings d).2.1.continuous x hx
    (CompletionSourceSmoothAtlas.surfaceInteriorMap_open d)
  let P := InteriorManifoldCharting.interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  dsimp only
  intro p
  change CompletionSourceSmoothAtlas.coreInteriorChart d p ∈
    IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d)
  exact S.core_charts p


theorem ambientCore_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d; letI := A.charts; letI := A.manifold;
    IsImmersion (𝓡∂ 4) (𝓡 4) ∞ (Completion.ambientCore d) := by
  intro K d
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  letI : ChartedSpace (EuclideanHalfSpace (1 + 3)) (GlobalBlowup d) := inferInstanceAs (ChartedSpace (EuclideanHalfSpace 4) (GlobalBlowup d))
  letI : IsManifold (𝓡∂ (1 + 3)) ∞ (GlobalBlowup d) := inferInstanceAs (IsManifold (𝓡∂ 4) ∞ (GlobalBlowup d))
  apply IsImmersionOfComplement.isImmersion (F := PUnit.{1})
  intro x
  rcases ambientOriginalCore_cover d x with hi | ho | hi
  · exact ambientCore_interior d x hi
  · apply collarCore_strong (X := UnitS3) (M := GlobalBlowup d) (Y := Completion.Ambient d) d 3 (globalOuterCollarOpen d) (globalOuterCollarDiffeomorph d)
      (globalOuterCollar d) (globalOuterCollar_isOpenEmbedding d) ?_
      (Completion.ambientCore d) (completion_core_embeddings d).1.continuous
      (Completion.outerSeam d) (completion_seam_open_embeddings d).1
      CompletionAmbientSmoothAtlas.productToModel4 ?_ ?_ x ho
    · intro w; rfl
    · exact ambientOuter_collar_seam d
    · intro q
      simpa [CompletionAmbientSmoothAtlas.outerSeamChart] using A.outer_charts q
  · apply collarCore_strong (X := UnitS3) (M := GlobalBlowup d) (Y := Completion.Ambient d) d 3 (globalInnerCollarOpen d) (globalInnerCollarDiffeomorph d)
      (globalInnerCollar d) (globalInnerCollar_isOpenEmbedding d) ?_
      (Completion.ambientCore d) (completion_core_embeddings d).1.continuous
      (Completion.innerSeam d) (completion_seam_open_embeddings d).2.1
      CompletionAmbientSmoothAtlas.productToModel4 ?_ ?_ x hi
    · intro w; rfl
    · exact ambientInner_collar_seam d
    · intro q
      simpa [CompletionAmbientSmoothAtlas.innerSeamChart] using A.inner_charts q

theorem surfaceCore_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d; letI := S.charts; letI := S.manifold;
    IsImmersion (𝓡∂ 2) (𝓡 2) ∞ (Completion.surfaceCore d) := by
  intro K d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  letI : ChartedSpace (EuclideanHalfSpace (1 + 1)) (PuncturedSource d) := puncturedSource_chartedSpace d
  letI : IsManifold (𝓡∂ (1 + 1)) ∞ (PuncturedSource d) := puncturedSource_isManifold d
  apply IsImmersionOfComplement.isImmersion (F := PUnit.{1})
  intro x
  rcases surfaceOriginalCore_cover d x with hi | ho | hi
  · exact surfaceCore_interior d x hi
  · apply collarCore_strong (X := Circle) (M := PuncturedSource d) (Y := Completion.Surface d) d 1 (outerRestrictedSourceOpen d) (outerRestrictedSourceCollarDiffeomorph d)
      (restrictedOuterSourceCollar d) (restrictedOuterSourceCollar_isOpenEmbedding d) ?_
      (Completion.surfaceCore d) (completion_core_embeddings d).2.1.continuous
      (Completion.outerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.1
      CompletionSourceSmoothAtlas.productToModel2 ?_ ?_ x ho
    · intro w; rfl
    · exact surfaceOuter_collar_seam d
    · intro q
      simpa [CompletionSourceSmoothAtlas.outerSourceSeamChart] using S.outer_charts q
  · apply collarCore_strong (X := Circle) (M := PuncturedSource d) (Y := Completion.Surface d) d 1 (innerRestrictedSourceOpen d) (innerRestrictedSourceCollarDiffeomorph d)
      (restrictedInnerSourceCollar d) (restrictedInnerSourceCollar_isOpenEmbedding d) ?_
      (Completion.surfaceCore d) (completion_core_embeddings d).2.1.continuous
      (Completion.innerSurfaceSeam d) (completion_seam_open_embeddings d).2.2.2
      CompletionSourceSmoothAtlas.productToModel2 ?_ ?_ x hi
    · intro w; rfl
    · exact surfaceInner_collar_seam d
    · intro q
      simpa [CompletionSourceSmoothAtlas.innerSourceSeamChart] using S.inner_charts q

theorem outerSeam_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d; letI := A.charts; letI := A.manifold;
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerSeam d) := by
  intro K d
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact (productLocalDiffeomorph_strong CompletionAmbientSmoothAtlas.productToModel4
    (Completion.outerSeam d) A.outer_seam).isImmersion

theorem innerSeam_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d; letI := A.charts; letI := A.manifold;
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerSeam d) := by
  intro K d
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact (productLocalDiffeomorph_strong CompletionAmbientSmoothAtlas.productToModel4
    (Completion.innerSeam d) A.inner_seam).isImmersion

theorem outerOpenEnd_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d; letI := A.charts; letI := A.manifold;
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (Completion.outerOpenEnd d) := by
  intro K d
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact (productLocalDiffeomorph_strong CompletionAmbientSmoothAtlas.productToModel4
    (Completion.outerOpenEnd d) A.outer_end).isImmersion

theorem innerOpenEnd_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d; letI := A.charts; letI := A.manifold;
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (Completion.innerOpenEnd d) := by
  intro K d
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  exact (productLocalDiffeomorph_strong CompletionAmbientSmoothAtlas.productToModel4
    (Completion.innerOpenEnd d) A.inner_end).isImmersion

theorem outerSurfaceSeam_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d; letI := S.charts; letI := S.manifold;
    IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerSurfaceSeam d) := by
  intro K d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  exact (productLocalDiffeomorph_strong CompletionSourceSmoothAtlas.productToModel2
    (Completion.outerSurfaceSeam d) S.outer_seam).isImmersion

theorem innerSurfaceSeam_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d; letI := S.charts; letI := S.manifold;
    IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerSurfaceSeam d) := by
  intro K d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  exact (productLocalDiffeomorph_strong CompletionSourceSmoothAtlas.productToModel2
    (Completion.innerSurfaceSeam d) S.inner_seam).isImmersion

theorem outerOpenSurfaceEnd_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d; letI := S.charts; letI := S.manifold;
    IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ (Completion.outerOpenSurfaceEnd d) := by
  intro K d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  exact (productLocalDiffeomorph_strong CompletionSourceSmoothAtlas.productToModel2
    (Completion.outerOpenSurfaceEnd d) S.outer_end).isImmersion

theorem innerOpenSurfaceEnd_immersion : ∀ {K : Representative} (d : ImmersedDisk K),
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d; letI := S.charts; letI := S.manifold;
    IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ (Completion.innerOpenSurfaceEnd d) := by
  intro K d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  exact (productLocalDiffeomorph_strong CompletionSourceSmoothAtlas.productToModel2
    (Completion.innerOpenSurfaceEnd d) S.inner_end).isImmersion

run_cmd do let e ← IO.getStderr; e.putStrLn "B97:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionNativeImmersions
