import KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
import KnotHolonomy.ProofExecution20261113.CompletionSourceSmoothAtlas
import KnotHolonomy.ProofExecution20261113.CompletionSurfaceTopology
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalProperSmoothEmbedding
import Mathlib.Geometry.Manifold.Immersion

/-! Unregistered draft: no elaboration or kernel verification. -/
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

namespace KnotHolonomy.ProofExecution20261113.CompletionSurfaceSmoothEmbedding
run_cmd do let e ← IO.getStderr; e.putStrLn "B91:BEGIN:NOT_PASS"; e.flush

/-- Proof-local enlargement: the preferred charts stay fixed while the atlas
    becomes the old maximal atlas. This draft has not been elaborated. -/
private theorem interior_iff_of_mem_maximalAtlas
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {M : Type*} [TopologicalSpace M] [oldC : ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [oldMan : IsManifold I ∞ M]
    {e : OpenPartialHomeomorph M H} {x : M}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ e.source) :
    I.IsInteriorPoint x ↔ e.extend I x ∈ interior (e.extend I).target := by
  let oldMax := IsManifold.maximalAtlas I ∞ M
  let oldChart := chartAt H (M := M)
  have hchart : ∀ p, oldChart p ∈ oldMax := fun p =>
    IsManifold.chart_mem_maximalAtlas (I := I) p
  have hcompat : ∀ {a b : OpenPartialHomeomorph M H}, a ∈ oldMax → b ∈ oldMax →
      a.symm.trans b ∈ contDiffGroupoid ∞ I := by
    intro a b ha hb
    exact IsManifold.compatible_of_mem_maximalAtlas ha hb
  let newC : ChartedSpace H M := {
    atlas := oldMax
    chartAt := oldChart
    mem_chart_source := oldC.mem_chart_source
    chart_mem_atlas := hchart }
  letI : ChartedSpace H M := newC
  letI : HasGroupoid M (contDiffGroupoid ∞ I) := ⟨hcompat⟩
  letI : IsManifold I ∞ M := IsManifold.mk' I ∞ M
  have hnew : I.IsInteriorPoint x ↔ e.extend I x ∈ interior (e.extend I).target :=
    I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hx
  exact hnew
/-- The complement of an actual circle-in-three-dimensional-model normal form
    is two-dimensional; product time contributes a zero-dimensional factor. -/
private theorem complement_product_equiv_E2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : (Model 1 × F) ≃L[ℝ] Model 3) : Nonempty ((F × PUnit.{1}) ≃L[ℝ] E2) := by
  let j : F →ₗ[ℝ] Model 3 := e.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (Model 1) F)
  have hj : Function.Injective j := by
    intro x y h
    have hxy : (0, x) = ((0, y) : Model 1 × F) := e.injective h
    exact congrArg Prod.snd hxy
  letI : FiniteDimensional ℝ F := FiniteDimensional.of_injective j hj
  have hr := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hr
  have h1 : Module.finrank ℝ (Model 1) = 1 := by
    simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
  have h3 : Module.finrank ℝ (Model 3) = 3 := by
    simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have h2 : Module.finrank ℝ E2 = 2 := by
    simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have hF : Module.finrank ℝ F = 2 := by omega
  have hp : Module.finrank ℝ PUnit.{1} = 0 := Module.finrank_zero_of_subsingleton
  have heq : Module.finrank ℝ (F × PUnit.{1}) = Module.finrank ℝ E2 := by
    rw [Module.finrank_prod, hF, hp, h2]
  exact ⟨ContinuousLinearEquiv.ofFinrankEq heq⟩
/-- Product normal form at the actual signed-time model, with the original
    K and time and a fixed E2 complement. -/
private theorem outer_product_strong {K : Representative} (d : ImmersedDisk K) :
    IsImmersionOfComplement E2 Completion.surfaceEndModel Completion.ambientEndModel ∞
      (fun p : Circle × Completion.SeamTime d => (K p.1, p.2)) := by
  let hK := K.isImmersion
  let F := hK.complement
  let hfixed := hK.isImmersionOfComplement_complement
  let z : Circle := Classical.choice (inferInstance : Nonempty Circle)
  let e : (Model 1 × F) ≃L[ℝ] Model 3 := (hfixed z).equiv
  obtain ⟨eF⟩ := complement_product_equiv_E2 e
  have hid : IsImmersionOfComplement PUnit.{1} 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (@id (Completion.SeamTime d)) := IsImmersionOfComplement.id
  have hp := hfixed.prodMap hid
  have hp' := (IsImmersionOfComplement.congr_F eF).mp hp
  apply hp'.congr
  funext z; cases z; rfl

private theorem inner_product_strong {K : Representative} (d : ImmersedDisk K) :
    IsImmersionOfComplement E2 Completion.surfaceEndModel Completion.ambientEndModel ∞
      (fun p : Circle × Completion.SeamTime d => (unknotRepresentative p.1, p.2)) := by
  let hK := unknotRepresentative.isImmersion
  let F := hK.complement
  let hfixed := hK.isImmersionOfComplement_complement
  let z : Circle := Classical.choice (inferInstance : Nonempty Circle)
  let e : (Model 1 × F) ≃L[ℝ] Model 3 := (hfixed z).equiv
  obtain ⟨eF⟩ := complement_product_equiv_E2 e
  have hid : IsImmersionOfComplement PUnit.{1} 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (@id (Completion.SeamTime d)) := IsImmersionOfComplement.id
  have hp := hfixed.prodMap hid
  have hp' := (IsImmersionOfComplement.congr_F eF).mp hp
  apply hp'.congr
  funext z; cases z; rfl
/-- Exact linear change of model in the product normal form. -/
private def productNormalEquiv
    (e : ((Model 1 × ℝ) × E2) ≃L[ℝ] (Model 3 × ℝ)) :
    (Model 2 × E2) ≃L[ℝ] Model 4 :=
  (CompletionSourceSmoothAtlas.productToModel2.symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ E2)).trans
    (e.trans CompletionAmbientSmoothAtlas.productToModel4)

private theorem productNormalEquiv_apply_zero
    (e : ((Model 1 × ℝ) × E2) ≃L[ℝ] (Model 3 × ℝ)) (v : Model 1 × ℝ) :
    productNormalEquiv e (CompletionSourceSmoothAtlas.productToModel2 v, 0) =
      CompletionAmbientSmoothAtlas.productToModel4 (e (v, 0)) := by
  simp [productNormalEquiv]
/-- Exact open sets for the local source/target normal-form transport. -/
private theorem rechart_open_sets
    {M N X Y H G : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H] [TopologicalSpace G]
    (σ : OpenPartialHomeomorph M X) (τ : OpenPartialHomeomorph N Y)
    (α : OpenPartialHomeomorph M H) (β : OpenPartialHomeomorph N G)
    (g : M → N) (hg : Continuous g) :
    let D := σ.source ∩ α.source ∩ g ⁻¹' (τ.source ∩ β.source)
    IsOpen D ∧ IsOpen (σ '' D) ∧ IsOpen (τ.target ∩ τ.symm ⁻¹' β.source) := by
  let D := σ.source ∩ α.source ∩ g ⁻¹' (τ.source ∩ β.source)
  have hD : IsOpen D := (σ.open_source.inter α.open_source).inter
    (hg.isOpen_preimage _ (τ.open_source.inter β.open_source))
  have hDσ : D ⊆ σ.source := fun _ hx => hx.1.1
  have hU : IsOpen (σ '' D) := σ.isOpen_image_of_subset_source hD hDσ
  have hV : IsOpen (τ.target ∩ τ.symm ⁻¹' β.source) := by
    exact τ.symm.isOpen_inter_preimage β.open_source
  exact ⟨hD, hU, hV⟩

private theorem rechart_mapsTo
    {M N X Y H G : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H] [TopologicalSpace G]
    (σ : OpenPartialHomeomorph M X) (τ : OpenPartialHomeomorph N Y)
    (α : OpenPartialHomeomorph M H) (β : OpenPartialHomeomorph N G)
    (g : M → N) (f : X → Y)
    (hfg : ∀ a ∈ σ.source, g a ∈ τ.source → f (σ a) = τ (g a)) :
    let D := σ.source ∩ α.source ∩ g ⁻¹' (τ.source ∩ β.source)
    MapsTo f (σ '' D) (τ.target ∩ τ.symm ⁻¹' β.source) := by
  intro D x hx
  obtain ⟨a, ha, rfl⟩ := hx
  have hσ : a ∈ σ.source := ha.1.1
  have hτ : g a ∈ τ.source := ha.2.1
  have hβ : g a ∈ β.source := ha.2.2
  rw [hfg a hσ hτ]
  exact ⟨τ.map_source hτ, by simpa only [mem_preimage, τ.left_inv hτ] using hβ⟩
/-- Source and target charts are constructed from the actual partial
    homeomorphisms and actual original strong charts. -/
private def rechartDom
    {M X H : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace H]
    (σ : OpenPartialHomeomorph M X) (α : OpenPartialHomeomorph M H) (D : Set M) :
    OpenPartialHomeomorph X H := σ.symm.trans (α.restr D)

private def rechartCod
    {N Y G : Type*} [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace G]
    (τ : OpenPartialHomeomorph N Y) (β : OpenPartialHomeomorph N G) :
    OpenPartialHomeomorph Y G := τ.symm.trans β

private theorem rechartDom_source
    {M X H : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace H]
    (σ : OpenPartialHomeomorph M X) (α : OpenPartialHomeomorph M H) (D : Set M)
    (hD : IsOpen D) (hσ : D ⊆ σ.source) (hα : D ⊆ α.source) :
    (rechartDom σ α D).source = σ '' D := by
  ext x
  constructor
  · intro hx
    change x ∈ σ.symm.source ∧ σ.symm x ∈ (α.restr D).source at hx
    have ha : σ.symm x ∈ D := by
      rw [OpenPartialHomeomorph.restr_source' α D hD] at hx
      exact hx.2.2
    exact ⟨σ.symm x, ha, σ.right_inv hx.1⟩
  · rintro ⟨a, ha, rfl⟩
    change σ a ∈ σ.symm.source ∧ σ.symm (σ a) ∈ (α.restr D).source
    refine ⟨σ.map_source (hσ ha), ?_⟩
    rw [σ.left_inv (hσ ha), OpenPartialHomeomorph.restr_source' α D hD]
    exact ⟨hα ha, ha⟩

private theorem rechartCod_source
    {N Y G : Type*} [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace G]
    (τ : OpenPartialHomeomorph N Y) (β : OpenPartialHomeomorph N G) :
    (rechartCod τ β).source = τ.target ∩ τ.symm ⁻¹' β.source := by
  rfl
/-- The transported coordinate identity holds on the entire target of the
    restricted source chart, not merely near its distinguished point. -/
private theorem rechart_written_in_charts
    {M N X Y H G : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H] [TopologicalSpace G]
    (σ : OpenPartialHomeomorph M X) (τ : OpenPartialHomeomorph N Y)
    (α : OpenPartialHomeomorph M H) (β : OpenPartialHomeomorph N G)
    (g : M → N) (f : X → Y) (D : Set M)
    (hD : IsOpen D) (hσ : D ⊆ σ.source) (hα : D ⊆ α.source)
    (hτ : ∀ a ∈ D, g a ∈ τ.source)
    (hfg : ∀ a ∈ D, f (σ a) = τ (g a)) :
    EqOn (β ∘ g ∘ α.symm)
      (rechartCod τ β ∘ f ∘ (rechartDom σ α D).symm)
      (rechartDom σ α D).target := by
  intro y hy
  let c := rechartDom σ α D
  have hx : c.symm y ∈ σ '' D := by
    rw [← rechartDom_source σ α D hD hσ hα]
    exact c.map_target hy
  obtain ⟨a, ha, haeq⟩ := hx
  have hca : c (σ a) = α a := by
    simp [c, rechartDom, σ.left_inv (hσ ha)]
  have hay : α a = y := by
    rw [← hca, haeq]
    exact c.right_inv hy
  have hαinv : α.symm y = a := by
    rw [← hay]
    exact α.left_inv (hα ha)
  simp only [Function.comp_apply]
  rw [← haeq, hαinv, hfg a ha]
  simp [rechartCod, τ.left_inv (hτ a ha)]
/-- Restrict an arbitrary original maximal half-space chart to the actual
    B78 interior carrier, retaining the original extended chart values. -/
private def restrictedInteriorInverse
    (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (α : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (hα : α ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)
    (fallback : InteriorManifoldCharting.InteriorCarrier n M) (y : Model n) :
    InteriorManifoldCharting.InteriorCarrier n M :=
  if hy : y ∈ interior (α.extend (𝓡∂ n)).target then
    ⟨(α.extend (𝓡∂ n)).symm y, by
      have ht := interior_subset hy
      have hs : (α.extend (𝓡∂ n)).symm y ∈ α.source := by
        simpa [OpenPartialHomeomorph.extend_source] using (α.extend (𝓡∂ n)).map_target ht
      apply (interior_iff_of_mem_maximalAtlas (𝓡∂ n) hα hs).2
      rw [(α.extend (𝓡∂ n)).right_inv ht]
      exact hy⟩
  else fallback

private def restrictedInteriorChart
    (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (α : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (hα : α ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)
    (fallback : InteriorManifoldCharting.InteriorCarrier n M) :
    OpenPartialHomeomorph (InteriorManifoldCharting.InteriorCarrier n M) (Model n) where
  toPartialEquiv := {
    toFun := fun q => α.extend (𝓡∂ n) q.val
    invFun := restrictedInteriorInverse n M α hα fallback
    source := {q | q.val ∈ α.source}
    target := interior (α.extend (𝓡∂ n)).target
    map_source' := by
      intro q hq
      exact (interior_iff_of_mem_maximalAtlas (𝓡∂ n) hα hq).1 q.property
    map_target' := by
      intro y hy
      simp only [restrictedInteriorInverse, dif_pos hy]
      simpa [OpenPartialHomeomorph.extend_source] using
        (α.extend (𝓡∂ n)).map_target (interior_subset hy)
    left_inv' := by
      intro q hq
      have hy := (interior_iff_of_mem_maximalAtlas (𝓡∂ n) hα hq).1 q.property
      apply Subtype.ext
      simp only [restrictedInteriorInverse, dif_pos hy]
      exact (α.extend (𝓡∂ n)).left_inv (by simpa [OpenPartialHomeomorph.extend_source] using hq)
    right_inv' := by
      intro y hy
      simp only [restrictedInteriorInverse, dif_pos hy]
      exact (α.extend (𝓡∂ n)).right_inv (interior_subset hy) }
  open_source := α.open_source.preimage continuous_subtype_val
  open_target := isOpen_interior
  continuousOn_toFun := by
    change ContinuousOn (fun q : InteriorManifoldCharting.InteriorCarrier n M =>
      α.extend (𝓡∂ n) q.val) {q | q.val ∈ α.source}
    apply (α.continuousOn_extend).comp continuous_subtype_val.continuousOn
    intro q hq
    simpa [OpenPartialHomeomorph.extend_source] using hq
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    change ContinuousOn (fun y => (restrictedInteriorInverse n M α hα fallback y : M))
      (interior (α.extend (𝓡∂ n)).target)
    apply ((α.continuousOn_extend_symm).mono interior_subset).congr
    intro y hy
    simp only [restrictedInteriorInverse, dif_pos hy]
/-- B78 preferred inverse has the literal old extended-chart inverse value
    on its whole target, for the actual chosen InteriorAtlasData. -/
private theorem chosenInteriorChart_inverse_value
    (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (p : InteriorManifoldCharting.InteriorCarrier n M) :
    let P := InteriorManifoldCharting.interiorAtlasData n M
    letI := P.charts
    ∀ y ∈ (chartAt (Model n) p).target,
      ((chartAt (Model n) p).symm y : M) = (extChartAt (𝓡∂ n) (p : M)).symm y := by
  let P := InteriorManifoldCharting.interiorAtlasData n M
  letI := P.charts
  dsimp only
  intro y hy
  let c := chartAt (Model n) p
  have hs : ((c.symm y : InteriorManifoldCharting.InteriorCarrier n M) : M) ∈
      (chartAt (EuclideanHalfSpace n) (p : M)).source := by
    have h := c.map_target hy
    rw [P.chart_source p] at h
    exact h
  calc
    ((c.symm y : InteriorManifoldCharting.InteriorCarrier n M) : M) =
        (extChartAt (𝓡∂ n) (p : M)).symm
          ((extChartAt (𝓡∂ n) (p : M)) (c.symm y : M)) := by
            symm
            exact (extChartAt (𝓡∂ n) (p : M)).left_inv (by
              simpa [extChartAt_source] using hs)
    _ = (extChartAt (𝓡∂ n) (p : M)).symm y := by
      rw [← P.chart_apply p (c.symm y), c.right_inv hy]
/-- On the complete overlap, the actual B78-to-restricted transition is
    the original extended-coordinate change, with no auxiliary chart value. -/
private theorem restrictedInterior_transition_apply
    (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (α : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (hα : α ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)
    (fallback p : InteriorManifoldCharting.InteriorCarrier n M) :
    let P := InteriorManifoldCharting.interiorAtlasData n M
    letI := P.charts
    ∀ y ∈ ((chartAt (Model n) p).symm.trans
        (restrictedInteriorChart n M α hα fallback)).source,
      ((chartAt (Model n) p).symm.trans
          (restrictedInteriorChart n M α hα fallback)) y =
        (α.extend (𝓡∂ n)) ((extChartAt (𝓡∂ n) (p : M)).symm y) := by
  let P := InteriorManifoldCharting.interiorAtlasData n M
  letI := P.charts
  dsimp only
  intro y hy
  have hyt : y ∈ (chartAt (Model n) p).target := hy.1
  have hval := chosenInteriorChart_inverse_value n M p y hyt
  change (α.extend (𝓡∂ n))
    (((chartAt (Model n) p).symm y : InteriorManifoldCharting.InteriorCarrier n M) : M) = _
  rw [hval]
private theorem restrictedInterior_transition_source_subset
    (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (α : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (hα : α ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)
    (fallback p : InteriorManifoldCharting.InteriorCarrier n M) :
    let P := InteriorManifoldCharting.interiorAtlasData n M
    letI := P.charts
    ((chartAt (Model n) p).symm.trans (restrictedInteriorChart n M α hα fallback)).source ⊆
      ((𝓡∂ n).extendCoordChange (chartAt (EuclideanHalfSpace n) (p : M)) α).source := by
  let P := InteriorManifoldCharting.interiorAtlasData n M
  letI := P.charts
  dsimp only
  intro y hy
  have hyt : y ∈ (chartAt (Model n) p).target := hy.1
  have hyold : y ∈ (extChartAt (𝓡∂ n) (p : M)).target := by
    rw [P.chart_target p] at hyt
    exact interior_subset hyt
  have hsource : ((chartAt (Model n) p).symm y : M) ∈ α.source := by
    exact hy.2
  have hval := chosenInteriorChart_inverse_value n M p y hyt
  rw [hval] at hsource
  change y ∈ (extChartAt (𝓡∂ n) (p : M)).target ∧
    (extChartAt (𝓡∂ n) (p : M)).symm y ∈ (α.extend (𝓡∂ n)).source
  exact ⟨hyold, by simpa [OpenPartialHomeomorph.extend_source] using hsource⟩

private theorem restrictedInterior_transition_smooth
    (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (α : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (hα : α ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)
    (fallback p : InteriorManifoldCharting.InteriorCarrier n M) :
    let P := InteriorManifoldCharting.interiorAtlasData n M
    letI := P.charts
    ContDiffOn ℝ ∞ ((chartAt (Model n) p).symm.trans
      (restrictedInteriorChart n M α hα fallback))
      ((chartAt (Model n) p).symm.trans
        (restrictedInteriorChart n M α hα fallback)).source := by
  let P := InteriorManifoldCharting.interiorAtlasData n M
  letI := P.charts
  have h := (𝓡∂ n).contDiffOn_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ n) (p : M)) hα
  apply (h.mono (restrictedInterior_transition_source_subset n M α hα fallback p)).congr
  intro y hy
  exact restrictedInterior_transition_apply n M α hα fallback p y hy
private theorem restrictedInterior_reverse_smooth
    (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (α : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (hα : α ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)
    (fallback p : InteriorManifoldCharting.InteriorCarrier n M) :
    let P := InteriorManifoldCharting.interiorAtlasData n M
    letI := P.charts
    ContDiffOn ℝ ∞ ((restrictedInteriorChart n M α hα fallback).symm.trans
      (chartAt (Model n) p))
      ((restrictedInteriorChart n M α hα fallback).symm.trans
        (chartAt (Model n) p)).source := by
  let P := InteriorManifoldCharting.interiorAtlasData n M
  letI := P.charts
  have h := (𝓡∂ n).contDiffOn_extendCoordChange hα
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ n) (p : M))
  have hsub : ((restrictedInteriorChart n M α hα fallback).symm.trans
      (chartAt (Model n) p)).source ⊆
      ((𝓡∂ n).extendCoordChange α (chartAt (EuclideanHalfSpace n) (p : M))).source := by
    intro y hy
    have hyt : y ∈ interior (α.extend (𝓡∂ n)).target := hy.1
    have hs := hy.2
    rw [P.chart_source p] at hs
    change (restrictedInteriorInverse n M α hα fallback y : M) ∈
      (chartAt (EuclideanHalfSpace n) (p : M)).source at hs
    simp only [restrictedInteriorInverse, dif_pos hyt] at hs
    change y ∈ (α.extend (𝓡∂ n)).target ∧
      (α.extend (𝓡∂ n)).symm y ∈
        ((chartAt (EuclideanHalfSpace n) (p : M)).extend (𝓡∂ n)).source
    exact ⟨interior_subset hyt, by simpa [OpenPartialHomeomorph.extend_source] using hs⟩
  apply (h.mono hsub).congr
  intro y hy
  have hyt : y ∈ interior (α.extend (𝓡∂ n)).target := hy.1
  change chartAt (Model n) p (restrictedInteriorInverse n M α hα fallback y) =
    (extChartAt (𝓡∂ n) (p : M)) ((α.extend (𝓡∂ n)).symm y)
  rw [P.chart_apply p]
  simp only [restrictedInteriorChart, restrictedInteriorInverse, dif_pos hyt]
/-- The two actual overlap calculations put the restricted chart in the
    maximal atlas belonging to the selected B78 data. -/
private theorem restrictedInterior_mem_maximalAtlas
    (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (α : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (hα : α ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)
    (fallback : InteriorManifoldCharting.InteriorCarrier n M) :
    let P := InteriorManifoldCharting.interiorAtlasData n M
    letI := P.charts; letI := P.manifold
    restrictedInteriorChart n M α hα fallback ∈
      IsManifold.maximalAtlas (𝓡 n) ∞ (InteriorManifoldCharting.InteriorCarrier n M) := by
  let P := InteriorManifoldCharting.interiorAtlasData n M
  letI := P.charts
  letI := P.manifold
  let c := restrictedInteriorChart n M α hα fallback
  apply c.mem_maximalAtlas_of_contMDiffOn
  · intro p hp
    have hcoord : chartAt (Model n) p p ∈ ((chartAt (Model n) p).symm.trans c).source := by
      exact ⟨(chartAt (Model n) p).map_source (mem_chart_source _ p), by
        simpa [(chartAt (Model n) p).left_inv (mem_chart_source _ p)] using hp⟩
    have hdiff := (restrictedInterior_transition_smooth n M α hα fallback p).contDiffAt
      (((chartAt (Model n) p).symm.trans c).open_source.mem_nhds hcoord)
    have hc : ContinuousAt c p := c.continuousAt hp
    have h : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c p := by
      apply contMDiffAt_iff.mpr
      refine ⟨hc, ?_⟩
      simpa [extChartAt, c, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
        using hdiff.contDiffWithinAt
    exact h.contMDiffWithinAt
  · intro y hy
    let p := c.symm y
    have hp : p ∈ c.source := c.map_target hy
    have hcoord : y ∈ (c.symm.trans (chartAt (Model n) p)).source := by
      exact ⟨hy, mem_chart_source _ p⟩
    have hdiff := (restrictedInterior_reverse_smooth n M α hα fallback p).contDiffAt
      ((c.symm.trans (chartAt (Model n) p)).open_source.mem_nhds hcoord)
    have hc : ContinuousAt c.symm y := c.continuousAt_symm hy
    have h : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm y := by
      apply contMDiffAt_iff.mpr
      refine ⟨hc, ?_⟩
      simpa [extChartAt, c, p, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
        using hdiff.contDiffWithinAt
    exact h.contMDiffWithinAt
/-- Restrict the entire original half-space strong normal form to the actual
    interior carriers. The hypothesis is the concrete interior-preservation
    property supplied below from the original boundary inverse identity. -/
private theorem restrictedInterior_normal_form
    (n m : ℕ) [NeZero n] [NeZero m]
    (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [ChartedSpace (EuclideanHalfSpace m) N] [IsManifold (𝓡∂ m) ∞ N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → N) (x : M) (hx : (𝓡∂ n).IsInteriorPoint x)
    (hf : ∀ z, (𝓡∂ n).IsInteriorPoint z → (𝓡∂ m).IsInteriorPoint (f z))
    (h : IsImmersionAtOfComplement F (𝓡∂ n) (𝓡∂ m) ∞ f x) :
    let px : InteriorManifoldCharting.InteriorCarrier n M := ⟨x, hx⟩
    let py : InteriorManifoldCharting.InteriorCarrier m N := ⟨f x, hf x hx⟩
    let α := restrictedInteriorChart n M h.domChart h.domChart_mem_maximalAtlas px
    let β := restrictedInteriorChart m N h.codChart h.codChart_mem_maximalAtlas py
    let fI : InteriorManifoldCharting.InteriorCarrier n M →
        InteriorManifoldCharting.InteriorCarrier m N := fun z => ⟨f z.val, hf z.val z.property⟩
    EqOn (β ∘ fI ∘ α.symm) (h.equiv ∘ (·, 0)) α.target := by
  intro px py α β fI y hy
  have hy' : y ∈ (h.domChart.extend (𝓡∂ n)).target := interior_subset hy
  have hyi : y ∈ interior (h.domChart.extend (𝓡∂ n)).target := hy
  change (h.codChart.extend (𝓡∂ m))
    (f (restrictedInteriorInverse n M h.domChart h.domChart_mem_maximalAtlas px y).val) = h.equiv (y, 0)
  simp only [restrictedInteriorInverse, dif_pos hyi]
  exact h.writtenInCharts hy'

private theorem globalProperTransform_preserves_interior {K : Representative}
    (d : ImmersedDisk K) (x : PuncturedSource d)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    (𝓡∂ 4).IsInteriorPoint (globalProperTransform d x) := by
  apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2
  intro hb
  have hpre := globalProperTransform_boundary_preimage d
  have hs : x ∈ (𝓡∂ 2).boundary (PuncturedSource d) := by
    rw [← hpre]
    exact hb
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx hs
/-- The restricted normal form is an actual fixed-complement immersion at
    the corresponding interior point under the two selected B78 atlases. -/
private theorem restrictedInterior_isImmersionAt
    (n m : ℕ) [NeZero n] [NeZero m]
    (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [ChartedSpace (EuclideanHalfSpace m) N] [IsManifold (𝓡∂ m) ∞ N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → N) (x : M) (hx : (𝓡∂ n).IsInteriorPoint x)
    (hf : ∀ z, (𝓡∂ n).IsInteriorPoint z → (𝓡∂ m).IsInteriorPoint (f z))
    (h : IsImmersionAtOfComplement F (𝓡∂ n) (𝓡∂ m) ∞ f x) :
    let P := InteriorManifoldCharting.interiorAtlasData n M
    let Q := InteriorManifoldCharting.interiorAtlasData m N
    letI := P.charts; letI := P.manifold; letI := Q.charts; letI := Q.manifold
    IsImmersionAtOfComplement F (𝓡 n) (𝓡 m) ∞
      (fun z : InteriorManifoldCharting.InteriorCarrier n M =>
        (⟨f z.val, hf z.val z.property⟩ : InteriorManifoldCharting.InteriorCarrier m N)) ⟨x, hx⟩ := by
  let P := InteriorManifoldCharting.interiorAtlasData n M
  let Q := InteriorManifoldCharting.interiorAtlasData m N
  letI := P.charts
  letI := P.manifold
  letI := Q.charts
  letI := Q.manifold
  let px : InteriorManifoldCharting.InteriorCarrier n M := ⟨x, hx⟩
  let py : InteriorManifoldCharting.InteriorCarrier m N := ⟨f x, hf x hx⟩
  let α := restrictedInteriorChart n M h.domChart h.domChart_mem_maximalAtlas px
  let β := restrictedInteriorChart m N h.codChart h.codChart_mem_maximalAtlas py
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv α β ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.mem_domChart_source
  · exact h.mem_codChart_source
  · exact restrictedInterior_mem_maximalAtlas n M h.domChart h.domChart_mem_maximalAtlas px
  · exact restrictedInterior_mem_maximalAtlas m N h.codChart h.codChart_mem_maximalAtlas py
  · intro z hz
    exact h.source_subset_preimage_source hz
  · have hw := restrictedInterior_normal_form n m M N f x hx hf h
    simpa [α, β, px, py, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hw
private theorem globalProperTransform_interior_strong {K : Representative}
    (d : ImmersedDisk K) (x : PuncturedSource d)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    let P := InteriorManifoldCharting.interiorAtlasData 2 (PuncturedSource d)
    let Q := InteriorManifoldCharting.interiorAtlasData 4 (GlobalBlowup d)
    letI := P.charts; letI := P.manifold; letI := Q.charts; letI := Q.manifold
    IsImmersionAtOfComplement E2 (𝓡 2) (𝓡 4) ∞
      (fun z : InteriorManifoldCharting.InteriorCarrier 2 (PuncturedSource d) =>
        (⟨globalProperTransform d z.val, globalProperTransform_preserves_interior d z.val z.property⟩ :
          InteriorManifoldCharting.InteriorCarrier 4 (GlobalBlowup d))) ⟨x, hx⟩ := by
  exact restrictedInterior_isImmersionAt 2 4 (PuncturedSource d) (GlobalBlowup d)
    (globalProperTransform d) x hx (globalProperTransform_preserves_interior d)
    (globalProperTransform_isImmersionOfComplement d x)
/-- Lift a maximal chart through an open embedding when the actual lifts of
    all preferred charts belong to the destination maximal atlas. -/
private theorem lift_openEmbedding_mem_maximalAtlas
    {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (u : M → X) (hu : IsOpenEmbedding u)
    (hpreferred : ∀ p : M, (chartAt E p).lift_openEmbedding hu ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    c.lift_openEmbedding hu ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := by
  let C := c.lift_openEmbedding hu
  apply C.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    let a := chartAt E p
    let A := a.lift_openEmbedding hu
    have hpA : u p ∈ A.source := by
      rw [OpenPartialHomeomorph.lift_openEmbedding_source]
      exact ⟨p, mem_chart_source E p, rfl⟩
    have hcA : C (u p) ∈ (chartAt E (C (u p))).source := mem_chart_source _ _
    have htr := (𝓘(ℝ, E)).contDiffOn_extendCoordChange
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) p) hc
    have hcoord : a p ∈ (a.symm.trans c).source := by
      exact ⟨a.map_source (mem_chart_source E p), by
        simpa [a.left_inv (mem_chart_source E p)] using hp⟩
    have ht : ContDiffAt ℝ ∞ (a.symm.trans c) (a p) := by
      apply (by simpa [ModelWithCorners.extendCoordChange, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using htr :
        ContDiffOn ℝ ∞ (a.symm.trans c) (a.symm.trans c).source).contDiffAt
      exact (a.symm.trans c).open_source.mem_nhds hcoord
    have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ C (u p) := by
      apply (contMDiffAt_iff_of_mem_maximalAtlas (hpreferred p)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (C (u p))) hpA hcA).mpr
      refine ⟨C.continuousAt (by rw [OpenPartialHomeomorph.lift_openEmbedding_source]; exact ⟨p, hp, rfl⟩), ?_⟩
      have hcoordEq : (C ∘ A.symm) = (a.symm.trans c) := by
        funext z
        exact OpenPartialHomeomorph.lift_openEmbedding_trans_apply a c hu z
      have hpoint : A (u p) = a p := OpenPartialHomeomorph.lift_openEmbedding_apply a hu
      rw [← hcoordEq, ← hpoint] at ht
      change ContDiffWithinAt ℝ ∞ (C ∘ A.symm) (range id) (A (u p))
      exact ht.contDiffWithinAt
    exact h.contMDiffWithinAt
  · intro y hy
    let p := c.symm y
    let a := chartAt E p
    let A := a.lift_openEmbedding hu
    have hp : p ∈ c.source := c.map_target hy
    have htr := (𝓘(ℝ, E)).contDiffOn_extendCoordChange hc
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) p)
    have hcoord : y ∈ (c.symm.trans a).source := ⟨hy, mem_chart_source _ p⟩
    have ht : ContDiffAt ℝ ∞ (c.symm.trans a) y := by
      apply (by simpa [ModelWithCorners.extendCoordChange, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using htr :
        ContDiffOn ℝ ∞ (c.symm.trans a) (c.symm.trans a).source).contDiffAt
      exact (c.symm.trans a).open_source.mem_nhds hcoord
    have hyA : C.symm y ∈ A.source := by
      rw [OpenPartialHomeomorph.lift_openEmbedding_symm, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact ⟨p, mem_chart_source E p, rfl⟩
    have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ C.symm y := by
      apply (contMDiffAt_iff_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) y) (hpreferred p)
        (mem_chart_source E y) hyA).mpr
      refine ⟨C.continuousAt_symm hy, ?_⟩
      have hcoordEq : (A ∘ C.symm) = (c.symm.trans a) := by
        funext z
        exact OpenPartialHomeomorph.lift_openEmbedding_trans_apply c a hu z
      rw [← hcoordEq] at ht
      change ContDiffWithinAt ℝ ∞ (A ∘ C.symm) (range id) y
      exact ht.contDiffWithinAt
    exact h.contMDiffWithinAt
/-- Normal-form transport through two actual open embeddings, using their
    literal lifted charts and the exact commuting square. -/
private theorem lift_openEmbedding_immersionAt
    {E E' F M N X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') ∞ Y]
    (u : M → X) (v : N → Y) (hu : IsOpenEmbedding u) (hv : IsOpenEmbedding v)
    (huCharts : ∀ p : M, (chartAt E p).lift_openEmbedding hu ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hvCharts : ∀ p : N, (chartAt E' p).lift_openEmbedding hv ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ Y)
    (f : M → N) (g : X → Y) (hcomm : ∀ z, g (u z) = v (f z))
    (x : M) (h : IsImmersionAtOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x) :
    IsImmersionAtOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g (u x) := by
  let α := h.domChart.lift_openEmbedding hu
  let β := h.codChart.lift_openEmbedding hv
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv α β ?_ ?_ ?_ ?_ ?_ ?_
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨x, h.mem_domChart_source, rfl⟩
  · rw [hcomm, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨f x, h.mem_codChart_source, rfl⟩
  · exact lift_openEmbedding_mem_maximalAtlas u hu huCharts h.domChart h.domChart_mem_maximalAtlas
  · exact lift_openEmbedding_mem_maximalAtlas v hv hvCharts h.codChart h.codChart_mem_maximalAtlas
  · intro z hz
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    change g (u a) ∈ β.source
    rw [hcomm, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨f a, h.source_subset_preimage_source ha, rfl⟩
  · intro y hy
    have hy' : y ∈ (h.domChart.extend 𝓘(ℝ, E)).target := by
      simpa [α, OpenPartialHomeomorph.lift_openEmbedding_target,
        OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hy
    have hw := h.writtenInCharts hy'
    change β (g (u (h.domChart.symm y))) = h.equiv (y, 0)
    rw [hcomm, OpenPartialHomeomorph.lift_openEmbedding_apply]
    simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq] using hw
/-- Core interior case for the actual completion map and the actual chosen
    B78, B79 and B89 atlas dictionaries. -/
private theorem surfaceMap_core_interior_strong {K : Representative}
    (d : ImmersedDisk K) (x : PuncturedSource d)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    IsImmersionAtOfComplement E2 (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d)
      (Completion.surfaceCore d x) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  let P := InteriorManifoldCharting.interiorAtlasData 2 (PuncturedSource d)
  let Q := InteriorManifoldCharting.interiorAtlasData 4 (GlobalBlowup d)
  letI := A.charts
  letI := A.manifold
  letI := S.charts
  letI := S.manifold
  letI := P.charts
  letI := P.manifold
  letI := Q.charts
  letI := Q.manifold
  let fI : InteriorManifoldCharting.InteriorCarrier 2 (PuncturedSource d) →
      InteriorManifoldCharting.InteriorCarrier 4 (GlobalBlowup d) :=
    fun z => ⟨globalProperTransform d z.val, globalProperTransform_preserves_interior d z.val z.property⟩
  have hsource : ∀ p, (chartAt (Model 2) p).lift_openEmbedding
      (CompletionSourceSmoothAtlas.surfaceInteriorMap_open d) ∈
      IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := by
    intro p
    simpa [CompletionSourceSmoothAtlas.coreInteriorChart] using S.core_charts p
  have htarget : ∀ p, (chartAt (Model 4) p).lift_openEmbedding
      (CompletionAmbientSmoothAtlas.ambientInteriorMap_open d) ∈
      IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient d) := by
    intro p
    simpa [CompletionAmbientSmoothAtlas.coreInteriorChart] using A.core_charts p
  have hcomm : ∀ z, Completion.surfaceMap d (CompletionSourceSmoothAtlas.surfaceInteriorMap d z) =
      CompletionAmbientSmoothAtlas.ambientInteriorMap d (fI z) := by
    intro z
    exact Completion.surfaceMap_core d z.val
  exact lift_openEmbedding_immersionAt
    (CompletionSourceSmoothAtlas.surfaceInteriorMap d)
    (CompletionAmbientSmoothAtlas.ambientInteriorMap d)
    (CompletionSourceSmoothAtlas.surfaceInteriorMap_open d)
    (CompletionAmbientSmoothAtlas.ambientInteriorMap_open d) hsource htarget
    fI (Completion.surfaceMap d) hcomm ⟨x, hx⟩ (globalProperTransform_interior_strong d x hx)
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
/-- Transport a product strong witness through the two actual local
    diffeomorphisms, restricting to the exact open D before reading the
    complete coordinate normal form. -/
private theorem productLocalRechart_strong {K : Representative} (d : ImmersedDisk K)
    (f : Circle × Completion.SeamTime d → UnitS3 × Completion.SeamTime d)
    (p : Circle × Completion.SeamTime d)
    (hglobal : IsImmersionOfComplement E2 Completion.surfaceEndModel Completion.ambientEndModel ∞ f) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    ∀ (σ : PartialDiffeomorph Completion.surfaceEndModel (𝓡 2)
        (Circle × Completion.SeamTime d) (Completion.Surface d) ∞)
      (τ : PartialDiffeomorph Completion.ambientEndModel (𝓡 4)
        (UnitS3 × Completion.SeamTime d) (Completion.Ambient d) ∞),
      p ∈ σ.source → f p ∈ τ.source →
      (∀ a ∈ σ.source, f a ∈ τ.source → Completion.surfaceMap d (σ a) = τ (f a)) →
      IsImmersionAtOfComplement E2 (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) (σ p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro σ τ hp hfp hcomm
  let h := hglobal p
  let D := σ.source ∩ h.domChart.source ∩ f ⁻¹' (τ.source ∩ h.codChart.source)
  have hD : IsOpen D := (σ.open_source.inter h.domChart.open_source).inter
    (hglobal.contMDiff.continuous.isOpen_preimage _ (τ.open_source.inter h.codChart.open_source))
  have hpD : p ∈ D := ⟨⟨hp, h.mem_domChart_source⟩, hfp, h.mem_codChart_source⟩
  let a := h.domChart.restr D
  have ha : a ∈ IsManifold.maximalAtlas Completion.surfaceEndModel ∞
      (Circle × Completion.SeamTime d) :=
    restr_mem_maximalAtlas _ h.domChart_mem_maximalAtlas hD
  let α := σ.symm.toOpenPartialHomeomorph.trans
    (a.trans CompletionSourceSmoothAtlas.productToModel2.toHomeomorph.toOpenPartialHomeomorph)
  let β := τ.symm.toOpenPartialHomeomorph.trans
    (h.codChart.trans CompletionAmbientSmoothAtlas.productToModel4.toHomeomorph.toOpenPartialHomeomorph)
  have hα := productRechart_mem_maximalAtlas σ a ha CompletionSourceSmoothAtlas.productToModel2
  have hβ := productRechart_mem_maximalAtlas τ h.codChart h.codChart_mem_maximalAtlas
    CompletionAmbientSmoothAtlas.productToModel4
  refine IsImmersionAtOfComplement.mk_of_charts (productNormalEquiv h.equiv) α β ?_ ?_ hα hβ ?_ ?_
  · have hpInt : p ∈ interior D := by rw [hD.interior_eq]; exact hpD
    simp [α, a, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restr_source' h.domChart D hD, hpInt,
      hp, hpD, h.mem_domChart_source]
  · rw [hcomm p hp hfp]
    simp [β, OpenPartialHomeomorph.trans_source, hfp, h.mem_codChart_source]
  · intro z hz
    change z ∈ α.source at hz
    simp only [α, a, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restr_source' h.domChart D hD] at hz
    have hs : σ.symm z ∈ σ.source := σ.toOpenPartialHomeomorph.map_target hz.1
    have hd : σ.symm z ∈ D := hz.2.1.2
    have hfτ : f (σ.symm z) ∈ τ.source := hd.2.1
    have hfβ : f (σ.symm z) ∈ h.codChart.source := hd.2.2
    have hz' : σ (σ.symm z) = z := σ.toOpenPartialHomeomorph.right_inv hz.1
    change Completion.surfaceMap d z ∈ β.source
    rw [← hz', hcomm _ hs hfτ]
    simp only [β, OpenPartialHomeomorph.trans_source]
    refine ⟨τ.toOpenPartialHomeomorph.map_source hfτ, ?_⟩
    change τ.symm (τ (f (σ.symm z))) ∈ h.codChart.source ∧ _
    have hinv : τ.symm (τ (f (σ.symm z))) = f (σ.symm z) := τ.toPartialEquiv.left_inv hfτ
    rw [hinv]
    exact ⟨hfβ, by simp⟩
  · intro y hy
    let L₂ := CompletionSourceSmoothAtlas.productToModel2
    let L₄ := CompletionAmbientSmoothAtlas.productToModel4
    let t := L₂.symm y
    let z := h.domChart.symm t
    have hyα : y ∈ α.target := by
      simpa only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq] using hy
    have hyA : y ∈ (a.trans L₂.toHomeomorph.toOpenPartialHomeomorph).target := by
      change y ∈ (a.trans L₂.toHomeomorph.toOpenPartialHomeomorph).target ∩
        (a.trans L₂.toHomeomorph.toOpenPartialHomeomorph).symm ⁻¹'
          σ.symm.toOpenPartialHomeomorph.target at hyα
      exact hyα.1
    have htA : t ∈ a.target := by
      change y ∈ L₂.toHomeomorph.toOpenPartialHomeomorph.target ∩
        L₂.toHomeomorph.toOpenPartialHomeomorph.symm ⁻¹' a.target at hyA
      exact hyA.2
    have hzA := a.map_target htA
    have hzOld : z ∈ h.domChart.source ∩ D := by
      simpa only [a, z, OpenPartialHomeomorph.restr_source' h.domChart D hD,
        OpenPartialHomeomorph.restr_symm_apply] using hzA
    have hzσ : z ∈ σ.source := hzOld.2.1.1
    have hzτ : f z ∈ τ.source := hzOld.2.2.1
    have htOld : t ∈ h.domChart.target := by
      have htEq := a.right_inv htA
      have htMem := h.domChart.map_source hzOld.1
      change h.domChart (h.domChart.symm t) = t at htEq
      change h.domChart (h.domChart.symm t) ∈ h.domChart.target at htMem
      rwa [htEq] at htMem
    have htExt : t ∈ (h.domChart.extend Completion.surfaceEndModel).target := by
      simpa [Completion.surfaceEndModel, ModelWithCorners.prod,
        OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm] using htOld
    have hn := h.writtenInCharts htExt
    have hinv : τ.symm (τ (f z)) = f z := τ.toPartialEquiv.left_inv hzτ
    change L₄ (h.codChart (τ.symm (Completion.surfaceMap d (σ z)))) =
      L₄ (h.equiv (t, 0))
    rw [hcomm z hzσ hzτ, hinv]
    simpa [Completion.surfaceEndModel, Completion.ambientEndModel, ModelWithCorners.prod,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, z] using
      congrArg L₄ hn
 theorem surfaceMap_outer_seam : ∀ {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d),
    Completion.surfaceMap d (Completion.outerSurfaceSeam d p) =
      Completion.outerSeam d (K p.1, p.2) := by
  intro K d p
  by_cases ht : (p.2 : ℝ) ≤ 0
  · simp only [Completion.outerSurfaceSeam, Completion.outerSeam, dif_pos ht,
      Completion.surfaceMap_core, globalProperTransform_outer_collar]
  · simp only [Completion.outerSurfaceSeam, Completion.outerSeam, dif_neg ht,
      Completion.surfaceMap_outerEnd]

 theorem surfaceMap_inner_seam : ∀ {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d),
    Completion.surfaceMap d (Completion.innerSurfaceSeam d p) =
      Completion.innerSeam d (unknotRepresentative p.1, p.2) := by
  intro K d p
  by_cases ht : (p.2 : ℝ) ≤ 0
  · simp only [Completion.innerSurfaceSeam, Completion.innerSeam, dif_pos ht,
      Completion.surfaceMap_core, globalProperTransform_inner_collar]
  · simp only [Completion.innerSurfaceSeam, Completion.innerSeam, dif_neg ht,
      Completion.surfaceMap_innerEnd]

 theorem surfaceMap_outer_positive : ∀ {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.PositiveTime),
    Completion.surfaceMap d (Completion.outerOpenSurfaceEnd d p) =
      Completion.outerOpenEnd d (K p.1, p.2) := by
  intro K d p
  exact Completion.surfaceMap_outerEnd d (p.1, Completion.positiveTimeToEndTime p.2)

 theorem surfaceMap_inner_positive : ∀ {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.PositiveTime),
    Completion.surfaceMap d (Completion.innerOpenSurfaceEnd d p) =
      Completion.innerOpenEnd d (unknotRepresentative p.1, p.2) := by
  intro K d p
  exact Completion.surfaceMap_innerEnd d (p.1, Completion.positiveTimeToEndTime p.2)

private theorem surfaceMap_outer_seam_strong {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    IsImmersionAtOfComplement E2 (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d)
      (Completion.outerSurfaceSeam d p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
  let f : Circle × Completion.SeamTime d → UnitS3 × Completion.SeamTime d := fun a => (K a.1, a.2)
  obtain ⟨σ, hp, hσ⟩ := S.outer_seam p
  obtain ⟨τ, hfp, hτ⟩ := A.outer_seam (f p)
  have hc : ∀ a ∈ σ.source, f a ∈ τ.source → Completion.surfaceMap d (σ a) = τ (f a) := by
    intro a ha hfa
    rw [← hσ ha, surfaceMap_outer_seam d a, hτ hfa]
  have h := productLocalRechart_strong d f p (outer_product_strong d) σ τ hp hfp hc
  rw [← hσ hp] at h
  exact h

private theorem surfaceMap_inner_seam_strong {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    IsImmersionAtOfComplement E2 (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d)
      (Completion.innerSurfaceSeam d p) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
  let f : Circle × Completion.SeamTime d → UnitS3 × Completion.SeamTime d :=
    fun a => (unknotRepresentative a.1, a.2)
  obtain ⟨σ, hp, hσ⟩ := S.inner_seam p
  obtain ⟨τ, hfp, hτ⟩ := A.inner_seam (f p)
  have hc : ∀ a ∈ σ.source, f a ∈ τ.source → Completion.surfaceMap d (σ a) = τ (f a) := by
    intro a ha hfa
    rw [← hσ ha, surfaceMap_inner_seam d a, hτ hfa]
  have h := productLocalRechart_strong d f p (inner_product_strong d) σ τ hp hfp hc
  rw [← hσ hp] at h
  exact h

 theorem surfaceMap_strong : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    IsImmersionOfComplement E2 (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) := by
  intro K d
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
  dsimp only
  intro q
  rcases (CompletionSeamTopology.completion_chart_cover d).2 q with hc | ho | hi
  · obtain ⟨x, hx, rfl⟩ := hc
    have hxi : (𝓡∂ 2).IsInteriorPoint x :=
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 hx
    exact surfaceMap_core_interior_strong d x hxi
  · obtain ⟨p, rfl⟩ := ho
    exact surfaceMap_outer_seam_strong d p
  · obtain ⟨p, rfl⟩ := hi
    exact surfaceMap_inner_seam_strong d p
/-- The three remaining output contracts follow from the actual fixed-E2
    strong theorem, plus the already qualified closed embedding. -/
private theorem strong_consequences {K : Representative} (d : ImmersedDisk K)
    (h : let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
      let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
      letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
      IsImmersionOfComplement E2 (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d)) :
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    ContMDiff (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) ∧
    (∀ p : Completion.Surface d,
      Function.Injective (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p)) ∧
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) := by
  let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := A.charts
  letI := A.manifold
  letI := S.charts
  letI := S.manifold
  exact ⟨h.contMDiff, fun p => h.mfderiv_injective (by simp) p,
    ⟨h.isImmersion, (CompletionSurfaceTopology.completion_surface_closed_embedding d).isEmbedding⟩⟩
 theorem surfaceMap_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    ContMDiff (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) := by
  intro K d
  exact (strong_consequences d (surfaceMap_strong d)).1

 theorem surfaceMap_mfderiv_injective : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    ∀ p : Completion.Surface d, Function.Injective (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p) := by
  intro K d
  exact (strong_consequences d (surfaceMap_strong d)).2.1

 theorem surfaceMap_smooth_embedding : ∀ {K : Representative} (d : ImmersedDisk K),
    let A := CompletionAmbientSmoothAtlas.ambientSmoothAtlasData d
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := A.charts; letI := A.manifold; letI := S.charts; letI := S.manifold
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (Completion.surfaceMap d) := by
  intro K d
  exact (strong_consequences d (surfaceMap_strong d)).2.2
run_cmd do let e ← IO.getStderr; e.putStrLn "B91:WHOLE_DRAFT:NOT_PASS"; e.flush
-- Full proof attempt only: no elaboration, kernel, TYPE or axiom audit has been performed.
end KnotHolonomy.ProofExecution20261113.CompletionSurfaceSmoothEmbedding

























run_cmd do let e ← IO.getStderr; e.putStrLn "B91:SOURCE_EOF:NOT_PASS"; e.flush
