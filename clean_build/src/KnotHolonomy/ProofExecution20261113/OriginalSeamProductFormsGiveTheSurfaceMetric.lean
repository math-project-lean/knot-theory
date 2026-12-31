import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.ProofExecution20261113.OriginalNormalChartWeightsCompleteTheSeamCutoff

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNativeEndNormalMetric CompletionNormalMetricSeam
open KnotHolonomy.Family.KnotNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamProductFormsGiveTheSurfaceMetric

-- This is a pointwise description on the model. Smoothness is checked
-- below on the actual tangent bundle, using the angular covector.
private def productForm (k : Representative) (z : Circle) :
    (Model 1 × ℝ) →L[ℝ] (Model 1 × ℝ) →L[ℝ] ℝ :=
  let dt := ContinuousLinearMap.snd ℝ (Model 1) ℝ
  let ds := (tubeLongitudeForm z).comp (ContinuousLinearMap.fst ℝ (Model 1) ℝ)
  dt.smulRight dt + (tubeLongitudinalSpeed k z ^ 2) • ds.smulRight ds

private theorem productForm_apply (k : Representative) (z : Circle) (u v : Model 1 × ℝ) :
    productForm k z u v = u.2 * v.2 + tubeLongitudinalSpeed k z ^ 2 *
      tubeLongitudeForm z u.1 * tubeLongitudeForm z v.1 := by
  rw [mul_assoc (tubeLongitudinalSpeed k z ^ 2)]
  rfl

private theorem productForm_symm (k : Representative) (z : Circle) (u v : Model 1 × ℝ) :
    productForm k z u v = productForm k z v u := by
  rw [productForm_apply, productForm_apply]
  ring

private theorem productForm_pos (k : Representative) (z : Circle) (u : Model 1 × ℝ)
    (hu : u ≠ 0) : 0 < productForm k z u u := by
  rw [productForm_apply, mul_assoc (tubeLongitudinalSpeed k z ^ 2)]
  by_cases h : u.2 = 0
  · have hz : tubeLongitudeForm z u.1 ≠ 0 := fun h0 =>
      hu (Prod.ext ((tubeLongitudeForm_eq_zero_iff z u.1).mp h0) h)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
      (mul_pos (pow_pos (tubeLongitudinalSpeed_pos k z) 2) (mul_self_pos.mpr hz))
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h)
      (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

-- The open time coordinate has derivative one. This also ensures that
-- the second tangent coordinate really is the scalar time velocity.
private theorem opens_val_mfderiv (U : TopologicalSpace.Opens ℝ) (x : U) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) x = ContinuousLinearMap.id ℝ ℝ := by
  let I := 𝓘(ℝ, ℝ)
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have he : writtenInExtChartAt I I x (Subtype.val : U → ℝ)
      =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with v hv
    change extChartAt I x.val ((extChartAt I x).symm v).val = v
    exact (extChartAt I x).right_inv hv
  exact ((hasFDerivAt_id (extChartAt I x x)).congr_of_eventuallyEq he).hasFDerivWithinAt

private theorem timeVelocity (U : TopologicalSpace.Opens ℝ) :
    ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle 𝓘(ℝ, ℝ) U => (x.2 : ℝ)) := by
  have hval : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : U → ℝ) :=
    contMDiff_subtype_val
  have hs := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).comp
    (hval.contMDiff_tangentMap (by simp))
  convert hs using 1
  funext x
  change (x.2 : ℝ) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) x.proj x.2
  rw [opens_val_mfderiv]
  rfl

set_option maxHeartbeats 650000 in
private theorem quadraticSmooth (k : Representative) (U : TopologicalSpace.Opens ℝ) :
    ContMDiff Completion.surfaceEndModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle Completion.surfaceEndModel (Circle × U) =>
        productForm k x.proj.1 x.2 x.2) := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (tubeLongitudinalSpeed k) := by
    intro z
    exact (contDiffAt_norm ℝ (angularTangent_ne_zero k z)).contMDiffAt.comp z
      (angularTangent_contMDiff k z)
  have hsplit := contMDiff_equivTangentBundleProd (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ))
    (M := Circle) (M' := U) (n := ∞)
  have hb : ContMDiff (𝓡 1).tangent (𝓡 1) ∞
      (fun x : TangentBundle (𝓡 1) Circle => x.proj) := contMDiff_proj _
  have hspeed := hs.comp (hb.comp hsplit.fst)
  have hangle := tubeLongitudeForm_contMDiff.comp hsplit.fst
  have htime := (timeVelocity U).comp hsplit.snd
  simp only [productForm_apply]
  exact (htime.mul htime).add (((hspeed.pow 2).mul hangle).mul hangle)

-- Each seam is an open immersion with a smooth inverse on its image.
-- Keeping the image equality allows both branches to be used later
-- without making any choices of parameters away from that image.
set_option maxHeartbeats 650000 in
private theorem seamChart :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ e : Bool, ∃ c : OpenPartialHomeomorph (Circle × Completion.SeamTime d)
      (Completion.Surface d),
    (⇑c = seamSurface d e) ∧ c.source = Set.univ ∧
    c.target = Set.range (seamSurface d e) ∧
    ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞ c.symm c.target := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro e
  let φ := seamSurface d e
  have hopen : IsOpenEmbedding φ := by
    cases e <;> simp [φ, seamSurface, G.innerSurfaceSeam_openEmbedding,
      G.outerSurfaceSeam_openEmbedding]
  have himm : IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ φ := by
    cases e <;> simp [φ, seamSurface, G.innerSurfaceSeam_immersion,
      G.outerSurfaceSeam_immersion]
  let : Nonempty (Circle × Completion.SeamTime d) :=
    ⟨(1, positiveToSeam d ⟨1, by change (0 : ℝ) < 1; exact zero_lt_one⟩)⟩
  let c := hopen.toOpenPartialHomeomorph φ
  have htarget : c.target = Set.range φ := by simp [c]
  refine ⟨c, rfl, rfl, htarget, ?_⟩
  intro p hp
  have hr : (φ ∘ c.symm) =ᶠ[𝓝 p] id := by
    filter_upwards [c.open_target.mem_nhds hp] with q hq
    exact c.right_inv hq
  apply ContMDiffAt.contMDiffWithinAt
  exact (ContMDiffAt.iff_comp_isImmersionAt (himm.isImmersionAt (c.symm p))).2
    ⟨c.continuousAt_symm hp, contMDiffAt_id.congr_of_eventuallyEq hr⟩

-- For an inverse seam chart, the restriction to an open set lets us
-- replace the within derivative by the ordinary derivative.
set_option maxHeartbeats 650000 in
private theorem transportedQuadratic :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (k : Representative) (χ : Completion.Surface d → Circle × Completion.SeamTime d)
    (U : Set (Completion.Surface d)), IsOpen U →
    ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞ χ U →
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) =>
        let w := mfderiv (𝓡 2) Completion.surfaceEndModel χ x.proj x.2
        productForm k (χ x.proj).1 w w)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' U) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro k χ U ho hs
  have ht := hs.contMDiffOn_tangentMapWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    ho.uniqueMDiffOn
  apply ((quadraticSmooth k (Completion.seamTimeOpen d)).comp_contMDiffOn ht).congr
  intro x hx
  change productForm k (χ x.proj).1
      (mfderiv (𝓡 2) Completion.surfaceEndModel χ x.proj x.2)
      (mfderiv (𝓡 2) Completion.surfaceEndModel χ x.proj x.2) =
    productForm k (χ x.proj).1
      (mfderivWithin (𝓡 2) Completion.surfaceEndModel χ U x.proj x.2)
      (mfderivWithin (𝓡 2) Completion.surfaceEndModel χ U x.proj x.2)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hx)]

-- Pull back the two coordinates simultaneously. The inverse derivative
-- is injective on the image and cancels the actual forward derivative.
set_option maxHeartbeats 900000 in
private theorem oneSeam :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (e : Bool), IsOpen (Set.range (seamSurface d e)) ∧
  ∃ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) ∧
    (∀ p ∈ Set.range (seamSurface d e), ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) ∧
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' Set.range (seamSurface d e)) ∧
    ∀ (t : Circle × Completion.SeamTime d) (u v : TangentSpace Completion.surfaceEndModel t),
        B (seamSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro e
  obtain ⟨c, hc, hs, ht, hχ⟩ := seamChart d e
  have hf : ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ c := by
    rw [hc]
    exact seamSurface_smooth d e
  have hd : c.MDifferentiable Completion.surfaceEndModel (𝓡 2) :=
    ⟨hf.contMDiffOn.mdifferentiableOn (by simp), hχ.mdifferentiableOn (by simp)⟩
  let k := ASDGeometry.endKnot (K := K) e
  let D : Completion.Surface d → Model 2 →L[ℝ] (Model 1 × ℝ) :=
    fun p => mfderiv (𝓡 2) Completion.surfaceEndModel c.symm p
  let B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
    fun p => show Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ from
      (productForm k (c.symm p).1).bilinearComp (D p) (D p)
  refine ⟨ht ▸ c.open_target, B, ?_, ?_, ?_, ?_⟩
  · intro p u v
    exact productForm_symm k (c.symm p).1 (D p u) (D p v)
  · intro p hp u hu
    have hi : Injective (D p) := hd.symm.mfderiv_injective (show p ∈ c.target from ht.symm ▸ hp)
    exact productForm_pos k _ (D p u) (fun h => hu (hi (h.trans (map_zero _).symm)))
  · rw [← ht]
    exact transportedQuadratic d k c.symm c.target c.open_target hχ
  · intro t u v
    have hsrc : t ∈ c.source := hs.symm ▸ Set.mem_univ t
    have hleft : c.symm (seamSurface d e t) = t := by
      rw [← hc]
      exact c.left_inv hsrc
    have hD (w : TangentSpace Completion.surfaceEndModel t) :
        D (seamSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t w) =
          (w : Model 1 × ℝ) := by
      rw [← hc]
      exact DFunLike.congr_fun (hd.symm_comp_deriv hsrc) w
    change productForm k (c.symm (seamSurface d e t)).1
      (D (seamSurface d e t)
        (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t u))
      (D (seamSurface d e t)
        (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t v)) = _
    rw [hD u, hD v, hleft]
    exact productForm_apply k t.1 u v

-- Only the selected branch must be smooth locally. No discontinuous
-- selection of seam parameters is differentiated across the boundary.
set_option maxHeartbeats 900000 in
theorem seam_product_forms_give_the_surface_metric :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∃ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) ∧
    (∀ p ∈ seamDomain d, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) ∧
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' seamDomain d) ∧
    ∀ (e : Bool) (t : Circle × Completion.SeamTime d) (u v : TangentSpace Completion.surfaceEndModel t),
        B (seamSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  classical
  have hopen := fun e => (oneSeam d e).1
  choose A hsym hpos hsm heval using (fun e => (oneSeam d e).2)
  let B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
    fun p => if p ∈ Set.range (seamSurface d true) then A true p else A false p
  have hbranch (e : Bool) (p : Completion.Surface d)
      (hp : p ∈ Set.range (seamSurface d e)) : B p = A e p := by
    cases e
    · have hn : p ∉ Set.range (seamSurface d true) := fun h =>
        (Set.disjoint_left.mp (seam_ranges_disjoint d)) h hp
      exact ite_eq_right hn
    · exact ite_eq_left hp
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro p u v
    by_cases h : p ∈ Set.range (seamSurface d true)
    · simp only [B, ite_eq_left h]
      exact hsym true p u v
    · simp only [B, ite_eq_right h]
      exact hsym false p u v
  · intro p hp u hu
    obtain ⟨⟨e, t⟩, ht⟩ := seamParameter_exists d ⟨p, hp⟩
    have h : p ∈ Set.range (seamSurface d e) := ⟨t, ht⟩
    rw [hbranch e p h]
    exact hpos e p h u hu
  · intro x hx
    obtain ⟨⟨e, t⟩, ht⟩ := seamParameter_exists d ⟨x.proj, hx⟩
    have h : x.proj ∈ Set.range (seamSurface d e) := ⟨t, ht⟩
    have hπ : ContMDiff (𝓡 2).tangent (𝓡 2) ∞
        (fun y : TangentBundle (𝓡 2) (Completion.Surface d) => y.proj) := contMDiff_proj _
    have hU : (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹'
        Set.range (seamSurface d e) ∈ 𝓝 x :=
      hπ.continuous.continuousAt.preimage_mem_nhds ((hopen e).mem_nhds h)
    apply ContMDiffAt.contMDiffWithinAt
    apply ((hsm e).contMDiffAt hU).congr_of_eventuallyEq
    filter_upwards [hU] with y hy
    exact congrArg (fun b : TangentSpace (𝓡 2) y.proj →L[ℝ]
        TangentSpace (𝓡 2) y.proj →L[ℝ] ℝ => b y.2 y.2) (hbranch e y.proj hy)
  · intro e t u v
    rw [hbranch e _ (Set.mem_range_self t)]
    exact heval e t u v

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∃ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) ∧
    (∀ p ∈ seamDomain d, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) ∧
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' seamDomain d) ∧
    ∀ (e : Bool) (t : Circle × Completion.SeamTime d) (u v : TangentSpace Completion.surfaceEndModel t),
        B (seamSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1 := seam_product_forms_give_the_surface_metric

end KnotHolonomy.ProofExecution20261113.OriginalSeamProductFormsGiveTheSurfaceMetric
