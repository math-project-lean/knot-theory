import KnotHolonomy.FullContracts20261013.ASDSetup

noncomputable section
open Set Function Manifold Filter
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
universe u

section OpenImmersionCoordinates
variable {P Q H K : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ P H} {J : ModelWithCorners ℝ Q K}
  [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]

set_option linter.style.haveILetI false in
/-- The actual inverse germ of an open immersion is smooth at the image point. -/
private theorem smooth_open_immersion_inverse
    (f : M → N) (hOpen : Topology.IsOpenEmbedding f) (p : M)
    (hImm : IsImmersionAt I J ∞ f p) :
    ∃ j : N → M, ContMDiffAt J I ∞ j (f p) ∧
      (∀ᶠ x in 𝓝 p, j (f x) = x) ∧ (∀ᶠ y in 𝓝 (f p), f (j y) = y) := by
  obtain ⟨F, hF, hSpace, hf⟩ := hImm
  letI := hF
  letI := hSpace
  let e := hf.domChart.extend I
  let c := hf.codChart.extend J
  let j : N → M := fun y => e.symm ((hf.equiv.symm (c y)).1)
  have heq (x : M) (hx : x ∈ hf.domChart.source) :
      c (f x) = hf.equiv (e x, 0) := by
    have hx' : x ∈ e.source := by simpa only [e, OpenPartialHomeomorph.extend_source] using hx
    have h := hf.writtenInCharts (e.map_source hx')
    change c (f (e.symm (e x))) = hf.equiv (e x, 0) at h
    rwa [e.left_inv hx'] at h
  have hj (x : M) (hx : x ∈ hf.domChart.source) : j (f x) = x := by
    have hx' : x ∈ e.source := by simpa only [e, OpenPartialHomeomorph.extend_source] using hx
    change e.symm ((hf.equiv.symm (c (f x))).1) = x
    rw [heq x hx, hf.equiv.symm_apply_apply, e.left_inv hx']
  have hLocal (x : M) (hx : x ∈ hf.domChart.source) (hx' : f x ∈ hf.codChart.source) :
      ContMDiffAt J I ∞ j (f x) := by
    have hc := hf.codChart.contMDiffAt_extend hf.codChart_mem_maximalAtlas hx'
    have he : e x ∈ e.target := e.map_source (by simpa only [e, OpenPartialHomeomorph.extend_source] using hx)
    have hopen : IsOpen e.target := hf.domChart.isOpen_extend_target
    have hESmooth : ContMDiffOn 𝓘(ℝ, P) I ∞ e.symm e.target :=
      by simpa only [e, OpenPartialHomeomorph.extend_target'] using
        (contMDiffOn_extend_symm hf.domChart_mem_maximalAtlas)
    have hEs := (hESmooth (e x) he).contMDiffAt (hopen.mem_nhds he)
    have hReduce : (hf.equiv.symm (c (f x))).1 = e x := by rw [heq x hx, hf.equiv.symm_apply_apply]
    let L : Q →L[ℝ] P := (ContinuousLinearMap.fst ℝ P F).comp hf.equiv.symm.toContinuousLinearMap
    have hc' : ContMDiffAt J 𝓘(ℝ, P) ∞ (L ∘ c) (f x) :=
      L.contDiff.contMDiff.contMDiffAt.comp _ hc
    exact hEs.comp_of_eq hc' hReduce
  have hU : IsOpen (f '' hf.domChart.source) := hOpen.isOpenMap _ hf.domChart.open_source
  have hNear : ∀ᶠ y in 𝓝 (f p), y ∈ f '' hf.domChart.source :=
    hU.mem_nhds (mem_image_of_mem f hf.mem_domChart_source)
  refine ⟨j, hLocal p hf.mem_domChart_source hf.mem_codChart_source, ?_, ?_⟩
  · exact Filter.mem_of_superset (hf.domChart.open_source.mem_nhds hf.mem_domChart_source) hj
  · filter_upwards [hNear] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [hj x hx]

private theorem open_immersion_has_invertible_differential
    (f : M → N) (hOpen : Topology.IsOpenEmbedding f) (p : M)
    (hImm : IsImmersionAt I J ∞ f p) :
    (mfderiv I J f p).IsInvertible := by
  obtain ⟨j, hj, hL, hR⟩ := smooth_open_immersion_inverse f hOpen p hImm
  have hqp : j (f p) = p := hL.self_of_nhds
  have hf := hImm.contMDiffAt.mdifferentiableAt (by simp)
  have hJ := hj.mdifferentiableAt (by simp)
  let d := mfderiv I J f p
  let di := mfderiv J I j (f p)
  have hL' : (j ∘ f) =ᶠ[𝓝 p] id := hL
  have hR' : (f ∘ j) =ᶠ[𝓝 (f p)] id := hR
  have hLeft : di.comp d = ContinuousLinearMap.id ℝ _ := by
    have h := mfderiv_comp p hJ hf
    rw [hL'.mfderiv_eq, mfderiv_id] at h
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h v
    exact hv.symm
  have hRight : d.comp di = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    have h := mfderiv_comp_apply_of_eq (x := f p) (y := p) hf hJ hqp v
    rw [hR'.mfderiv_eq, mfderiv_id] at h
    change v = (d.comp di) v at h
    exact h.symm
  exact ContinuousLinearMap.IsInvertible.of_inverse hRight hLeft


end OpenImmersionCoordinates

private theorem complementInclusionInvertible
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q).IsInvertible := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
  have hImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ inc q :=
    IsImmersionAtOfComplement.of_opens G.complementOpen q
  let L : Model 4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) inc q
  have hi : Injective L.toLinearMap := hImm.mfderiv_injective (by simp)
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

private theorem openEndEmbedding
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) (side : Bool) :
    Topology.IsOpenEmbedding (ASDGeometry.openEndMap (d := d) side) := by
  cases side
  · exact G.innerOpenEnd_openEmbedding
  · exact G.outerOpenEnd_openEmbedding

private theorem openEndImmersion
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (ASDGeometry.openEndMap (d := d) side) := by
  cases side
  · exact G.innerOpenEnd_immersion
  · exact G.outerOpenEnd_immersion

/-- The boundary point of an attached ray is constant across the defining seam. -/
private def collapseEnd {K : Representative} (d : ImmersedDisk K) :
    Completion.Ambient d → GlobalBlowup d :=
  Quotient.lift (Sum.elim id (fun a : Completion.AmbientBoundary d × Completion.EndTime => a.1.val))
    (by
      intro x y h
      change Relation.EqvGen (Completion.seam (Completion.AmbientBoundary d)) x y at h
      induction h with
      | rel _ _ h => obtain ⟨a, rfl, rfl⟩ := h; rfl
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

private theorem openEndRangesDisjoint {K : Representative} (d : ImmersedDisk K) :
    Disjoint (range (ASDGeometry.openEndMap (d := d) false))
      (range (ASDGeometry.openEndMap (d := d) true)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, rfl⟩ ⟨b, h⟩
  have hBoundary := congrArg (collapseEnd d) h
  change globalOuterCollar d (b.1, globalCollarTimeZero d) =
    globalInnerCollar d (a.1, globalCollarTimeZero d) at hBoundary
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
    ⟨(b.1, globalCollarTimeZero d), rfl⟩
    ⟨(a.1, globalCollarTimeZero d), hBoundary.symm⟩

/-- The literal end tangent readout is invertible and its end parameters are unique. -/
theorem the_original_perturbed_open_ends_have_their_actual_inverse_tangents :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∃ D : ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
        TangentSpace Completion.ambientEndModel p ≃L[ℝ]
          TangentSpace (𝓡 4) (ASDGeometry.endPoint S.completion side p hp),
      ∀ side p hp v, D side p hp v = ASDGeometry.endVector S.completion side p hp v) ∧
    (∀ (side side' : Bool) (p p' : UnitS3 × Completion.PositiveTime),
      ASDGeometry.openEndMap (d := d) side p = ASDGeometry.openEndMap (d := d) side' p' →
        side = side' ∧ p = p') := by
  intro K d ν omega S
  let G := S.completion
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  constructor
  · have hInvertible (side : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
        ((ASDGeometry.inclusionDerivativeInverse G (ASDGeometry.endPoint G side p hp)).comp
          (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) p)).IsInvertible := by
      have hEnd := open_immersion_has_invertible_differential (ASDGeometry.openEndMap (d := d) side)
        (openEndEmbedding G side) p ((openEndImmersion G side).isImmersionAt p)
      have hInclusion := complementInclusionInvertible G (ASDGeometry.endPoint G side p hp)
      exact hInclusion.inverse.comp hEnd
    refine ⟨fun side p hp => (hInvertible side p hp).choose, ?_⟩
    intro side p hp v
    exact DFunLike.congr_fun (hInvertible side p hp).choose_spec v
  · intro side side' p p' h
    cases side <;> cases side'
    · exact ⟨rfl, (openEndEmbedding G false).injective h⟩
    · exact ((Set.disjoint_left.mp (openEndRangesDisjoint d)) ⟨p, rfl⟩ ⟨p', h.symm⟩).elim
    · exact ((Set.disjoint_left.mp (openEndRangesDisjoint d)) ⟨p', h.symm⟩ ⟨p, rfl⟩).elim
    · exact ⟨rfl, (openEndEmbedding G true).injective h⟩

#print axioms the_original_perturbed_open_ends_have_their_actual_inverse_tangents

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
