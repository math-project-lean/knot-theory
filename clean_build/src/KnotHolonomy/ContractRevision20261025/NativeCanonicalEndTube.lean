import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureGluing

/-!
An actual uniform normal tube on BOTH cylindrical ends of the GIVEN completion.

The map is the original knot tube followed by the original completed open end.
Its smoothness, open embedding, precise surface preimage and actual invertible
differentials follow from already supplied Geometry fields and the proved
uniform knot tube. No Raw, metric, normal connection, desired integrability,
or replacement completion/bundle is an input to this construction.

This supplies geometric end coordinates for the future joint construction.
Reordering the source to positively oriented Model4 adapted charts, supplying
and gluing the actual metric/reference/normal connection, and proving the two
infinite-end integrals remain separate. In particular, no connection is merely
declared equal to zero in an arbitrary existing Raw.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior

variable {K : Representative} {d : ImmersedDisk K}

abbrev endTubeModel := sourceModel.prod 𝓘(ℝ, ℝ)
abbrev EndTubeSource := Source × Completion.PositiveTime
abbrev EndTubeDomain (L : Representative) (side : Bool) :=
  (tubeDomainOpen (endKnot (K := L) side)) × Completion.PositiveTime

/-- The whole actual tube map. Injectivity is only claimed on its original
proved uniform normal-radius domain. -/
def endTube (d : ImmersedDisk K) (side : Bool) (q : EndTubeSource) : Completion.Ambient d :=
  openEndMap (d := d) side (tubeMap (endKnot (K := K) side) q.1, q.2)

def restrictedEndTube (d : ImmersedDisk K) (side : Bool)
    (q : EndTubeDomain K side) : Completion.Ambient d :=
  endTube d side (q.1.val, q.2)

def openSurfaceEnd (d : ImmersedDisk K) (side : Bool) :
    Circle × Completion.PositiveTime → Completion.Surface d :=
  if side then Completion.outerOpenSurfaceEnd d else Completion.innerOpenSurfaceEnd d

theorem original_openEnd_immersion (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (openEndMap (d := d) side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  cases side
  · exact G.innerOpenEnd_immersion
  · exact G.outerOpenEnd_immersion

theorem original_openEnd_openEmbedding (G : Completion.Geometry d) (side : Bool) :
    IsOpenEmbedding (openEndMap (d := d) side) := by
  cases side
  · exact G.innerOpenEnd_openEmbedding
  · exact G.outerOpenEnd_openEmbedding

/-- The supplied genuine end immersion has equal source and target dimension.
Its actual derivative is therefore bijective, not a chosen coordinate map. -/
theorem original_openEnd_mfderiv_bijective (G : Completion.Geometry d)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Bijective (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) side) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hi := (original_openEnd_immersion G side).mfderiv_injective (by simp) p
  have hdim : Module.finrank ℝ (TangentSpace Completion.ambientEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (openEndMap (d := d) side p)) := by
    change Module.finrank ℝ (Model 3 × ℝ) = Module.finrank ℝ (Model 4)
    simp [Model, Module.finrank_prod]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

/-- Continuous equivalence of the actual tangent spaces, bundled only after
the original immersion's derivative bijectivity has been proved. -/
def originalEndDifferentialEquiv (G : Completion.Geometry d)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace Completion.ambientEndModel p ≃L[ℝ]
      TangentSpace (𝓡 4) (openEndMap (d := d) side p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (LinearEquiv.ofBijective
    (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) side) p).toLinearMap
      (original_openEnd_mfderiv_bijective G side p)).toContinuousLinearEquiv

theorem originalEndDifferentialEquiv_apply (G : Completion.Geometry d)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace Completion.ambientEndModel p,
      originalEndDifferentialEquiv G side p v =
        mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v := by
  intro v
  rfl

theorem endTube_smooth (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff endTubeModel (𝓡 4) ∞ (endTube d side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (original_openEnd_immersion G side).contMDiff.comp
    (((tubeMap_contMDiff (endKnot (K := K) side)).comp contMDiff_fst).prodMk contMDiff_snd)

theorem restrictedEndTube_smooth (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff endTubeModel (𝓡 4) ∞ (restrictedEndTube d side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (endTube_smooth G side).comp
    ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd)

/-- A proved actual uniform open tube, formed from the given end embedding
and the proved original knot tubular homeomorphism. -/
theorem restrictedEndTube_openEmbedding (G : Completion.Geometry d) (side : Bool) :
    IsOpenEmbedding (restrictedEndTube d side) := by
  let L := endKnot (K := K) side
  have htube : IsOpenEmbedding (fun p : tubeDomainOpen L => tubeMap L p.val) := by
    have hfun :
        (Subtype.val : tubeImageOpen L → UnitS3) ∘
          (tubeHomeomorph L : tubeDomainOpen L → tubeImageOpen L) =
        (fun p : tubeDomainOpen L => tubeMap L p.val) := by
      funext p
      exact tubeHomeomorph_apply L p
    rw [← hfun]
    exact ((tubeImageOpen L).isOpen.isOpenEmbedding_subtypeVal).comp
      (tubeHomeomorph L).isOpenEmbedding
  exact (original_openEnd_openEmbedding G side).comp (htube.prodMap IsOpenEmbedding.id)

theorem endTube_derivative (G : Completion.Geometry d) (side : Bool) (q : EndTubeSource) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace endTubeModel q,
      mfderiv endTubeModel (𝓡 4) (endTube d side) q v =
        mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) side)
          (tubeMap (endKnot (K := K) side) q.1, q.2)
          (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) q.1 v.1, v.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  let L := endKnot (K := K) side
  have hT := (tubeMap_contMDiff L).mdifferentiable (by simp) q.1
  have hP : MDifferentiableAt endTubeModel Completion.ambientEndModel
      (Prod.map (tubeMap L) (id : Completion.PositiveTime → Completion.PositiveTime)) q :=
    (((tubeMap_contMDiff L).comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiable (by simp) q
  have hE := (original_openEnd_immersion G side).contMDiff.mdifferentiable (by simp)
    (tubeMap L q.1, q.2)
  have h := mfderiv_comp_apply q hE hP v
  have hPapply :
      mfderiv endTubeModel Completion.ambientEndModel
        (Prod.map (tubeMap L) (id : Completion.PositiveTime → Completion.PositiveTime)) q v =
        (mfderiv sourceModel (𝓡 3) (tubeMap L) q.1 v.1, v.2) := by
    rw [mfderiv_prodMap hT mdifferentiableAt_id, mfderiv_id] <;> rfl
  change mfderiv endTubeModel (𝓡 4) (endTube d side) q v =
    mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) side)
      (tubeMap L q.1, q.2)
      (mfderiv endTubeModel Completion.ambientEndModel
        (Prod.map (tubeMap L) (id : Completion.PositiveTime → Completion.PositiveTime)) q v) at h
  rw [hPapply] at h
  exact h

/-- Every point of the actual uniform tube has an invertible actual
differential. This is before a choice of Model4 source chart or orientation. -/
theorem endTube_mfderiv_bijective (G : Completion.Geometry d)
    (side : Bool) (q : EndTubeSource)
    (hq : q.1 ∈ tubeDomainOpen (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Bijective (mfderiv endTubeModel (𝓡 4) (endTube d side) q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let L := endKnot (K := K) side
  have ht : Bijective (mfderiv sourceModel (𝓡 3) (tubeMap L) q.1) :=
    ((tubeMap_isLocalDiffeomorphOn L ⟨q.1, hq⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hp : Bijective (fun v : TangentSpace endTubeModel q =>
      (mfderiv sourceModel (𝓡 3) (tubeMap L) q.1 v.1, v.2)) := by
    constructor
    · intro v w h
      have hspace : mfderiv sourceModel (𝓡 3) (tubeMap L) q.1 v.1 =
          mfderiv sourceModel (𝓡 3) (tubeMap L) q.1 w.1 :=
        congrArg (fun z : TangentSpace Completion.ambientEndModel
          (tubeMap L q.1, q.2) => z.1) h
      have htime : v.2 = w.2 :=
        congrArg (fun z : TangentSpace Completion.ambientEndModel
          (tubeMap L q.1, q.2) => z.2) h
      exact Prod.ext (ht.1 hspace) htime
    · intro w
      obtain ⟨v, hv⟩ := ht.2 w.1
      exact ⟨(v, w.2), Prod.ext hv rfl⟩
  have he : (fun v => mfderiv endTubeModel (𝓡 4) (endTube d side) q v) =
      (fun v => mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) side)
        (tubeMap L q.1, q.2)
        (mfderiv sourceModel (𝓡 3) (tubeMap L) q.1 v.1, v.2)) :=
    funext (endTube_derivative G side q)
  change Bijective (fun v => mfderiv endTubeModel (𝓡 4) (endTube d side) q v)
  rw [he]
  exact (original_openEnd_mfderiv_bijective G side (tubeMap L q.1, q.2)).comp hp

/-- The exact embedded completed surface is the zero normal coordinate,
throughout the actual proved uniform end tube. -/
theorem restrictedEndTube_surface_iff (G : Completion.Geometry d)
    (side : Bool) (q : EndTubeDomain K side) :
    restrictedEndTube d side q ∈ range (Completion.surfaceMap d) ↔ q.1.val.2 = 0 := by
  have hE : openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d) =
      {p : UnitS3 × Completion.PositiveTime | p.1 ∈ range (endKnot (K := K) side)} := by
    cases side
    · exact G.innerOpenEnd_surface_preimage
    · exact G.outerOpenEnd_surface_preimage
  change (tubeMap (endKnot (K := K) side) q.1.val, q.2) ∈
    openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d) ↔ _
  rw [hE]
  have hq : ‖q.1.val.2‖ ≤ tubeRadius (endKnot (K := K) side) :=
    le_of_lt q.1.property
  exact closedTubeMap_mem_knotImage_iff (endKnot (K := K) side) ⟨q.1.val, hq⟩

theorem endTube_zero (side : Bool) (s : Circle) (t : Completion.PositiveTime) :
    endTube d side ((s, 0), t) =
      Completion.surfaceMap d (openSurfaceEnd d side (s, t)) := by
  cases side <;> simp [endTube, openSurfaceEnd, openEndMap, endKnot,
    Completion.innerOpenEnd, Completion.outerOpenEnd,
    Completion.innerOpenSurfaceEnd, Completion.outerOpenSurfaceEnd, tubeMap_zero]

/-- Exact comparison with the original normal-convention tube in its actual
positive-time domain; the original max in EndTime is reduced only there. -/
theorem endTube_eq_originalEndTube (side : Bool) (z v : Model 2) (hz : 0 < z 1) :
    endTube d side ((Circle.exp (z 0), v), (⟨z 1, hz⟩ : Completion.PositiveTime)) =
      originalEndTube (d := d) side z v := by
  have hmax : max (z 1) 0 ∈ Completion.EndTime := by
    change (0 : ℝ) ≤ max (z 1) 0
    exact le_max_right _ _
  have ht : (⟨z 1, hz.le⟩ : Completion.EndTime) =
      (⟨max (z 1) 0, hmax⟩ : Completion.EndTime) :=
    Subtype.ext (max_eq_left hz.le).symm
  cases side
  · change Completion.innerEndMap d
      (tubeMap unknotRepresentative (Circle.exp (z 0), v),
        (⟨z 1, hz.le⟩ : Completion.EndTime)) =
      Completion.innerEndMap d
      (tubeMap unknotRepresentative (Circle.exp (z 0), v),
        (⟨max (z 1) 0, hmax⟩ : Completion.EndTime))
    exact congrArg (fun t : Completion.EndTime =>
      Completion.innerEndMap d (tubeMap unknotRepresentative (Circle.exp (z 0), v), t)) ht
  · change Completion.outerEnd d
      (tubeMap K (Circle.exp (z 0), v), (⟨z 1, hz.le⟩ : Completion.EndTime)) =
      Completion.outerEnd d
      (tubeMap K (Circle.exp (z 0), v),
        (⟨max (z 1) 0, hmax⟩ : Completion.EndTime))
    exact congrArg (fun t : Completion.EndTime =>
      Completion.outerEnd d (tubeMap K (Circle.exp (z 0), v), t)) ht

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
