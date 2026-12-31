import KnotHolonomy.Handoff20261011.TargetUpperGenus

/-!
# Actual same-carrier core loops and generated normal variation

The physical band-core loops represent the released rational singular H₁ basis.
They are mapped into the literal reflected Seifert embedding. The normal
variation is constructed from the generated unit normal and the actual sphere
chart and whole-sphere motion. Uniform push-off disjointness, integer linking,
and realization of the written Seifert matrix are not asserted here.
-/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Handoff20261011.TargetSeifertPairing
open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open DoubleTwistSeifertPositiveBandSurface
open ActualMirrorSignedDisk12 ActualTranEqualBoxAmbient12
open OrthogonalKnotTransport (transportRepresentative)

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) :=
  positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

/-- The same actual oriented carrier, postcomposed with the fixed sphere reflection. -/
def targetSeifertSurface : SurfaceGenus.SeifertSurface
    (DoubleTwistSeifertGenusUpper.actualSurface m hm)
    (transportRepresentative reflection (OrientedDoubleTwistEmbedding.actualRepresentative m)) :=
  TargetUpperGenus.transportSeifertSurface reflection
    (DoubleTwistSeifertGenusUpper.actualSeifertSurface m hm)

@[simp] theorem targetSeifertSurface_embedding (p : PositiveCarrier m hm) :
    (targetSeifertSurface m hm).embedding p = TwoTermRationalNumerator.spherePlaneMirror
      (DoubleTwistSeifertSphereBridge.originalEmbedding m hm p) := rfl

/-- The representative here is exactly a representative of the fixed Tran target. -/
theorem targetSeifertSurface_knot (hm2 : 2 ≤ m) :
    KnotType.mk (transportRepresentative reflection
      (OrientedDoubleTwistEmbedding.actualRepresentative m)) =
      KnotHolonomy.Topology.SignedConwayTwoBox.signedConwayKnot
        .tran m m .positive .negative := by
  rw [reflection_representative_exact]
  exact mirror_actualKnot_eq_intended m hm2

/-- Reverse the two physical-band indices on the literal same carrier. -/
def carrierBasis : Module.Basis (Fin 2) ℚ (SurfaceHomology.H1Q (PositiveCarrier m hm)) :=
  (SeifertPositiveSurfaceSpine.surfaceHomologyBasis m hm).reindex Fin.revPerm

/-- These are the actual band-axis loops, with the final reversed band order. -/
def carrierLoop (i : Fin 2) :
    Path (SeifertPositiveSurfaceSpine.surfaceBase m hm)
      (SeifertPositiveSurfaceSpine.surfaceBase m hm) :=
  SeifertPositiveSurfaceSpine.physicalCoreLoop m hm (Fin.rev i)

theorem carrierBasis_eq_loopClass (i : Fin 2) :
    carrierBasis m hm i = KnotHolonomy.Topology.SingularLoopClass.loopClass
      (carrierLoop m hm i) := by
  simpa only [carrierBasis, Module.Basis.reindex_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, carrierLoop] using
    SeifertPositiveSurfaceSpine.surfaceHomologyBasis_physicalCoreLoop m hm (Fin.rev i)

/-- A genuine actual normal variation in the original Euclidean band chart. -/
def rawNormalOffset (ε : ℝ) (p : PositiveCarrier m hm) : Space :=
  (p : Space) + ε • positiveUnitNormal m hm p

@[simp] theorem rawNormalOffset_zero (p : PositiveCarrier m hm) :
    rawNormalOffset m hm 0 p = (p : Space) := by simp [rawNormalOffset]

theorem rawNormalOffset_contMDiff (ε : ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (rawNormalOffset m hm ε) := by
  have hε : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun _ : PositiveCarrier m hm => ε) :=
    contMDiff_const
  exact (positiveInclusion_contMDiff m hm).add
    (hε.smul (positiveUnitNormal_contMDiff m hm))

theorem rawNormalOffset_joint_contMDiff :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡∂ 2)) 𝓘(ℝ, Space) ∞
      (fun q : ℝ × PositiveCarrier m hm => rawNormalOffset m hm q.1 q.2) :=
  ((positiveInclusion_contMDiff m hm).comp contMDiff_snd).add
    (contMDiff_fst.smul ((positiveUnitNormal_contMDiff m hm).comp contMDiff_snd))

/-- The actual real time derivative of this variation is the generated unit normal. -/
theorem rawNormalOffset_hasDerivAt (p : PositiveCarrier m hm) (ε : ℝ) :
    HasDerivAt (fun t : ℝ => rawNormalOffset m hm t p) (positiveUnitNormal m hm p) ε := by
  simpa [rawNormalOffset] using
    ((hasDerivAt_id ε).smul_const (positiveUnitNormal m hm p)).const_add (p : Space)

theorem generatedNormal_ne_zero (p : PositiveCarrier m hm) :
    positiveUnitNormal m hm p ≠ 0 := by
  intro h
  have hu := positiveUnitNormal_dotProduct_unit m hm p
  simp only [h, dotProduct_zero, zero_ne_one] at hu

/-- Distinct times give distinct points along each actual normal fiber. -/
theorem rawNormalOffset_time_injective (p : PositiveCarrier m hm) :
    Injective (fun ε : ℝ => rawNormalOffset m hm ε p) := by
  intro ε δ h
  exact smul_left_injective ℝ (generatedNormal_ne_zero m hm p) (add_left_cancel h)

/-- The generated normal and the actual native inclusion tangent have trivial
intersection. This is pointwise transversality, not uniform tubular disjointness. -/
theorem raw_tangent_normal_eq_zero_iff (p : PositiveCarrier m hm)
    (v : TangentSpace (𝓡∂ 2) p) (t : ℝ) :
    mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p v +
      t • positiveUnitNormal m hm p = 0 ↔ v = 0 ∧ t = 0 := by
  constructor
  · intro h
    have hd := congrArg (fun w : Space => dotProduct (positiveUnitNormal m hm p) w) h
    have horth := positiveUnitNormal_native_dotProduct_orthogonal m hm p v
    have ht : t = 0 := by
      simpa only [dotProduct_add, dotProduct_smul, horth,
        positiveUnitNormal_dotProduct_unit, smul_eq_mul, mul_one, zero_add, dotProduct_zero] using hd
    have hv : mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p v = 0 := by
      simpa only [ht, zero_smul, add_zero] using h
    have hinj := (positiveNativeInclusion m hm).isSmoothEmbedding.isImmersion.mfderiv_injective
      (by simp) p
    have hmv : mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p v =
        mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p 0 := by
      simpa only [map_zero] using hv
    have hv0 : v = 0 := by
      apply hinj
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : Space)).injective
      exact hmv
    exact ⟨hv0, ht⟩
  · rintro ⟨rfl, rfl⟩
    simp only [map_zero, zero_smul, add_zero]

/-- The real sphere variation obtained from the actual whole-sphere motion.
The parameter is reversed before reflection. Positive target coorientation and
uniform two-sided separation still require their own proofs. -/
def targetNormalOffset (ε : ℝ) (p : PositiveCarrier m hm) : S3 :=
  TwoTermRationalNumerator.spherePlaneMirror
    ((originalSphereMotion m hm).final.symm
      (OrientedSphereChart.embedding (rawNormalOffset m hm (-ε) p)))

theorem targetNormalOffset_contMDiff (ε : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (targetNormalOffset m hm ε) :=
  TwoTermRationalNumerator.spherePlaneMirror.contMDiff.comp
    ((originalSphereMotion m hm).final.symm.contMDiff.comp
      (OrientedSphereChart.embedding.contMDiff.comp (rawNormalOffset_contMDiff m hm (-ε))))

theorem targetNormalOffset_joint_contMDiff :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡∂ 2)) (𝓡 3) ∞
      (fun q : ℝ × PositiveCarrier m hm => targetNormalOffset m hm q.1 q.2) := by
  have hraw : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡∂ 2)) 𝓘(ℝ, Space) ∞
      (fun q : ℝ × PositiveCarrier m hm => rawNormalOffset m hm (-q.1) q.2) :=
    ((positiveInclusion_contMDiff m hm).comp contMDiff_snd).add
      (contMDiff_fst.neg.smul ((positiveUnitNormal_contMDiff m hm).comp contMDiff_snd))
  exact TwoTermRationalNumerator.spherePlaneMirror.contMDiff.comp
    ((originalSphereMotion m hm).final.symm.contMDiff.comp
      (OrientedSphereChart.embedding.contMDiff.comp hraw))

@[simp] theorem targetNormalOffset_zero (p : PositiveCarrier m hm) :
    targetNormalOffset m hm 0 p = (targetSeifertSurface m hm).embedding p := by
  rw [targetSeifertSurface_embedding, DoubleTwistSeifertSphereBridge.originalEmbedding_same_pullback]
  simp only [targetNormalOffset, neg_zero, rawNormalOffset_zero]

/-- Pointwise time injectivity survives the actual chart, diffeomorphism and mirror. -/
theorem targetNormalOffset_time_injective (p : PositiveCarrier m hm) :
    Injective (fun ε : ℝ => targetNormalOffset m hm ε p) := by
  intro ε δ h
  apply neg_injective
  apply rawNormalOffset_time_injective m hm p
  apply OrientedSphereChart.chartMap_injective
  apply (originalSphereMotion m hm).final.symm.injective
  exact TwoTermRationalNumerator.spherePlaneMirror.injective h

/-- All two-fiber coincidences, not just fixed-fiber coincidences, are transported
faithfully to the original actual Euclidean normal variation. -/
theorem targetNormalOffset_eq_iff_raw (ε δ : ℝ) (p q : PositiveCarrier m hm) :
    targetNormalOffset m hm ε p = targetNormalOffset m hm δ q ↔
      rawNormalOffset m hm (-ε) p = rawNormalOffset m hm (-δ) q := by
  constructor
  · intro h
    apply OrientedSphereChart.chartMap_injective
    apply (originalSphereMotion m hm).final.symm.injective
    exact TwoTermRationalNumerator.spherePlaneMirror.injective h
  · intro h
    exact congrArg (fun x => TwoTermRationalNumerator.spherePlaneMirror
      ((originalSphereMotion m hm).final.symm (OrientedSphereChart.embedding x))) h

/-- Exact reduction of separation from the entire actual target surface.
The missing uniform separation lemma can be proved in the Euclidean carrier. -/
theorem targetNormalOffset_eq_surface_iff_raw (ε : ℝ) (p q : PositiveCarrier m hm) :
    targetNormalOffset m hm ε p = (targetSeifertSurface m hm).embedding q ↔
      rawNormalOffset m hm (-ε) p = (q : Space) := by
  rw [← targetNormalOffset_zero, targetNormalOffset_eq_iff_raw]
  simp only [neg_zero, rawNormalOffset_zero]
/-- A nonzero time leaves the surface at this same carrier point only. -/
theorem targetNormalOffset_eq_embedding_iff (ε : ℝ) (p : PositiveCarrier m hm) :
    targetNormalOffset m hm ε p = (targetSeifertSurface m hm).embedding p ↔ ε = 0 := by
  rw [← targetNormalOffset_zero]
  exact (targetNormalOffset_time_injective m hm p).eq_iff

/-- Opposite nonzero times are separated on a fixed fiber. No statement about
points on two different fibers, or about whole curve ranges, follows from this. -/
theorem targetNormalOffset_opposite_time_ne (ε : ℝ) (hε : ε ≠ 0)
    (p : PositiveCarrier m hm) :
    targetNormalOffset m hm ε p ≠ targetNormalOffset m hm (-ε) p := by
  intro h
  have ht := targetNormalOffset_time_injective m hm p h
  apply hε
  linarith
/-- Each actual offset maps the physical carrier loop to an actual ambient loop. -/
def targetOffsetLoop (ε : ℝ) (i : Fin 2) :
    Path (targetNormalOffset m hm ε (SeifertPositiveSurfaceSpine.surfaceBase m hm))
      (targetNormalOffset m hm ε (SeifertPositiveSurfaceSpine.surfaceBase m hm)) :=
  (carrierLoop m hm i).map ((targetNormalOffset_contMDiff m hm ε).continuous)

@[simp] theorem targetOffsetLoop_apply (ε : ℝ) (i : Fin 2) (s : unitInterval) :
    targetOffsetLoop m hm ε i s = targetNormalOffset m hm ε (carrierLoop m hm i s) := rfl

/-- Genuine rational loop-class naturality for the actual offset of the actual basis.
This is ambient H₁ naturality and is not a linking pairing computation. -/
theorem targetOffsetLoop_homology (ε : ℝ) (i : Fin 2) :
    (SurfaceHomology.H1Functor.map (TopCat.ofHom
      (⟨targetNormalOffset m hm ε, (targetNormalOffset_contMDiff m hm ε).continuous⟩ :
        C(PositiveCarrier m hm, S3)))).hom (carrierBasis m hm i) =
      KnotHolonomy.Topology.SingularLoopClass.loopClass (targetOffsetLoop m hm ε i) := by
  rw [carrierBasis_eq_loopClass]
  exact KnotHolonomy.Topology.SingularLoopNaturality.loopClass_map _ _

end KnotHolonomy.Handoff20261011.TargetSeifertPairing