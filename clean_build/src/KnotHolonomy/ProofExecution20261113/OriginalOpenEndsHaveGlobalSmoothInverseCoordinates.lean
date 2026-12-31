import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open ASDGeometry
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalOpenEndsHaveGlobalSmoothInverseCoordinates

variable {K : Representative} {d : ImmersedDisk K}

-- Both sides use the positive parameter. No time reflection is made in
-- the chart or in its tangent map.
private theorem embedding (G : Completion.Geometry d) (e : Bool) :
    IsOpenEmbedding (openEndMap (d := d) e) := by
  cases e
  · exact G.innerOpenEnd_openEmbedding
  · exact G.outerOpenEnd_openEmbedding

private theorem immersion (G : Completion.Geometry d) (e : Bool) :
    letI := G.ambientCharts
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (openEndMap (d := d) e) := by
  cases e
  · exact G.innerOpenEnd_immersion
  · exact G.outerOpenEnd_immersion

-- Smoothness of the inverse follows from the immersion criterion. In
-- particular the right inverse identity must hold on a neighborhood in
-- the ambient manifold, not just pointwise along a parametrized curve.
set_option maxHeartbeats 900000 in
private theorem inverseSmooth (G : Completion.Geometry d) (e : Bool)
    (H : OpenPartialHomeomorph (UnitS3 × Completion.PositiveTime) (Completion.Ambient d))
    (hH : ⇑H = openEndMap (d := d) e) :
    letI := G.ambientCharts
    ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ H.symm H.target := by
  let := G.ambientCharts
  let := G.ambientManifold
  have hi : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ H := by
    rw [hH]
    exact immersion G e
  intro q hq
  have he : H ∘ H.symm =ᶠ[𝓝 q] id := by
    filter_upwards [H.open_target.mem_nhds hq] with y hy
    exact H.right_inv hy
  have hs : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (H ∘ H.symm) q :=
    contMDiffAt_id.congr_of_eventuallyEq he
  have hj : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ H.symm q :=
    (ContMDiffAt.iff_comp_isImmersionAt (hi.isImmersionAt (H.symm q))).2
      ⟨H.continuousAt_symm hq, hs⟩
  exact hj.contMDiffWithinAt

-- A point is only needed to totalize the inverse outside the open image.
-- The embedded boundary knot gives such a point without an extra input.
set_option maxHeartbeats 900000 in
private theorem endChart (G : Completion.Geometry d) (e : Bool) :
    letI := G.ambientCharts
    let E := openEndMap (d := d) e
    ∃ D : PartialDiffeomorph Completion.ambientEndModel (𝓡 4)
        (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) ∞,
      ⇑D = E ∧ D.source = univ ∧ D.target = range E := by
  let := G.ambientCharts
  let := G.ambientManifold
  let : Nonempty (UnitS3 × Completion.PositiveTime) :=
    ⟨(K (Circle.exp 0), ⟨1, by change (0 : ℝ) < 1; exact zero_lt_one⟩)⟩
  let E := openEndMap (d := d) e
  have ho : IsOpenEmbedding E := embedding G e
  let H := ho.toOpenPartialHomeomorph E
  have hf : ⇑H = E := rfl
  have ht : H.target = range E := by
    simp only [H, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  have hs : ContMDiffOn Completion.ambientEndModel (𝓡 4) ∞ H H.source :=
    (immersion G e).contMDiff.contMDiffOn
  let D : PartialDiffeomorph Completion.ambientEndModel (𝓡 4)
      (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) ∞ :=
    { toPartialEquiv := H.toPartialEquiv
      open_source := H.open_source
      open_target := H.open_target
      contMDiffOn_toFun := hs
      contMDiffOn_invFun := inverseSmooth G e H hf }
  exact ⟨D, hf, rfl, ht⟩

-- The inverse differential is evaluated at E p, so both identities
-- use the original source tangent space at p.
set_option maxHeartbeats 900000 in
private theorem inverseDifferential (G : Completion.Geometry d) (e : Bool) :
    letI := G.ambientCharts
    let E := openEndMap (d := d) e
    ∀ D : PartialDiffeomorph Completion.ambientEndModel (𝓡 4)
        (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) ∞,
    ⇑D = E → D.source = univ →
    ∀ p : UnitS3 × Completion.PositiveTime,
    let A := mfderiv Completion.ambientEndModel (𝓡 4) E p
    let B := mfderiv (𝓡 4) Completion.ambientEndModel D.symm (E p)
    Bijective A ∧ (∀ v, B (A v) = v) ∧ (∀ w, A (B w) = w) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro E D hD hsrc p
  let H := D.toOpenPartialHomeomorph
  have hd : H.MDifferentiable Completion.ambientEndModel (𝓡 4) :=
    ⟨D.contMDiffOn.mdifferentiableOn (by simp),
      D.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  have hp : p ∈ H.source := by
    change p ∈ D.source
    rw [hsrc]
    exact mem_univ _
  have h : ⇑H = E := hD
  rw [← h]
  let L := hd.mfderiv hp
  exact ⟨L.bijective, fun v => L.symm_apply_apply v, fun w => L.apply_symm_apply w⟩

-- The actual vector in the complement uses the inverse of the open
-- inclusion derivative, which is the identity in the induced charts.
set_option maxHeartbeats 900000 in
private theorem liftDifferential (G : Completion.Geometry d) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts
    let E := openEndMap (d := d) e
    let A := mfderiv Completion.ambientEndModel (𝓡 4) E p
    let ι := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
    Bijective A →
    Bijective (endVector G e p hp) ∧
    ∀ v, mfderiv (𝓡 4) (𝓡 4) ι (endPoint G e p hp)
      (endVector G e p hp v) = A v := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro E A ι hA
  let q := endPoint G e p hp
  have he (v : TangentSpace Completion.ambientEndModel p) :
      (endVector G e p hp v : Model 4) = A v :=
    original_complement_inclusion_inverse_is_identity G q (A v)
  constructor
  · constructor
    · intro u v huv
      apply hA.1
      exact (he u).symm.trans (huv.trans (he v))
    · intro w
      obtain ⟨v, hv⟩ := hA.2 w
      exact ⟨v, (he v).trans hv⟩
  · intro v
    unfold ι
    rw [original_complement_inclusion_derivative_is_identity G (endPoint G e p hp)]
    exact he v

set_option maxHeartbeats 900000 in
theorem openEndCoordinates :
    ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    let E := openEndMap (d := d) e
    let ι := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
    ∃ D : PartialDiffeomorph Completion.ambientEndModel (𝓡 4)
        (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) ∞,
      ⇑D = E ∧ D.source = univ ∧ D.target = range E ∧
      ContMDiff Completion.ambientEndModel (𝓡 4) ∞ E ∧
      (∀ p, D.symm (E p) = p) ∧
      (∀ q ∈ range E, E (D.symm q) = q) ∧
      ∀ p : UnitS3 × Completion.PositiveTime,
      let A := mfderiv Completion.ambientEndModel (𝓡 4) E p
      let B := mfderiv (𝓡 4) Completion.ambientEndModel D.symm (E p)
      Bijective A ∧ (∀ v, B (A v) = v) ∧ (∀ w, A (B w) = w) ∧
      ∀ hp : E p ∉ range (Completion.surfaceMap d),
        Bijective (endVector G e p hp) ∧
        ∀ v, mfderiv (𝓡 4) (𝓡 4) ι (endPoint G e p hp)
          (endVector G e p hp v) = A v := by
  intro K d e G
  let := G.ambientCharts
  let := G.ambientManifold
  dsimp only
  obtain ⟨D, hD, hsrc, htgt⟩ := endChart G e
  refine ⟨D, hD, hsrc, htgt, (immersion G e).contMDiff, ?_, ?_, ?_⟩
  · intro p
    rw [← hD]
    exact D.toOpenPartialHomeomorph.left_inv
      (show p ∈ D.source by rw [hsrc]; exact mem_univ _)
  · intro q hq
    rw [← hD]
    exact D.toOpenPartialHomeomorph.right_inv (show q ∈ D.target by rwa [htgt])
  · intro p
    obtain ⟨hA, hL, hR⟩ := inverseDifferential G e D hD hsrc p
    exact ⟨hA, hL, hR, fun hp => liftDifferential G e p hp hA⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    let E := openEndMap (d := d) e
    let ι := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
    ∃ D : PartialDiffeomorph Completion.ambientEndModel (𝓡 4)
        (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) ∞,
      ⇑D = E ∧ D.source = univ ∧ D.target = range E ∧
      ContMDiff Completion.ambientEndModel (𝓡 4) ∞ E ∧
      (∀ p, D.symm (E p) = p) ∧
      (∀ q ∈ range E, E (D.symm q) = q) ∧
      ∀ p : UnitS3 × Completion.PositiveTime,
      let A := mfderiv Completion.ambientEndModel (𝓡 4) E p
      let B := mfderiv (𝓡 4) Completion.ambientEndModel D.symm (E p)
      Bijective A ∧ (∀ v, B (A v) = v) ∧ (∀ w, A (B w) = w) ∧
      ∀ hp : E p ∉ range (Completion.surfaceMap d),
        Bijective (endVector G e p hp) ∧
        ∀ v, mfderiv (𝓡 4) (𝓡 4) ι (endPoint G e p hp)
          (endVector G e p hp v) = A v := openEndCoordinates

end KnotHolonomy.ProofExecution20261113.OriginalOpenEndsHaveGlobalSmoothInverseCoordinates
