import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasSmoothQuotientCharts
import KnotHolonomy.ProofExecution20261113.OriginalClosedEndsDetectTheAmbientEndRegion
import KnotHolonomy.ProofExecution20261113.OriginalSeamCutoffLeavesAFiniteNormalChartCover
import KnotHolonomy.ProofExecution20261113.CompletionRelativeNormalMetric

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open CompletionRelativeNormalMetric
open OriginalCompletedNormalBundleHasSmoothQuotientCharts
open OriginalClosedEndsDetectTheAmbientEndRegion
open OriginalSeamCutoffLeavesAFiniteNormalChartCover

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalMetricGivesASmoothSquaredRadius

-- Evaluate the metric section pulled back along the projection on the
-- tautological vector twice. The two maps into the total space are both id.
set_option maxHeartbeats 600000 in
private theorem smoothSquare :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ContMDiff J 𝓘(ℝ, ℝ) ∞ q := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  obtain ⟨hbundle, _, hproj, _⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  let := hbundle
  have hmetric := (relativeInnerCLM_smooth d).comp hproj
  have hid : ContMDiff J J ∞ (id : NormalTotal d → NormalTotal d) := contMDiff_id
  have hpair : ContMDiff J ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : NormalTotal d =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial (Completion.Surface d) ℝ)
          x.proj (relativeInnerCLM d x.proj x.snd x.snd)) := by
    exact ContMDiff.clm_bundle_apply₂ (𝕜 := ℝ) (IB := 𝓡 2) (IM := J)
      (F₁ := Model 2) (F₂ := Model 2) (F₃ := ℝ)
      (E₁ := CompletedNormalFiber d) (E₂ := CompletedNormalFiber d)
      (E₃ := Bundle.Trivial (Completion.Surface d) ℝ)
      (b := fun x : NormalTotal d => x.proj)
      (ψ := fun x : NormalTotal d => relativeInnerCLM d x.proj)
      (v := fun x : NormalTotal d => x.snd)
      (w := fun x : NormalTotal d => x.snd) hmetric hid hid
  change ContMDiff J 𝓘(ℝ, ℝ) ∞
    (fun x : NormalTotal d => relativeInner d x.proj x.snd x.snd)
  intro x
  have hx := hpair x
  rw [contMDiffAt_totalSpace] at hx
  exact hx.2

-- The metric is positive definite on the quotient itself. This argument
-- uses its actual scalar law and does not install a norm on each fiber.
set_option maxHeartbeats 600000 in
private theorem squareLaws :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  (∀ x, 0 ≤ q x) ∧
  (∀ x, q x = 0 ↔ x.snd = 0) ∧
  (∀ x, 0 < q x ↔ x.snd ≠ 0) ∧
  (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
    q ⟨p, t • u⟩ = t ^ 2 * q ⟨p, u⟩) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  have hz (p : Completion.Surface d) : relativeInner d p 0 0 = 0 := by
    have h := relativeInner_smul_left d p 0 0 0
    rw [zero_smul, zero_mul] at h
    exact h
  have hzero (x : NormalTotal d) : q x = 0 ↔ x.snd = 0 := by
    constructor
    · intro hx
      by_contra hn
      exact (relativeInner_positive d x.proj x.snd hn).ne' hx
    · intro hx
      change relativeInner d x.proj x.snd x.snd = 0
      rw [hx]
      exact hz x.proj
  have hpos (x : NormalTotal d) : 0 < q x ↔ x.snd ≠ 0 := by
    exact ⟨fun hx hn => hx.ne' ((hzero x).mpr hn),
      relativeInner_positive d x.proj x.snd⟩
  refine ⟨?_, hzero, hpos, ?_⟩
  · intro x
    by_cases hx : x.snd = 0
    · exact le_of_eq ((hzero x).mpr hx).symm
    · exact ((hpos x).mpr hx).le
  · intro p u t
    change relativeInner d p (t • u) (t • u) = t ^ 2 * relativeInner d p u u
    rw [relativeInner_smul_left, relativeInner_symmetric d p u (t • u),
      relativeInner_smul_left, pow_two, mul_assoc]

-- The cutoff equals one throughout a neighborhood of both closed ends.
-- Evaluate on the full seam before imposing the positive-time condition.
set_option maxHeartbeats 600000 in
private theorem seamSquare :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (e : Bool) (t : Circle × Completion.SeamTime d),
    normalCutoff d (seamSurface d e t) = 1 → ∀ v : Model 2,
    q ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = ‖v‖ ^ 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro e t hone v
  rw [relativeInner_full_value]
  simp only [hone, one_mul, sub_self, zero_mul, add_zero]
  rw [seamInnerAt_parameter, seamFiberInner_native, real_inner_self_eq_norm_sq]

-- Transport the lift as a linear map before evaluating it. Equality of
-- the resulting total-space points avoids dependent rewrites downstream.
private theorem liftValue {K : Representative} (d : ImmersedDisk K)
    {a b : Completion.Surface d} (hab : a = b)
    (L : Model 2 →L[ℝ] CompletedNormalFiber d a)
    (R : Model 2 →L[ℝ] CompletedNormalFiber d b)
    (h : Eq.mp (congrArg (fun s => Model 2 →L[ℝ] CompletedNormalFiber d s) hab) L = R)
    (v : Model 2) :
    (⟨a, L v⟩ : NormalTotal d) = ⟨b, R v⟩ := by
  subst b
  change L = R at h
  rw [h]

set_option maxHeartbeats 600000 in
private theorem agreeOnPositiveTime :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    q ⟨endSurface d e p, endNormalFrame d e p v⟩ = ‖v‖ ^ 2) ∧
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    let t := (p.1, positiveToSeam d p.2)
    (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) =
      ⟨endSurface d e p, endNormalFrame d e p v⟩) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  have heq (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2) :
      let t := (p.1, positiveToSeam d p.2)
      (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) =
        ⟨endSurface d e p, endNormalFrame d e p v⟩ := by
    dsimp only
    rw [seamNormalFrame_apply, endNormalFrame_apply]
    exact liftValue d (seamSurface_positive d e p)
      (seamNormalLift d e (p.1, positiveToSeam d p.2))
      (endNormalLift d e p) (seamNormalLift_positive d e p) v
  refine ⟨?_, heq⟩
  intro e p v
  have hmem := ((closed_ends_detect_the_ambient_end_region d).2.2.1 e p).2.1
  have hone := (the_seam_cutoff_leaves_a_finite_normal_chart_cover d).2.2.2.1
  have hcut : normalCutoff d (seamSurface d e (p.1, positiveToSeam d p.2)) = 1 :=
    hone.self_of_nhdsSet _ hmem
  change q ⟨endSurface d e p, endNormalFrame d e p v⟩ = ‖v‖ ^ 2
  rw [← heq e p v]
  exact seamSquare d e (p.1, positiveToSeam d p.2) hcut v

-- The two boundary parametrizations give the signs of the two ends.
private theorem boundaryParameter {K : Representative} (d : ImmersedDisk K)
    (a : Completion.SourceBoundary d) :
    a ∈ range (Completion.outerSourceBoundary d) ∨
      a ∈ range (Completion.innerSourceBoundary d) := by
  have ha := a.property
  change a.val ∈ (𝓡∂ 2).boundary (PuncturedSource d) at ha
  rw [← source_boundary_parametrizations] at ha
  rcases ha with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨s, Subtype.ext hs⟩
  · exact Or.inr ⟨s, Subtype.ext hs⟩

-- At time zero the cylinder is identified with the boundary of the
-- compact surface. All other cylinder representatives have positive time.
private theorem compactAndOpenEnds {K : Representative} (d : ImmersedDisk K) :
  IsCompact (range (Completion.surfaceCore d)) ∧
  ∀ y : Completion.Surface d, y ∈ range (Completion.surfaceCore d) ∨
    ∃ (e : Bool) (p : Circle × Completion.PositiveTime), y = endSurface d e p := by
  let : CompactSpace (PuncturedSource d) :=
    isCompact_iff_compactSpace.mp
      (puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius)
  have hcore : Continuous (Completion.surfaceCore d) :=
    Completion.core_continuous (Completion.SourceBoundary d)
  refine ⟨isCompact_range hcore, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  cases x with
  | inl u => exact Or.inl ⟨u, rfl⟩
  | inr w =>
    obtain ⟨a, t⟩ := w
    change Completion.surfaceEnd d (a, t) ∈ range (Completion.surfaceCore d) ∨
      ∃ (e : Bool) (p : Circle × Completion.PositiveTime),
        Completion.surfaceEnd d (a, t) = endSurface d e p
    by_cases ht : (t : ℝ) = 0
    · have hz : t = Completion.endTimeZero := Subtype.ext ht
      rw [hz]
      exact Or.inl ⟨a.val, Completion.core_eq_end_zero (Completion.SourceBoundary d) a⟩
    · have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.property (Ne.symm ht)
      let s : Completion.PositiveTime := ⟨(t : ℝ), hp⟩
      right
      rcases boundaryParameter d a with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨true, (u, s), rfl⟩
      · exact ⟨false, (u, s), rfl⟩

set_option maxHeartbeats 600000 in
theorem relative_normal_metric_gives_a_smooth_squared_radius :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ContMDiff J 𝓘(ℝ, ℝ) ∞ q ∧
  Continuous q ∧
  (∀ x, 0 ≤ q x) ∧
  (∀ x, q x = 0 ↔ x.snd = 0) ∧
  (∀ x, 0 < q x ↔ x.snd ≠ 0) ∧
  (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
    q ⟨p, t • u⟩ = t ^ 2 * q ⟨p, u⟩) ∧
  (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
    normalCutoff d (seamSurface d e t) = 1 → ∀ v : Model 2,
    q ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = ‖v‖ ^ 2) ∧
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    q ⟨endSurface d e p, endNormalFrame d e p v⟩ = ‖v‖ ^ 2) ∧
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    let t := (p.1, positiveToSeam d p.2)
    (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) =
      ⟨endSurface d e p, endNormalFrame d e p v⟩) ∧
  IsCompact (range (Completion.surfaceCore d)) ∧
  ∀ y : Completion.Surface d, y ∈ range (Completion.surfaceCore d) ∨
    ∃ (e : Bool) (p : Circle × Completion.PositiveTime), y = endSurface d e p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  have hs := smoothSquare d
  obtain ⟨hn, hz, hp, ht⟩ := squareLaws d
  obtain ⟨he, heq⟩ := agreeOnPositiveTime d
  exact ⟨hs, hs.continuous, hn, hz, hp, ht, seamSquare d, he, heq, compactAndOpenEnds d⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ContMDiff J 𝓘(ℝ, ℝ) ∞ q ∧
  Continuous q ∧
  (∀ x, 0 ≤ q x) ∧
  (∀ x, q x = 0 ↔ x.snd = 0) ∧
  (∀ x, 0 < q x ↔ x.snd ≠ 0) ∧
  (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
    q ⟨p, t • u⟩ = t ^ 2 * q ⟨p, u⟩) ∧
  (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
    normalCutoff d (seamSurface d e t) = 1 → ∀ v : Model 2,
    q ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = ‖v‖ ^ 2) ∧
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    q ⟨endSurface d e p, endNormalFrame d e p v⟩ = ‖v‖ ^ 2) ∧
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    let t := (p.1, positiveToSeam d p.2)
    (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) =
      ⟨endSurface d e p, endNormalFrame d e p v⟩) ∧
  IsCompact (range (Completion.surfaceCore d)) ∧
  ∀ y : Completion.Surface d, y ∈ range (Completion.surfaceCore d) ∨
    ∃ (e : Bool) (p : Circle × Completion.PositiveTime), y = endSurface d e p := relative_normal_metric_gives_a_smooth_squared_radius

end KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalMetricGivesASmoothSquaredRadius
