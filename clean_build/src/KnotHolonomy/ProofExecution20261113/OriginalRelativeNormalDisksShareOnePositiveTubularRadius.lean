import KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalMetricGivesASmoothSquaredRadius
import KnotHolonomy.ProofExecution20261113.OriginalTubularInverseHasUniformQuadraticSublevelsOnCompactSets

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
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalTubularInverseHasUniformQuadraticSublevelsOnCompactSets

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalDisksShareOnePositiveTubularRadius

-- A strict radius leaves room on each open end. The compact-core estimate
-- uses the squared radius, whereas the end estimates use the radius.
private theorem commonRadius (K : Representative) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 < ε ∧
      ∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e) := by
  let R : Bool → ℝ := fun e => tubeRadius (ASDGeometry.endKnot (K := K) e)
  have hp (e : Bool) : 0 < R e := tubeRadius_pos _
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hm : 0 < min (Real.sqrt ε) (min (R false) (R true)) :=
    lt_min hs (lt_min (hp false) (hp true))
  obtain ⟨r, hr, hlt⟩ := exists_between hm
  obtain ⟨hrs, hends⟩ := lt_min_iff.mp hlt
  have hsq := (sq_lt_sq₀ hr.le hs.le).mpr hrs
  rw [Real.sq_sqrt hε.le] at hsq
  refine ⟨r, hr, hsq, ?_⟩
  intro e
  cases e
  · exact (lt_min_iff.mp hends).1
  · exact (lt_min_iff.mp hends).2

-- The inverse on the seam has already been fixed. Transport its full
-- value to the native frame, preserving the original radius and target.
set_option maxHeartbeats 600000 in
private theorem nativeDisks :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞),
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    let t := (p.1, positiveToSeam d p.2)
    (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) =
      ⟨endSurface d e p, endNormalFrame d e p v⟩) →
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let t := (p.1, positiveToSeam d p.2)
        let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) →
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro F T heq hdisks e p v hv
  have h := hdisks e p v hv
  have hx := heq e p v
  rw [← hx]
  exact h

-- First split the base, then change the dependent fiber variable. At a
-- positive time the given linear equivalence is onto the entire fiber.
set_option maxHeartbeats 600000 in
private theorem totalSpaceCover :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  (∀ y : Completion.Surface d, y ∈ range (Completion.surfaceCore d) ∨
    ∃ (e : Bool) (p : Circle × Completion.PositiveTime), y = endSurface d e p) →
  ∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) ∨
    ∃ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      x = ⟨endSurface d e p, endNormalFrame d e p v⟩ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro hcover x
  obtain ⟨y, u⟩ := x
  rcases hcover y with hy | ⟨e, p, hy⟩
  · exact Or.inl hy
  · subst y
    obtain ⟨v, hv⟩ := (endNormalFrame d e p).surjective u
    right
    refine ⟨e, p, v, ?_⟩
    rw [hv]

-- A point with small quadratic value over either end has a small native
-- vector. The end inverse applies even if the base is far from the core.
set_option maxHeartbeats 600000 in
private theorem smallNativeVector :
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
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞),
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    q ⟨endSurface d e p, endNormalFrame d e p v⟩ = ‖v‖ ^ 2) →
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) →
    ∀ r : ℝ, 0 < r →
      (∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
      ∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro F T hq hdisks r hr hR e p v hx
  have hv : ‖v‖ ^ 2 < r ^ 2 := by
    rw [← hq e p v]
    exact hx
  have hvr : ‖v‖ < r := (sq_lt_sq₀ (norm_nonneg v) hr.le).mp hv
  obtain ⟨hsrc, hF, _, hinv, _⟩ := hdisks e p v (hvr.trans (hR e))
  refine ⟨hsrc, ?_⟩
  rw [hF]
  exact hinv

-- The compact portion is used only for its single positive threshold.
-- Both branches return the same inverse on the same partial diffeomorphism.
set_option maxHeartbeats 600000 in
private theorem uniformSublevel :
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
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞),
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    q ⟨endSurface d e p, endNormalFrame d e p v⟩ = ‖v‖ ^ 2) →
  (∀ y : Completion.Surface d, y ∈ range (Completion.surfaceCore d) ∨
    ∃ (e : Bool) (p : Circle × Completion.PositiveTime), y = endSurface d e p) →
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : NormalTotal d,
      x.proj ∈ range (Completion.surfaceCore d) → q x < ε →
        x ∈ T.source ∧ T.symm (F x) = x) →
      ∃ r : ℝ, 0 < r ∧
        (∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
        ∀ x : NormalTotal d, q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro F T hq hcover hdisks hcore
  obtain ⟨ε, hε, hcompact⟩ := hcore
  obtain ⟨r, hr, hsq, hR⟩ := commonRadius K hε
  refine ⟨r, hr, hR, ?_⟩
  intro x hx
  rcases totalSpaceCover d hcover x with hbase | ⟨e, p, v, he⟩
  · exact hcompact x hbase (hx.trans hsq)
  · subst x
    exact smallNativeVector d F T hq hdisks r hr hR e p v hx

set_option maxHeartbeats 600000 in
theorem relative_normal_disks_share_one_positive_tubular_radius :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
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
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    (∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v) ∧
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) ∧
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
      ∃ r : ℝ, 0 < r ∧
        (∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
        ∀ x : NormalTotal d, q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  obtain ⟨hs, hc, hn, hzero, hp, hscale, hseam, hend, heq, _, hcover⟩ :=
    relative_normal_metric_gives_a_smooth_squared_radius d
  obtain ⟨F, haxis, hnear, hnormal, hfixed, hU, hlocal, T, hz, hagree,
      htarget, himage, hinv, hleft, hright, hpre, hsmooth, hbase, hrecover,
      hdisks, hsub⟩ := tubular_inverse_has_uniform_quadratic_sublevels_on_compact_sets d
  have hpositive (p : Completion.Surface d) (u : CompletedNormalFiber d p) :
      u ≠ 0 → 0 < q ⟨p, u⟩ := (hp ⟨p, u⟩).mpr
  have hcore := (hsub q hc hpositive hscale).2
  have hnative := nativeDisks d F T heq hdisks
  have hradius := uniformSublevel d F T hend hcover hnative hcore
  exact ⟨hs, hc, hn, hzero, hp, hscale, hseam, hend,
    F, haxis, hnear, hnormal, hfixed, hU, hlocal, T, hz, hagree,
    htarget, himage, hinv, hleft, hright, hpre, hsmooth, hbase, hrecover,
    hnative, hradius⟩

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
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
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
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    (∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v) ∧
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) ∧
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
      ∃ r : ℝ, 0 < r ∧
        (∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
        ∀ x : NormalTotal d, q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x := relative_normal_disks_share_one_positive_tubular_radius

end KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalDisksShareOnePositiveTubularRadius
