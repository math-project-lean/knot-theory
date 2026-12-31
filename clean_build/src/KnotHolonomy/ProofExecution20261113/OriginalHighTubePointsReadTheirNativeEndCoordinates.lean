import KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts
import KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalMetricGivesASmoothSquaredRadius

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open CompletionOrientedNormalFrame
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open KnotHolonomy.Dots.Development.ReferenceConnection
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalHighTubePointsReadTheirNativeEndCoordinates

-- At positive time, equality in the attached space forces equality of
-- boundary representatives. The two global collars have disjoint ranges.
private theorem oppositeEnds {K : Representative} (d : ImmersedDisk K)
    (P Q : UnitS3 × Completion.PositiveTime) :
    openEndMap (d := d) true P ≠ openEndMap (d := d) false Q := by
  intro he
  rw [actual_openEnd_eq_attached_boundary, actual_openEnd_eq_attached_boundary] at he
  have ht : (0 : ℝ) < P.2.val := P.2.property
  have hu := positive_attachment_representative_is_unique
    (Completion.AmbientBoundary d) (Quotient.exact he) ht
  have hb : Completion.outerBoundary d P.1 = Completion.innerBoundary d Q.1 :=
    congrArg Prod.fst (Sum.inr.inj hu)
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
    ⟨(P.1, globalCollarTimeZero d), rfl⟩
    ⟨(Q.1, globalCollarTimeZero d), (congrArg Subtype.val hb).symm⟩

private theorem readSide {K : Representative} (d : ImmersedDisk K)
    (e b : Bool) (P Q : UnitS3 × Completion.PositiveTime)
    (he : openEndMap (d := d) e P = openEndMap (d := d) b Q) : e = b := by
  cases e <;> cases b
  · rfl
  · exact (oppositeEnds d Q P he.symm).elim
  · exact (oppositeEnds d P Q he).elim
  · rfl

private theorem readProduct {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2)
    (P : UnitS3 × Completion.PositiveTime)
    (he : endDiskMap d e p v = openEndMap (d := d) e P) :
    tubeMap (endKnot (K := K) e) (p.1, v) = P.1 ∧ p.2 = P.2 := by
  let G := CompletionGeometryAssembly.geometryData d
  have hi : Injective (openEndMap (d := d) e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.injective
    · exact G.outerOpenEnd_openEmbedding.injective
  unfold endDiskMap at he
  have he' := hi he
  exact ⟨congrArg Prod.fst he', congrArg Prod.snd he'⟩

-- No assertion about the totalized inverse is used outside its true
-- domain. Membership follows from the disk representative itself.
private theorem readInverse (k : Representative)
    (c : KnotHolonomy.Family.KnotComplement.Complement k)
    (t : Circle) (v : Model 2)
    (hsmall : ‖v‖ < tubeRadius k) (he : tubeMap k (t, v) = c.val) :
    c ∈ puncturedTube k ∧ tubeInverse k c = (t, v) := by
  have hd : (t, v) ∈ (tubeDomainOpen k : Set Source) := hsmall
  have hc : c ∈ puncturedTube k := ⟨(t, v), hd, he⟩
  exact ⟨hc, tubeMap_injOn k (tubeInverse_mem_domain k hc) hd
    ((tubeInverse_right_inv k hc).trans he.symm)⟩

-- First find a representative without specifying its side. The core
-- alternative is impossible by height. The norm bound is obtained in
-- the frame of this very representative before applying the disk law.
set_option maxHeartbeats 900000 in
private theorem diskWitness :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (r₀ s : ℝ), 0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (endKnot (K := K) e)) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (endKnot (K := K) e) →
      F ⟨endSurface d e p, endNormalFrame d e p v⟩ = endDiskMap d e p v) →
    (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
      q x ≤ s ^ 2 → h (F x) < 1 / 2) →
    ∀ x : NormalTotal d, 1 / 2 < h (F x) → q x < s ^ 2 →
    ∃ (b : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < s ∧ F x = endDiskMap d b p v ∧
      x = ⟨endSurface d b p, endNormalFrame d b p v⟩ ∧ q x = ‖v‖ ^ 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F r₀ s hs hsr hends hdisks hcore x hhigh hsmall
  obtain ⟨_, _, _, _, _, _, _, hnorm, _, _, hcover⟩ :=
    relative_normal_metric_gives_a_smooth_squared_radius d
  obtain ⟨y, u⟩ := x
  rcases hcover y with hy | ⟨b, p, hy⟩
  · exact ((not_lt_of_ge hhigh.le) (hcore ⟨y, u⟩ hy hsmall.le)).elim
  · subst y
    obtain ⟨v, hv⟩ := (endNormalFrame d b p).surjective u
    subst u
    have hv2 : ‖v‖ ^ 2 < s ^ 2 := (hnorm b p v).symm.trans_lt hsmall
    have hvs := (sq_lt_sq₀ (norm_nonneg v) hs.le).mp hv2
    have hvd := (hvs.trans_le hsr).trans (hends b)
    exact ⟨b, p, v, hvs, hdisks b p v hvd, rfl, hnorm b p v⟩

-- Identify the original normal vector itself. We use equality of the
-- product parameters to change the base and the dependent fibre at once.
set_option maxHeartbeats 900000 in
private theorem identifyDisk :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (s : ℝ) (e : Bool) (P : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e P ∉ range (Completion.surfaceMap d))
    (x : NormalTotal d) (b : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    ‖v‖ < s → s < tubeRadius (endKnot (K := K) b) →
    endDiskMap d b p v = openEndMap (d := d) e P →
    x = ⟨endSurface d b p, endNormalFrame d b p v⟩ → q x = ‖v‖ ^ 2 →
    let k := endKnot (K := K) e
    let c := endBoundaryPoint G e P hp
    let w := tubeInverse k c
    c ∈ puncturedTube k ∧ ‖w.2‖ < s ∧ tubeMap k w = P.1 ∧
    x = ⟨endSurface d e (w.1, P.2), endNormalFrame d e (w.1, P.2) w.2⟩ ∧
    q x = ‖w.2‖ ^ 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro s e P hp x b p v hvs hsd he hx hq
  have hb := readSide d b e (tubeMap (endKnot (K := K) b) (p.1, v), p.2) P he
  subst b
  obtain ⟨htube, htime⟩ := readProduct d e p v P he
  let k := endKnot (K := K) e
  let c := endBoundaryPoint G e P hp
  obtain ⟨hc, hw⟩ := readInverse k c p.1 v (hvs.trans hsd) htube
  change tubeInverse (endKnot (K := K) e) (endBoundaryPoint G e P hp) = (p.1, v) at hw
  rw [hw]
  refine ⟨hc, hvs, htube, ?_, hq⟩
  have hpair : (p.1, P.2) = p := Prod.ext rfl htime.symm
  exact hx.trans (congrArg (fun a : Circle × Completion.PositiveTime =>
    (⟨endSurface d e a, endNormalFrame d e a v⟩ : NormalTotal d)) hpair.symm)

-- The inverse of the relative tube and the original spatial tube
-- inverse now read the same coordinates, with the same strict radius.
set_option maxHeartbeats 900000 in
theorem high_tube_points_read_their_native_end_coordinates :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ), 0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (endKnot (K := K) e)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (endKnot (K := K) e) →
      F ⟨endSurface d e p, endNormalFrame d e p v⟩ = endDiskMap d e p v) →
    (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
      q x ≤ s ^ 2 → h (F x) < 1 / 2) →
    ∀ (e : Bool) (P : UnitS3 × Completion.PositiveTime),
      let k := endKnot (K := K) e
      let y := openEndMap (d := d) e P
      1 / 2 < P.2.val →
      ∀ hp : y ∉ range (Completion.surfaceMap d),
        y ∈ T.target → q (T.symm y) < s ^ 2 →
        let c := endBoundaryPoint G e P hp
        let w := tubeInverse k c
        c ∈ puncturedTube k ∧ ‖w.2‖ < s ∧ tubeMap k w = P.1 ∧
        T.symm y = ⟨endSurface d e (w.1, P.2), endNormalFrame d e (w.1, P.2) w.2⟩ ∧
        q (T.symm y) = ‖w.2‖ ^ 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r₀ s hs hsr hends hright hdisks hcore e P ht hp hy hsmall
  let y := openEndMap (d := d) e P
  have he : F (T.symm y) = y := hright y hy
  have hh : 1 / 2 < actualCompletedHeight d (F (T.symm y)) := by
    rw [he, actualCompletedHeight_openEnd d e P]
    exact ht
  obtain ⟨b, p, v, hv, hd, hx, hq⟩ :=
    diskWitness d F r₀ s hs hsr hends hdisks hcore (T.symm y) hh hsmall
  exact identifyDisk d s e P hp (T.symm y) b p v hv
    (hsr.trans_lt (hends b)) (hd.symm.trans he) hx hq

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ), 0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (endKnot (K := K) e)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (endKnot (K := K) e) →
      F ⟨endSurface d e p, endNormalFrame d e p v⟩ = endDiskMap d e p v) →
    (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
      q x ≤ s ^ 2 → h (F x) < 1 / 2) →
    ∀ (e : Bool) (P : UnitS3 × Completion.PositiveTime),
      let k := endKnot (K := K) e
      let y := openEndMap (d := d) e P
      1 / 2 < P.2.val →
      ∀ hp : y ∉ range (Completion.surfaceMap d),
        y ∈ T.target → q (T.symm y) < s ^ 2 →
        let c := endBoundaryPoint G e P hp
        let w := tubeInverse k c
        c ∈ puncturedTube k ∧ ‖w.2‖ < s ∧ tubeMap k w = P.1 ∧
        T.symm y = ⟨endSurface d e (w.1, P.2), endNormalFrame d e (w.1, P.2) w.2⟩ ∧
        q (T.symm y) = ‖w.2‖ ^ 2 := high_tube_points_read_their_native_end_coordinates

end KnotHolonomy.ProofExecution20261113.OriginalHighTubePointsReadTheirNativeEndCoordinates
