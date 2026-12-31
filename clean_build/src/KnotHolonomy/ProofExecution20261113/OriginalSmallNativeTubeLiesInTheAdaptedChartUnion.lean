import KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalMetricGivesASmoothSquaredRadius
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 2400000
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
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallNativeTubeLiesInTheAdaptedChartUnion

-- The inverse is defined on the whole complement, but its right inverse
-- property and the nonvanishing of the transverse vector need membership
-- in the punctured tube. Keep the positive time of the input unchanged.
private theorem recoverEndDisk :
∀ {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
    let G := CompletionGeometryAssembly.geometryData d
    let k := ASDGeometry.endKnot (K := K) e
    let c := endBoundaryPoint G e p hp
    let b : Circle × Completion.PositiveTime := ((tubeInverse k c).1, p.2)
    let v := (tubeInverse k c).2
    c ∈ puncturedTube k →
    v ≠ 0 ∧
    tubeMap k (b.1, v) = p.1 ∧
    endDiskMap d e b v = openEndMap (d := d) e p := by
  intro K d e p hp G k c b v hc
  have hright : tubeMap k (tubeInverse k c) = c.val :=
    tubeInverse_right_inv k hc
  have hspace : tubeMap k (b.1, v) = p.1 := hright
  have htime : b.2 = p.2 := rfl
  have hpair : (tubeMap k (b.1, v), b.2) = p :=
    Prod.ext hspace htime
  exact ⟨tubeInverse_normal_ne_zero k hc, hspace,
    congrArg (openEndMap (d := d) e) hpair⟩

-- The total-space vector used to calculate the radius must be the one
-- recovered from the supplied partial diffeomorphism. The base equality
-- here is in the completed surface, including its dependent normal fibre.
private theorem recoverNormalLift :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (e : Bool) (b : Circle × Completion.PositiveTime) (v : Model 2)
    (y : Completion.Ambient d),
    let x : NormalTotal d := ⟨endSurface d e b, endNormalFrame d e b v⟩
    (x ∈ T.source ∧ F x = endDiskMap d e b v ∧ endDiskMap d e b v ∈ T.target ∧
      T.symm (endDiskMap d e b v) = x ∧
      (projBase ∘ T.symm) (endDiskMap d e b v) = endSurface d e b) →
    endDiskMap d e b v = y →
    q x = ‖v‖ ^ 2 →
    x ∈ T.source ∧ F x = y ∧ y ∈ T.target ∧ T.symm y = x ∧
      (projBase ∘ T.symm) y = endSurface d e b ∧ q (T.symm y) = ‖v‖ ^ 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  intro F T e b v y hd hy hnorm
  obtain ⟨hsource, hF, htarget, hinv, hbase⟩ := hd
  have hpre : T.symm y =
      (⟨endSurface d e b, endNormalFrame d e b v⟩ : NormalTotal d) :=
    (congrArg T.symm hy.symm).trans hinv
  have htarget' : y ∈ T.target := by
    rw [← hy]
    exact htarget
  have hbase' : (T.symm y).proj = endSurface d e b := by
    rw [← hy]
    exact hbase
  have hnorm' :
      relativeInner d (T.symm y).proj (T.symm y).snd (T.symm y).snd = ‖v‖ ^ 2 := by
    rw [hpre]
    exact hnorm
  exact ⟨hsource, hF.trans hy, htarget', hpre, hbase', hnorm'⟩

-- Both strict bounds are needed for the punctured disk. Membership of
-- the image uses F on the actual preimage and needs no extension of T
-- to a global diffeomorphism.
private theorem enterOpenDisk :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (s : ℝ) (v : Model 2) (x : NormalTotal d) (y : Completion.Ambient d),
    (⋃ a, (D a).chart.target) = F '' {x | q x < s ^ 2} →
    0 < s → v ≠ 0 → ‖v‖ < s →
    F x = y → T.symm y = x → q (T.symm y) = ‖v‖ ^ 2 →
    y ∈ (⋃ a, (D a).chart.target) ∧
    0 < q (T.symm y) ∧ q (T.symm y) < s ^ 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  intro F T D s v x y hcover hs hv hvs hF hinv hnorm
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : ‖v‖ ^ 2 < s ^ 2 :=
    (sq_lt_sq₀ hvpos.le hs.le).mpr hvs
  have hpos : 0 < relativeInner d (T.symm y).proj (T.symm y).snd (T.symm y).snd :=
    (sq_pos_of_pos hvpos).trans_eq hnorm.symm
  have hlt : relativeInner d (T.symm y).proj (T.symm y).snd (T.symm y).snd < s ^ 2 :=
    hnorm.trans_lt hsq
  have hx : relativeInner d x.proj x.snd x.snd < s ^ 2 := by
    rw [← hinv]
    exact hlt
  have himage : y ∈ F '' {w : NormalTotal d | relativeInner d w.proj w.snd w.snd < s ^ 2} :=
    ⟨x, hx, hF⟩
  have hunion : y ∈ (⋃ a, (D a).chart.target) := by
    rw [hcover]
    exact himage
  exact ⟨hunion, hpos, hlt⟩

-- This implication holds independently of the tube. It will also be
-- used at points of the union for which no tube inverse is yet known.
private theorem liftOffAxis :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  ∀ (D : Completion.Surface d → AdaptedNormalChart G)
    (e : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
    openEndMap (d := d) e p ∈ (⋃ a, (D a).chart.target) →
    ∃ (a : Completion.Surface d) (z : Model 4)
      (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      (D a).chart z = openEndMap (d := d) e p ∧
      normalChartPoint G (D a) z hz hn = endPoint G e p hp := by
  intro K d G D e p hp hy
  let y := openEndMap (d := d) e p
  obtain ⟨a, ha⟩ := mem_iUnion.mp hy
  let z := (D a).chart.symm y
  have hz : z ∈ (D a).chart.source := (D a).chart.map_target ha
  have he : (D a).chart z = y := (D a).chart.right_inv ha
  have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := by
    intro haxis
    have hsurface := ((D a).surface_iff z hz).mpr haxis
    rw [he] at hsurface
    exact hp hsurface
  refine ⟨a, z, hz, hn, he, ?_⟩
  exact Subtype.ext he

-- The entire positive end is allowed. No lower height bound enters the
-- reverse inclusion, because the input already has a native parameter.
theorem smallNativeTubeLiesInTheAdaptedChartUnion :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ) (D : Completion.Surface d → AdaptedNormalChart G),
    0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
      x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (endDiskMap d e p v) = x ∧
        (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) →
    (⋃ a, (D a).chart.target) = F '' {x | q x < s ^ 2} →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      let k := ASDGeometry.endKnot (K := K) e
      let c := endBoundaryPoint G e p hp
      let y := openEndMap (d := d) e p
      let b : Circle × Completion.PositiveTime := ((tubeInverse k c).1, p.2)
      let v := (tubeInverse k c).2
      let x : NormalTotal d := ⟨endSurface d e b, endNormalFrame d e b v⟩
      (y ∈ (⋃ a, (D a).chart.target) →
        ∃ (a : Completion.Surface d) (z : Model 4)
          (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          (D a).chart z = y ∧
          normalChartPoint G (D a) z hz hn = endPoint G e p hp) ∧
      (c ∈ puncturedTube k → ‖v‖ < s →
        y ∈ (⋃ a, (D a).chart.target) ∧
        (∃ (a : Completion.Surface d) (z : Model 4)
          (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
          (D a).chart z = y ∧
          normalChartPoint G (D a) z hz hn = endPoint G e p hp) ∧
        x ∈ T.source ∧ F x = y ∧ y ∈ T.target ∧ T.symm y = x ∧
        (projBase ∘ T.symm) y = endSurface d e b ∧
        q (T.symm y) = ‖v‖ ^ 2 ∧ 0 < q (T.symm y) ∧ q (T.symm y) < s ^ 2) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  dsimp only
  intro F T r₀ s D hs hsr hends hnative hcover e p hp
  let k := ASDGeometry.endKnot (K := K) e
  let c := endBoundaryPoint G e p hp
  let y := openEndMap (d := d) e p
  let b : Circle × Completion.PositiveTime := ((tubeInverse k c).1, p.2)
  let v := (tubeInverse k c).2
  let x : NormalTotal d := ⟨endSurface d e b, endNormalFrame d e b v⟩
  have hlift :
      y ∈ (⋃ a, (D a).chart.target) →
      ∃ (a : Completion.Surface d) (z : Model 4)
        (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
        (D a).chart z = y ∧
        normalChartPoint G (D a) z hz hn = endPoint G e p hp :=
    liftOffAxis d D e p hp
  refine ⟨hlift, ?_⟩
  intro hc hvs
  obtain ⟨hv, _, hdisk⟩ := recoverEndDisk d e p hp hc
  have hsmall : ‖v‖ < tubeRadius k :=
    (lt_of_lt_of_le hvs hsr).trans (hends e)
  have hd :
      x ∈ T.source ∧
      F x = endDiskMap d e b v ∧
      endDiskMap d e b v ∈ T.target ∧
      T.symm (endDiskMap d e b v) = x ∧
      (T.symm (endDiskMap d e b v)).proj = endSurface d e b :=
    hnative e b v hsmall
  obtain ⟨_, _, _, _, _, _, _, hnorm, _, _, _⟩ :=
    relative_normal_metric_gives_a_smooth_squared_radius d
  have hnormX : relativeInner d x.proj x.snd x.snd = ‖v‖ ^ 2 :=
    hnorm e b v
  have hlifted :
      x ∈ T.source ∧ F x = y ∧ y ∈ T.target ∧
      T.symm y = x ∧ (T.symm y).proj = endSurface d e b ∧
      relativeInner d (T.symm y).proj (T.symm y).snd (T.symm y).snd = ‖v‖ ^ 2 :=
    recoverNormalLift d F T e b v y hd hdisk hnormX
  obtain ⟨hsource, hF, htarget, hinv, hbase, hsq⟩ := hlifted
  obtain ⟨hy, hpos, hlt⟩ :=
    enterOpenDisk d F T D s v x y hcover hs hv hvs hF hinv hsq
  exact ⟨hy, hlift hy, hsource, hF, htarget, hinv, hbase, hsq, hpos, hlt⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallNativeTubeLiesInTheAdaptedChartUnion
