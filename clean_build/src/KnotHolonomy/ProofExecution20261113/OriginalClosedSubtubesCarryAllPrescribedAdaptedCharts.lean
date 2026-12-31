import KnotHolonomy.ProofExecution20261113.OriginalAdaptedChartsRestrictToPrescribedBaseWindows
import KnotHolonomy.ProofExecution20261113.OriginalUniformRelativeTubeHasClosedSmallerImages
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
open OriginalUniformRelativeTubeHasClosedSmallerImages
open OriginalAdaptedChartsRestrictToPrescribedBaseWindows

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts

-- The positive-time coordinate is unaffected by the point of the normal
-- disk, including its centre. This uses the native formula at both points.
private theorem diskHeight {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2) :
    actualCompletedHeight d (endDiskMap d e p v) =
      actualCompletedHeight d (Completion.surfaceMap d (endSurface d e p)) := by
  rw [← endDiskMap_zero d e p]
  unfold endDiskMap
  rw [actualCompletedHeight_openEnd, actualCompletedHeight_openEnd]

-- Away from the compact core every element of the actual quotient fibre
-- has a native frame representative. Its norm is controlled by q.
set_option maxHeartbeats 900000 in
private theorem heightOutsideCore :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  ∀ (F : NormalTotal d → Completion.Ambient d) (r : ℝ),
    0 < r →
    (∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      F ⟨endSurface d e p, endNormalFrame d e p v⟩ = endDiskMap d e p v) →
    ∀ x : NormalTotal d, x.proj ∉ range (Completion.surfaceCore d) →
      q x < r ^ 2 → h (F x) = h (Completion.surfaceMap d x.proj) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F r hr hends hdisks x hout hsmall
  obtain ⟨_, _, _, _, _, _, _, hnorm, _, _, hcover⟩ :=
    relative_normal_metric_gives_a_smooth_squared_radius d
  obtain ⟨y, u⟩ := x
  rcases hcover y with hy | ⟨e, p, hy⟩
  · exact (hout hy).elim
  · subst y
    obtain ⟨v, hv⟩ := (endNormalFrame d e p).surjective u
    subst u
    have hsq : ‖v‖ ^ 2 < r ^ 2 := (hnorm e p v).symm.trans_lt hsmall
    have hvlt : ‖v‖ < r := (sq_lt_sq₀ (norm_nonneg v) hr.le).mp hsq
    rw [hdisks e p v (hvlt.trans (hends e))]
    exact diskHeight d e p v

-- All closed disks up to the chosen smaller radius lie in the same inverse
-- domain. Continuity is only required on the original open disk.
set_option maxHeartbeats 900000 in
private theorem chooseClosedSubtubes :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞) (r : ℝ),
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    EqOn T F T.source →
    0 < r →
    (∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e)) →
    (∀ x : NormalTotal d, q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
      x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (endDiskMap d e p v) = x ∧
        (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) →
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < r ∧
      (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
      (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) ∧
      ∀ s : ℝ, 0 < s → s ≤ r₀ →
        IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
        (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
          q x ≤ s ^ 2 → h (F x) < 1 / 2) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r hz hagree hr hends hsub hnative
  have hf : ContinuousOn F T.source :=
    T.contMDiffOn_toFun.continuousOn.congr hagree.symm
  have hcont : ContinuousOn F {x | q x < r ^ 2} :=
    hf.mono (fun x hx => (hsub x hx).1)
  have hheight := heightOutsideCore d F r hr hends
    (fun e p v hv => (hnative e p v hv).2.1)
  obtain ⟨r₀, hpos, hlt, hsmall⟩ :=
    uniform_relative_tube_has_closed_smaller_images d F hz r hr hcont hheight
  refine ⟨r₀, hpos, hlt, fun e => hlt.trans (hends e), ?_, ?_⟩
  · intro x hx
    have hsq : r₀ ^ 2 < r ^ 2 := (sq_lt_sq₀ hpos.le hr.le).mpr hlt
    exact (hsub x (hx.trans_lt hsq)).1
  · intro s hs hsr
    exact ⟨(hsmall s hs hsr).2, (hsmall s hs hsr).1⟩

-- The strict image and the inverse sublevel coincide on the chosen tube.
-- The reverse inclusion uses the inverse identity only after domain entry.
set_option maxHeartbeats 900000 in
private theorem openImage :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞) (r₀ : ℝ),
    EqOn T F T.source →
    (∀ x ∈ T.source, T.symm (F x) = x) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) →
    ∀ s : ℝ, 0 < s → s ≤ r₀ →
      {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r₀ hagree hleft hright hsource s hs hsr
  ext y
  constructor
  · intro hy
    exact ⟨T.symm y, hy.2, hright y hy.1⟩
  · rintro ⟨x, hx, rfl⟩
    change q x < s ^ 2 at hx
    have hmem := hsource x (hx.le.trans (pow_le_pow_left₀ hs.le hsr 2))
    have htarget : F x ∈ T.target := by
      rw [← hagree hmem]
      exact T.toPartialEquiv.map_source hmem
    refine ⟨htarget, ?_⟩
    rw [hleft x hmem]
    exact hx

-- The radius is fixed before both the subradius and the family of windows.
-- Thus one closed-tube estimate works for every later choice of base charts.
set_option maxHeartbeats 900000 in
theorem closed_subtubes_carry_all_prescribed_adapted_charts :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∃ F : NormalTotal d → Completion.Ambient d,
  ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
  ∃ r₀ : ℝ, 0 < r₀ ∧
    (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
    EqOn T F T.source ∧
    T.target = F '' T.source ∧
    range z ⊆ T.source ∧
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    range (Completion.surfaceMap d) ⊆ T.target ∧
    (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
    (∀ x ∈ T.source, T.symm (F x) = x) ∧
    (∀ y ∈ T.target, F (T.symm y) = y) ∧
    (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
    (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) ∧
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
      x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (endDiskMap d e p v) = x ∧
        (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
    ∀ s : ℝ, 0 < s → s ≤ r₀ →
      IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
      ∀ W : Completion.Surface d → Set (Model 2),
        (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
          W a ⊆ (surfaceChart d a).source) →
      ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
        (∀ a : Completion.Surface d,
          (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
            ASDGeometry.normalRadius w < s} ∧
          (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
            (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
          Completion.surfaceMap d a ∈ (D a).chart.target ∧
          (∀ w ∈ (D a).chart.source,
            let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
            T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
            q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
            (T.symm ((D a).chart w)).proj = p ∧
            ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
          (∀ y ∈ (D a).chart.target,
            let x := T.symm y
            ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
            ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
            ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
            (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) ∧
        (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} ∧
        {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  obtain ⟨_, _, _, hzero, _, _, _, _, F, haxis, _, _, _, _, _,
    T, hz, hagree, htarget, himage, hinv, hleft, hright, hpre, _, _, _,
    hnative, r, hr, hends, hsub, L, C, hC, _⟩ :=
      relative_tube_carries_adapted_normal_charts_of_one_radius d
  obtain ⟨r₀, hpos, hlt, hbounds, hsource, hsmall⟩ :=
    chooseClosedSubtubes d F T r haxis hagree hr hends hsub hnative
  refine ⟨F, T, r₀, hpos, hbounds, hagree, htarget, hz, haxis, himage,
    hinv, hleft, hright, hpre, hsource, hnative, ?_⟩
  intro s hs hsr
  obtain ⟨hclosed, hcore⟩ := hsmall s hs hsr
  refine ⟨hclosed, hcore, ?_⟩
  intro W hW
  have hcentres (a : Completion.Surface d) : Completion.surfaceMap d a ∈ T.target :=
    himage (Set.mem_range_self a)
  have hqzero (a : Completion.Surface d) : q ⟨a, 0⟩ = 0 :=
    (hzero ⟨a, 0⟩).mpr rfl
  have hrestrict := adapted_charts_restrict_to_prescribed_base_windows d T r C
    hcentres hinv hqzero
  have hsmaller : s ≤ r := hsr.trans hlt.le
  have hwindows := hrestrict (by
    intro a
    obtain ⟨_, hs₁, ht₁, _, hf, hi, _⟩ := hC a
    refine ⟨hs₁, ht₁, ?_, ?_⟩
    · intro w hw
      exact (hf w hw).2.2
    · intro y hy
      exact (hi y hy).2) s hs hsmaller W hW
  obtain ⟨D, hD, hcover⟩ := hwindows
  exact ⟨D, fun a => (hD a).2.2, hcover,
    openImage d F T r₀ hagree hleft hright hsource s hs hsr⟩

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
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∃ F : NormalTotal d → Completion.Ambient d,
  ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
  ∃ r₀ : ℝ, 0 < r₀ ∧
    (∀ e : Bool, r₀ < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
    EqOn T F T.source ∧
    T.target = F '' T.source ∧
    range z ⊆ T.source ∧
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    range (Completion.surfaceMap d) ⊆ T.target ∧
    (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
    (∀ x ∈ T.source, T.symm (F x) = x) ∧
    (∀ y ∈ T.target, F (T.symm y) = y) ∧
    (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
    (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) ∧
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
      let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
      x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (endDiskMap d e p v) = x ∧
        (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
    ∀ s : ℝ, 0 < s → s ≤ r₀ →
      IsClosed (F '' {x | q x ≤ s ^ 2}) ∧
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
      ∀ W : Completion.Surface d → Set (Model 2),
        (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
          W a ⊆ (surfaceChart d a).source) →
      ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
        (∀ a : Completion.Surface d,
          (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
            ASDGeometry.normalRadius w < s} ∧
          (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
            (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
          Completion.surfaceMap d a ∈ (D a).chart.target ∧
          (∀ w ∈ (D a).chart.source,
            let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
            T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
            q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
            (T.symm ((D a).chart w)).proj = p ∧
            ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
          (∀ y ∈ (D a).chart.target,
            let x := T.symm y
            ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
            ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
            ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
            (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) ∧
        (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} ∧
        {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} := closed_subtubes_carry_all_prescribed_adapted_charts

end KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts
