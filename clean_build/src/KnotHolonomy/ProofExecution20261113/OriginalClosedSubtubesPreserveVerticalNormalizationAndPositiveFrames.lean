import KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts
import KnotHolonomy.ProofExecution20261113.OriginalAdaptedTubeChartsHaveThePositiveNormalOrientation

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
open OriginalAdaptedTubeChartsHaveThePositiveNormalOrientation

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesPreserveVerticalNormalizationAndPositiveFrames

open private chooseClosedSubtubes openImage from
  KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts

-- The restriction theorem only needs the coordinate formulas from the
-- factorization through L, with their original source and target.
set_option maxHeartbeats 900000 in
private theorem restrictionInput :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r : ℝ)
    (L : Completion.Surface d → PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞)
    (C : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ a : Completion.Surface d,
      (C a).chart = ((L a).trans T).toOpenPartialHomeomorph ∧
      (C a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ (surfaceChart d a).source ∧
        ASDGeometry.normalRadius w < r} ∧
      (C a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
        q (T.symm y) < r ^ 2} ∧
      Completion.surfaceMap d a ∈ (C a).chart.target ∧
      (∀ w ∈ (C a).chart.source,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
        (C a).chart w = F ((L a) w) ∧
        T.symm ((C a).chart w) = (L a) w ∧
        T.symm ((C a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
        q (T.symm ((C a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
        (T.symm ((C a).chart w)).proj = p ∧
        ((C a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
      (∀ y ∈ (C a).chart.target,
        let x := T.symm y
        (C a).chart.symm y = (L a).symm x ∧
        ASDGeometry.baseCoordinates ((C a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
        ASDGeometry.normalProjection ((C a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
        ASDGeometry.normalRadius ((C a).chart.symm y) ^ 2 = q x ∧
        (ASDGeometry.normalProjection ((C a).chart.symm y) = 0 ↔ x.snd = 0)) ∧
      (∀ p ∈ localBaseSet d a, Completion.surfaceMap d p ∈ (C a).chart.target ∧
        ASDGeometry.baseCoordinates ((C a).chart.symm (Completion.surfaceMap d p)) =
          (surfaceChart d a).symm p ∧
        ASDGeometry.normalProjection ((C a).chart.symm (Completion.surfaceMap d p)) = 0)) →
    ∀ a : Completion.Surface d,
        (C a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ (surfaceChart d a).source ∧
          ASDGeometry.normalRadius w < r} ∧
        (C a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
          q (T.symm y) < r ^ 2} ∧
        (∀ w ∈ (C a).chart.source,
          let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
          T.symm ((C a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
          q (T.symm ((C a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
          (T.symm ((C a).chart w)).proj = p ∧
          ((C a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
        (∀ y ∈ (C a).chart.target,
          let x := T.symm y
          ASDGeometry.baseCoordinates ((C a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
          ASDGeometry.normalProjection ((C a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
          ASDGeometry.normalRadius ((C a).chart.symm y) ^ 2 = q x ∧
          (ASDGeometry.normalProjection ((C a).chart.symm y) = 0 ↔ x.snd = 0)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r L C hC a
  obtain ⟨_, hs, ht, _, hf, hi, _⟩ := hC a
  refine ⟨hs, ht, ?_, ?_⟩
  · intro w hw
    exact (hf w hw).2.2
  · intro y hy
    exact (hi y hy).2

-- Read the quotient frame on the restricted chart itself at every
-- surface point of its target.
set_option maxHeartbeats 900000 in
private theorem positiveWindowFamily :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (s : ℝ) (W : Completion.Surface d → Set (Model 2))
    (D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ p, T.symm (Completion.surfaceMap d p) = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) →
    (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
      W a ⊆ (surfaceChart d a).source) →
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
        (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) →
    ∀ a : Completion.Surface d,
      ASDNormalConventions.PositiveNormalChartCondition G (D a) ∧
      ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ (D a).chart.target →
        let w := (D a).chart.symm (Completion.surfaceMap d p)
        p ∈ localBaseSet d a ∧ ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
        ASDGeometry.normalProjection w = 0 ∧
        (∀ i : Fin 2, (completedTangentImage d p).mkQ
          (ASDNormalConventions.chartNormalFrame G (D a) p i) = orientedNormalFrame d a i p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T s W D hinv hright hvertical hW hD a
  obtain ⟨hs, ht, _, hf, _⟩ := hD a
  exact adapted_tube_charts_have_the_positive_normal_orientation d F T s (W a) a (D a)
    hinv hright hvertical (hW a).2.2 hs ht (fun w hw => (hf w hw).1)

set_option maxHeartbeats 900000 in
theorem closed_subtubes_preserve_vertical_normalization_and_positive_frames :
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
  ∃ r₀ : ℝ,
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    0 < r₀ ∧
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
        (∀ a : Completion.Surface d,
          ASDNormalConventions.PositiveNormalChartCondition G (D a) ∧
          ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ (D a).chart.target →
            let w := (D a).chart.symm (Completion.surfaceMap d p)
            p ∈ localBaseSet d a ∧ ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
            ASDGeometry.normalProjection w = 0 ∧
            (∀ i : Fin 2, (completedTangentImage d p).mkQ
              (ASDNormalConventions.chartNormalFrame G (D a) p i) = orientedNormalFrame d a i p)) ∧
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
  obtain ⟨_, _, _, hzero, _, _, _, _, F, haxis, _, hvertical, _, _, _,
    T, hz, hagree, htarget, himage, hinv, hleft, hright, hpre, _, _, _,
    hnative, r, hr, hends, hsub, L, C, hC, _⟩ :=
      relative_tube_carries_adapted_normal_charts_of_one_radius d
  obtain ⟨r₀, hpos, hlt, hbounds, hsource, hsmall⟩ :=
    chooseClosedSubtubes d F T r haxis hagree hr hends hsub hnative
  refine ⟨F, T, r₀, hvertical, hpos, hbounds, hagree, htarget, hz, haxis, himage,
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
  have hinput := restrictionInput d F T r L C hC
  obtain ⟨D, hD, hcover⟩ := hrestrict hinput s hs hsmaller W hW
  have hcharts := fun a => (hD a).2.2
  have hpositive := positiveWindowFamily d F T s W D hinv hright hvertical hW hcharts
  exact ⟨D, hcharts, hpositive, hcover,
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
  ∃ r₀ : ℝ,
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    0 < r₀ ∧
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
        (∀ a : Completion.Surface d,
          ASDNormalConventions.PositiveNormalChartCondition G (D a) ∧
          ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ (D a).chart.target →
            let w := (D a).chart.symm (Completion.surfaceMap d p)
            p ∈ localBaseSet d a ∧ ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
            ASDGeometry.normalProjection w = 0 ∧
            (∀ i : Fin 2, (completedTangentImage d p).mkQ
              (ASDNormalConventions.chartNormalFrame G (D a) p i) = orientedNormalFrame d a i p)) ∧
        (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} ∧
        {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} = F '' {x | q x < s ^ 2} := closed_subtubes_preserve_vertical_normalization_and_positive_frames

end KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesPreserveVerticalNormalizationAndPositiveFrames
