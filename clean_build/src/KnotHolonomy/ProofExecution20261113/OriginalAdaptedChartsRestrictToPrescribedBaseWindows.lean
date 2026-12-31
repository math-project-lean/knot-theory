import KnotHolonomy.ProofExecution20261113.OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAdaptedChartsRestrictToPrescribedBaseWindows

-- The base and radial cuts are both imposed in the ordered four coordinates.
private theorem openWindow (W : Set (Model 2)) (hW : IsOpen W) (s : ℝ) :
    IsOpen {w : Model 4 | ASDGeometry.baseCoordinates w ∈ W ∧
      ASDGeometry.normalRadius w < s} := by
  have hc (i : Fin 4) : Continuous (fun w : Model 4 => w i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  have hb : Continuous ASDGeometry.baseCoordinates := by
    unfold ASDGeometry.baseCoordinates
    exact ((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)
  have hr : Continuous ASDGeometry.normalRadius := by
    unfold ASDGeometry.normalRadius
    exact Real.continuous_sqrt.comp (((hc 2).pow 2).add ((hc 3).pow 2))
  exact (hW.preimage hb).inter (isOpen_lt hr (continuous_const (y := s)))

-- Restriction changes only the source and target sets. In particular the
-- smoothness witnesses are obtained by monotonicity on these very sets.
set_option maxHeartbeats 900000 in
private theorem restrictAdapted :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  ∀ (C : ASDGeometry.AdaptedNormalChart G) (S : Set (Model 4)),
    IsOpen S → S ⊆ C.chart.source →
    ∃ D : ASDGeometry.AdaptedNormalChart G,
      (∀ w, D.chart w = C.chart w) ∧
      (∀ y, D.chart.symm y = C.chart.symm y) ∧
      D.chart.source = S ∧
      D.chart.target = C.chart.target ∩ C.chart.symm ⁻¹' S := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  dsimp only
  intro C S hopen hsub
  let E := C.chart.restrOpen S hopen
  have hs : E.source ⊆ C.chart.source := fun _ hw => hw.1
  have ht : E.target ⊆ C.chart.target := fun _ hy => hy.1
  let D : ASDGeometry.AdaptedNormalChart G :=
    { chart := E
      smooth := C.smooth.mono hs
      smooth_inverse := C.smooth_inverse.mono ht
      surface_iff := fun w hw => C.surface_iff w (hs hw) }
  exact ⟨D, fun _ => rfl, fun _ => rfl,
    Set.inter_eq_right.mpr hsub, rfl⟩

-- Membership in the old target must be recovered in the reverse direction
-- before applying either of its two coordinate identities.
set_option maxHeartbeats 900000 in
private theorem targetCut :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G)
    (r s : ℝ) (W : Set (Model 2)),
    0 < s → s ≤ r →
    C.chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
      q (T.symm y) < r ^ 2} →
    (∀ y ∈ C.chart.target,
      ASDGeometry.baseCoordinates (C.chart.symm y) =
        (surfaceChart d a).symm (T.symm y).proj ∧
      ASDGeometry.normalRadius (C.chart.symm y) ^ 2 = q (T.symm y)) →
    C.chart.target ∩ C.chart.symm ⁻¹'
        {w | ASDGeometry.baseCoordinates w ∈ W ∧ ASDGeometry.normalRadius w < s} =
      {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
        (surfaceChart d a).symm (T.symm y).proj ∈ W ∧ q (T.symm y) < s ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro T a C r s W hs hsr ht hcoords
  ext y
  have hn : 0 ≤ ASDGeometry.normalRadius (C.chart.symm y) := Real.sqrt_nonneg _
  have hiff (hy : y ∈ C.chart.target) :
      ASDGeometry.normalRadius (C.chart.symm y) < s ↔ q (T.symm y) < s ^ 2 := by
    unfold q
    rw [← (hcoords y hy).2]
    exact (sq_lt_sq₀ hn hs.le).symm
  constructor
  · rintro ⟨hy, hb, hr⟩
    have hold := hy
    rw [ht] at hold
    refine ⟨hold.1, hold.2.1, ?_, (hiff hy).mp hr⟩
    rw [← (hcoords y hy).1]
    exact hb
  · rintro ⟨hy, ha, hb, hr⟩
    have hmem : y ∈ C.chart.target := by
      rw [ht]
      exact ⟨hy, ha, hr.trans_le (pow_le_pow_left₀ hs.le hsr 2)⟩
    refine ⟨hmem, ?_, (hiff hmem).mpr hr⟩
    rw [(hcoords y hmem).1]
    exact hb

set_option maxHeartbeats 900000 in
theorem adapted_charts_restrict_to_prescribed_base_windows :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r : ℝ) (C : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ a, Completion.surfaceMap d a ∈ T.target) →
    (∀ a, T.symm (Completion.surfaceMap d a) = (⟨a, 0⟩ : NormalTotal d)) →
    (∀ a, q ⟨a, 0⟩ = 0) →
    (∀ a : Completion.Surface d,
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
          (ASDGeometry.normalProjection ((C a).chart.symm y) = 0 ↔ x.snd = 0))) →
    ∀ s : ℝ, 0 < s → s ≤ r →
    ∀ W : Completion.Surface d → Set (Model 2),
      (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
        W a ⊆ (surfaceChart d a).source) →
    ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
      (∀ a : Completion.Surface d,
        (∀ w, (D a).chart w = (C a).chart w) ∧
        (∀ y, (D a).chart.symm y = (C a).chart.symm y) ∧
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
      (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro T r C himage hinv hzero hC s hs hsr W hW
  let S : Completion.Surface d → Set (Model 4) := fun a =>
    {w | ASDGeometry.baseCoordinates w ∈ W a ∧ ASDGeometry.normalRadius w < s}
  have hsub (a : Completion.Surface d) : S a ⊆ (C a).chart.source := by
    rw [(hC a).1]
    intro w hw
    exact ⟨(hW a).2.2 hw.1, hw.2.trans_le hsr⟩
  choose D hD using fun a =>
    restrictAdapted d (C a) (S a) (openWindow (W a) (hW a).1 s) (hsub a)
  have ht (a : Completion.Surface d) :
      (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
        (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} := by
    refine (hD a).2.2.2.trans (targetCut d T a (C a) r s (W a) hs hsr (hC a).2.1 ?_)
    intro y hy
    have h := (hC a).2.2.2 y hy
    exact ⟨h.1, h.2.2.1⟩
  refine ⟨D, ?_, ?_⟩
  · intro a
    obtain ⟨hf, hi, hsrc, htgt⟩ := hD a
    refine ⟨hf, hi, hsrc, ht a, ?_, ?_, ?_⟩
    · rw [ht a]
      refine ⟨himage a, ?_⟩
      rw [hinv a]
      exact ⟨localBaseSet_self d a, (hW a).2.1, (hzero a).trans_lt (pow_pos hs 2)⟩
    · intro w hw
      rw [hsrc] at hw
      rw [hf w]
      exact (hC a).2.2.1 w (hsub a hw)
    · intro y hy
      rw [htgt] at hy
      rw [hi y]
      exact (hC a).2.2.2 y hy.1
  · ext y
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy
      rw [ht a] at ha
      exact ⟨ha.1, ha.2.2.2⟩
    · intro hy
      let a := (T.symm y).proj
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      rw [ht a]
      exact ⟨hy.1, localBaseSet_self d a, (hW a).2.1, hy.2⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r : ℝ) (C : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ a, Completion.surfaceMap d a ∈ T.target) →
    (∀ a, T.symm (Completion.surfaceMap d a) = (⟨a, 0⟩ : NormalTotal d)) →
    (∀ a, q ⟨a, 0⟩ = 0) →
    (∀ a : Completion.Surface d,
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
          (ASDGeometry.normalProjection ((C a).chart.symm y) = 0 ↔ x.snd = 0))) →
    ∀ s : ℝ, 0 < s → s ≤ r →
    ∀ W : Completion.Surface d → Set (Model 2),
      (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
        W a ⊆ (surfaceChart d a).source) →
    ∃ D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
      (∀ a : Completion.Surface d,
        (∀ w, (D a).chart w = (C a).chart w) ∧
        (∀ y, (D a).chart.symm y = (C a).chart.symm y) ∧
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
      (⋃ a, (D a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < s ^ 2} := adapted_charts_restrict_to_prescribed_base_windows

end KnotHolonomy.ProofExecution20261113.OriginalAdaptedChartsRestrictToPrescribedBaseWindows
