import KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalMetricGivesASmoothSquaredRadius
import KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts
import KnotHolonomy.ProofExecution20261113.OriginalOneMetricTubeCarriesBothAngularEndLaws

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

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
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry
open OriginalTubeAndEndBilinearFormsAgreeAboveHalf
open OriginalPositiveTubeChartsCarryTheConeAndConnectionLaws

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalProjectionRetractsEverySmallerMetricTube

private def firstPair : Model 4 →L[ℝ] Model 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem base_unchanged (ν : ℕ) (w : Model 4) :
    baseCoordinates (normalUniformizingCoordinates ν w) = baseCoordinates w := by
  have h₀ : normalUniformizingCoordinates ν w 0 = w 0 := by
    simp [normalUniformizingCoordinates, tangentialProjection, normalInclusion,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have h₁ : normalUniformizingCoordinates ν w 1 = w 1 := by
    simp [normalUniformizingCoordinates, tangentialProjection, normalInclusion,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp only [baseCoordinates, h₀, h₁]

private theorem axis_fixed (ν : ℕ) (z : Model 4) (hz : ASDGeometry.normalProjection z = 0) :
    (z 2 = 0 ∧ z 3 = 0) ∧ normalUniformizingCoordinates ν z = z := by
  have hp : ASDGeometry.normalProjection z 0 = z 2 ∧ ASDGeometry.normalProjection z 1 = z 3 := by
    simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hz] at hp
  have h₂ : z 2 = 0 := hp.1.symm
  have h₃ : z 3 = 0 := hp.2.symm
  have h0 : NormalCone.coverMap ν (0 : Model 2) = 0 :=
    norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
  refine ⟨⟨h₂, h₃⟩, ?_⟩
  rw [normalUniformizingCoordinates, hz, h0, map_zero, add_zero]
  ext i
  fin_cases i <;>
    simp [tangentialProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, h₂, h₃]

private theorem base_derivative (w u : Model 4) :
    mvfderiv 𝓘(ℝ, Model 4) baseCoordinates w
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u) = baseCoordinates u := by
  change mvfderiv 𝓘(ℝ, Model 4) firstPair w
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u) = firstPair u
  rw [mvfderiv_eq_fderiv, firstPair.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg firstPair ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).apply_symm_apply u)


-- The identity is stated in the actual tangent fibers. Testing against
-- arbitrary covectors avoids any transport along an equality of endpoints.
private theorem derivativeOfBaseGerm :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  ∀ (L : Model 2 → Completion.Ambient d) (f : Model 4 → Completion.Ambient d)
    (w : Model 4),
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ L (baseCoordinates w) →
    f =ᶠ[𝓝 w] L ∘ baseCoordinates →
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f w ∧
        ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
          (u : Model 4),
          b (f w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) =
          b (L (baseCoordinates w)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates w)).symm
              (baseCoordinates u))) := by
  intro K d G
  let _ := G.ambientCharts; let _ := G.ambientManifold
  intro L f w hL he
  have hb : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2) ∞ baseCoordinates w :=
    (show ContDiff ℝ ∞ baseCoordinates from firstPair.contDiff).contMDiff.contMDiffAt
  refine ⟨(hL.comp w hb).congr_of_eventuallyEq he, ?_⟩
  intro b u
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u
  let a := (b (L (baseCoordinates w))).comp
    ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w)).comp
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates w)).symm.toContinuousLinearMap))
  calc
    _ = b ((L ∘ baseCoordinates) w)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (L ∘ baseCoordinates) w v) := by
      rw [he.mfderiv_eq, he.self_of_nhds]
      rfl
    _ = a (mvfderiv 𝓘(ℝ, Model 4) baseCoordinates w v) := by
      rw [mfderiv_comp w (hL.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))]
      rfl
    _ = _ := congrArg a (base_derivative w u)

-- Recover the full relative disk, including zero vectors. The projection
-- and its smoothness are already defined on the larger target of T.
private theorem projectionOnTarget :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ : ℝ),
    range (Completion.surfaceMap d) ⊆ T.target →
    (∀ p, T.symm (Completion.surfaceMap d p) = z p) →
    (∀ x ∈ T.source, T.symm (F x) = x) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) →
    T.target = F '' T.source →
    let P : Completion.Ambient d → Completion.Ambient d :=
      fun y => Completion.surfaceMap d (T.symm y).proj
    let O := fun a : ℝ => {y | y ∈ T.target ∧ q (T.symm y) < a ^ 2}
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ P T.target ∧
    (∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p) ∧
    ∀ a : ℝ, 0 < a → a ≤ r₀ →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a) ∧
      O a = F '' {x | q x < a ^ 2} ∧
      MapsTo P (O a) (O a) ∧ EqOn (P ∘ P) P (O a) ∧
      (∀ y ∈ O a, P y = y ↔ q (T.symm y) = 0) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r₀ htarget hzero hleft hright hball himage
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let P : Completion.Ambient d → Completion.Ambient d :=
    fun y => Completion.surfaceMap d (T.symm y).proj
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  have hπ : ContMDiff J (𝓡 2) ∞
      (TotalSpace.proj : NormalTotal d → Completion.Surface d) :=
    Bundle.contMDiff_proj (CompletedNormalFiber d)
  have hP : ContMDiffOn (𝓡 4) (𝓡 4) ∞ P T.target :=
    G.surfaceEmbedding.contMDiff.comp_contMDiffOn
      (hπ.comp_contMDiffOn T.symm.contMDiffOn)
  have hfix : ∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p := by
    intro p
    exact congrArg (fun x : NormalTotal d => Completion.surfaceMap d x.proj) (hzero p)
  obtain ⟨_, hcont, _, hz, _⟩ := relative_normal_metric_gives_a_smooth_squared_radius d
  refine ⟨hP, hfix, ?_⟩
  intro a ha har
  let U := {y | y ∈ T.target ∧ q (T.symm y) < a ^ 2}
  have hpre : IsOpen {x | q x < a ^ 2} := isOpen_lt hcont continuous_const
  have hop : IsOpen U :=
    T.symm.contMDiffOn.continuousOn.isOpen_inter_preimage T.open_target hpre
  have hin : range (Completion.surfaceMap d) ⊆ U := by
    rintro _ ⟨p, rfl⟩
    refine ⟨htarget ⟨p, rfl⟩, ?_⟩
    exact ((congrArg q (hzero p)).trans ((hz (z p)).mpr rfl)).trans_lt (pow_pos ha 2)
  refine ⟨hop, hin, hP.mono (fun _ hy => hy.1), ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨hy, hq⟩
      exact ⟨T.symm y, hq, hright y hy⟩
    · rintro ⟨x, hx, rfl⟩
      have hxs := hball x (le_trans (show q x ≤ a ^ 2 from le_of_lt hx)
        (pow_le_pow_left₀ ha.le har 2))
      have htarget' : F x ∈ T.target := by
        rw [himage]
        exact ⟨x, hxs, rfl⟩
      refine ⟨htarget', ?_⟩
      exact (congrArg q (hleft x hxs)).trans_lt hx
  · exact fun y _ => hin ⟨(T.symm y).proj, rfl⟩
  · exact fun y _ => hfix (T.symm y).proj
  · intro y hy
    constructor
    · intro he
      have hsym : T.symm y = z (T.symm y).proj :=
        (congrArg T.symm he.symm).trans (hzero (T.symm y).proj)
      exact (congrArg q hsym).trans ((hz (z (T.symm y).proj)).mpr rfl)
    · intro hq
      have hsym : T.symm y = z (T.symm y).proj := by
        have h := (hz (T.symm y)).mp hq
        exact congrArg (fun v => (⟨(T.symm y).proj, v⟩ : NormalTotal d)) h
      have he : T.symm y = T.symm (P y) := hsym.trans (hzero (T.symm y).proj).symm
      exact (hright (P y) (htarget ⟨(T.symm y).proj, rfl⟩)).symm.trans
        ((congrArg F he.symm).trans (hright y hy.1))

theorem normalProjectionRetractsEverySmallerMetricTube :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ) (W : Completion.Surface d → Set (Model 2))
    (D' : Completion.Surface d → AdaptedNormalChart G),
    0 < s → s ≤ r₀ →
    T.target = F '' T.source →
    range (Completion.surfaceMap d) ⊆ T.target →
    (∀ p, T.symm (Completion.surfaceMap d p) = z p) →
    (∀ x ∈ T.source, T.symm (F x) = x) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ x : NormalTotal d, q x ≤ r₀ ^ 2 → x ∈ T.source) →
    (∀ t, IsOpen (W t) ∧ W t ⊆ (surfaceChart d t).source) →
    (∀ t, (D' t).chart.source = {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2} ∧
      ∀ w ∈ (D' t).chart.source,
        q (T.symm ((D' t).chart w)) = normalRadius w ^ 2 ∧
        (T.symm ((D' t).chart w)).proj = surfaceChart d t (baseCoordinates w)) →
    (⋃ t, (D' t).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < (s / 2) ^ 2} →
    let P : Completion.Ambient d → Completion.Ambient d :=
      fun y => Completion.surfaceMap d (T.symm y).proj
    let O := fun a : ℝ => {y | y ∈ T.target ∧ q (T.symm y) < a ^ 2}
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ P T.target ∧
    (∀ p, P (Completion.surfaceMap d p) = Completion.surfaceMap d p) ∧
    (∀ a : ℝ, 0 < a → a < s / 2 →
      IsOpen (O a) ∧ range (Completion.surfaceMap d) ⊆ O a ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ P (O a) ∧
      O a = F '' {x | q x < a ^ 2} ∧
      MapsTo P (O a) (O a) ∧ EqOn (P ∘ P) P (O a) ∧
      (∀ y ∈ O a, P y = y ↔ q (T.symm y) = 0) ∧
      O a ⊆ ⋃ t, (D' t).chart.target) ∧
    ∀ t : Completion.Surface d,
      let L := Completion.surfaceMap d ∘ surfaceChart d t
      let C := D' t
      IsOpen (W t) ∧ ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L (W t) ∧
      (∀ w ∈ C.chart.source,
        baseCoordinates w ∈ W t ∧ P (C.chart w) = L (baseCoordinates w) ∧
        (∀ a : ℝ, 0 < a → (C.chart w ∈ O a ↔ normalRadius w < a)) ∧
        (∀ᶠ y in 𝓝 w, P (C.chart y) = L (baseCoordinates y)) ∧
        let f := P ∘ C.chart
        ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f w ∧
        ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
          (u : Model 4),
          b (f w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) =
          b (L (baseCoordinates w)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates w)).symm
              (baseCoordinates u)))) ∧
      ∀ (n : ℕ) (w : Model 4), w ∈ uniformizingSource G n C →
        ASDGeometry.normalProjection w = 0 →
        w ∈ C.chart.source ∧ baseCoordinates w ∈ W t ∧
        (∀ᶠ y in 𝓝 w, P (C.chart y) = L (baseCoordinates y)) ∧
        let f := P ∘ uniformizingMap G n C
        f =ᶠ[𝓝 w] L ∘ baseCoordinates ∧
        ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ f w ∧
        ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
          (u : Model 4),
          b (f w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) =
          b (L (baseCoordinates w)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates w)).symm
              (baseCoordinates u))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := G.surfaceT2; let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r₀ s W D' hs hsr htarget hsurface hzero hleft hright hball hW hD hcover
  let P : Completion.Ambient d → Completion.Ambient d :=
    fun y => Completion.surfaceMap d (T.symm y).proj
  obtain ⟨hP, hfix, hall⟩ := projectionOnTarget d F T r₀ hsurface hzero
    hleft hright hball htarget
  refine ⟨hP, hfix, ?_, ?_⟩
  · intro a ha has
    have har := has.le.trans ((half_lt_self hs).le.trans hsr)
    obtain ⟨hop, hin, hsm, heq, hmap, hid, hiff⟩ := hall a ha har
    refine ⟨hop, hin, hsm, heq, hmap, hid, hiff, ?_⟩
    rw [hcover]
    exact fun _ hy => ⟨hy.1, hy.2.trans ((sq_lt_sq₀ ha.le (half_pos hs).le).mpr has)⟩
  intro t
  let L := Completion.surfaceMap d ∘ surfaceChart d t
  let C := D' t
  have hL : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L (W t) :=
    G.surfaceEmbedding.contMDiff.comp_contMDiffOn
      ((surfaceChart_spec d t).2.2.1.mono (hW t).2)
  have hbase : ∀ w ∈ C.chart.source, baseCoordinates w ∈ W t := by
    intro w hw
    have hw' : w ∈ (D' t).chart.source := hw
    rw [(hD t).1] at hw'
    exact hw'.1
  have hfactor : ∀ w ∈ C.chart.source, P (C.chart w) = L (baseCoordinates w) :=
    fun w hw => congrArg (Completion.surfaceMap d) ((hD t).2 w hw).2
  have hgerm : ∀ w ∈ C.chart.source, P ∘ C.chart =ᶠ[𝓝 w] L ∘ baseCoordinates := by
    intro w hw
    filter_upwards [C.chart.open_source.mem_nhds hw] with y hy
    exact hfactor y hy
  refine ⟨(hW t).1, hL, ?_, ?_⟩
  · intro w hw
    have hb := hbase w hw
    have hl := hL.contMDiffAt ((hW t).1.mem_nhds hb)
    refine ⟨hb, hfactor w hw, ?_, hgerm w hw,
      derivativeOfBaseGerm G L (P ∘ C.chart) w hl (hgerm w hw)⟩
    intro a ha
    have ht : C.chart w ∈ ⋃ u, (D' u).chart.target :=
      mem_iUnion.mpr ⟨t, C.chart.map_source hw⟩
    rw [hcover] at ht
    have hr : 0 ≤ normalRadius w := Real.sqrt_nonneg _
    have hq := ((hD t).2 w hw).1
    constructor
    · intro hy
      exact (sq_lt_sq₀ hr ha.le).mp (hq.symm.trans_lt hy.2)
    · intro hy
      exact ⟨ht.1, hq.trans_lt ((sq_lt_sq₀ hr ha.le).mpr hy)⟩
  · intro n w hw hn
    have hfixed := (axis_fixed n w hn).2
    have hsrc : w ∈ C.chart.source := by
      change normalUniformizingCoordinates n w ∈ C.chart.source at hw
      rwa [hfixed] at hw
    have hcoverGerm : P ∘ uniformizingMap G n C =ᶠ[𝓝 w] L ∘ baseCoordinates := by
      filter_upwards [(uniformizingSource_isOpen G n C).mem_nhds hw] with y hy
      exact (hfactor (normalUniformizingCoordinates n y) hy).trans
        (congrArg L (base_unchanged n y))
    have hb := hbase w hsrc
    exact ⟨hsrc, hb, hgerm w hsrc, hcoverGerm,
      derivativeOfBaseGerm G L (P ∘ uniformizingMap G n C) w
        (hL.contMDiffAt ((hW t).1.mem_nhds hb)) hcoverGerm⟩

end KnotHolonomy.ProofExecution20261113.OriginalNormalProjectionRetractsEverySmallerMetricTube
