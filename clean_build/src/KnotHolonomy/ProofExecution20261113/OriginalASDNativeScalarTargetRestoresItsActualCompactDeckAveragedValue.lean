import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetRestoresItsActualCompactDeckAveragedValue

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1187:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f450076e8c7d_B1187_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Base := Model 4
private abbrev ScalarCover :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Base) ASDAdjoint.AdjointModel

private def restrictLpRaw {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) : Lp F 2 η :=
  ((Lp.memLp f).mono_measure h).toLp f

private theorem restrictLpRaw_read {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    (fun x => restrictLpRaw h f x) =ᵐ[η] fun x => f x :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

private def restrictLpL {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) : Lp F 2 μ →L[ℝ] Lp F 2 η := by
  let f : Lp F 2 μ →ₗ[ℝ] Lp F 2 η :=
    { toFun := restrictLpRaw h
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [restrictLpRaw_read h (x+y),ae_mono h (Lp.coeFn_add x y),
          Lp.coeFn_add (restrictLpRaw h x) (restrictLpRaw h y),
          restrictLpRaw_read h x,restrictLpRaw_read h y] with a hxy hsum hr hx hy
        change restrictLpRaw h (x+y) a = (restrictLpRaw h x+restrictLpRaw h y) a
        rw [hxy,hsum,hr]
        change x a + y a = restrictLpRaw h x a + restrictLpRaw h y a
        rw [hx,hy]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [restrictLpRaw_read h (c • x),ae_mono h (Lp.coeFn_smul c x),
          Lp.coeFn_smul c (restrictLpRaw h x),restrictLpRaw_read h x] with a hcx hsm hr hx
        change restrictLpRaw h (c • x) a = (c • restrictLpRaw h x) a
        rw [hcx,hsm,hr]
        change c • x a = c • restrictLpRaw h x a
        rw [hx] }
  refine f.mkContinuous 1 fun g => ?_
  change ‖restrictLpRaw h g‖ ≤ 1 * ‖g‖
  rw [one_mul,Lp.norm_def,eLpNorm_congr_ae (restrictLpRaw_read h g),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_mono_measure _ h)

private theorem restrictLpL_read {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    (fun x => restrictLpL h f x) =ᵐ[η] fun x => f x :=
  restrictLpRaw_read h f

private theorem restrictLpL_zero_iff {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    restrictLpL h f = 0 ↔ (fun x => f x) =ᵐ[η] 0 := by
  constructor
  · intro hz
    exact (restrictLpL_read h f).symm.trans (hz.symm ▸ Lp.coeFn_zero (E := F) (p := 2) (μ := η))
  · intro hz
    exact Lp.ext ((restrictLpL_read h f).trans (hz.trans (Lp.coeFn_zero F 2 η).symm))

private def smoothValues {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Base) : Submodule ℝ (Lp F 2 μ) where
  carrier := {f | ∃ θ : Base → F, ContDiff ℝ ∞ θ ∧ (fun x => f x) =ᵐ[μ] θ}
  zero_mem' := ⟨0,contDiff_const,Lp.coeFn_zero F 2 μ⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨a,ha,hfa⟩ := hf
    obtain ⟨b,hb,hgb⟩ := hg
    exact ⟨a+b,ha.add hb,(Lp.coeFn_add f g).trans (hfa.add hgb)⟩
  smul_mem' := by
    intro c f hf
    obtain ⟨a,ha,hfa⟩ := hf
    exact ⟨c • a,ha.const_smul c,(Lp.coeFn_smul c f).trans (hfa.const_smul c)⟩

private theorem smoothValues_dense {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Base) [IsFiniteMeasureOnCompacts μ] :
    DenseRange (smoothValues (F := F) μ).subtype := by
  have hd := Lp.dense_hasCompactSupport_contDiff (F := F) (μ := μ)
    (p := 2) (by norm_num)
  refine hd.mono ?_
  intro f hf
  obtain ⟨θ,hθ,_,hs⟩ := hf
  exact ⟨⟨f,θ,hs,hθ⟩,rfl⟩

private theorem extend_supported_reconstruction {L Y Z : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : Submodule ℝ L) (hDense : DenseRange D.subtype)
    (read : Y →L[ℝ] L) (outside : Y →L[ℝ] Z) (loc : L →L[ℝ] L)
    (hUnique : ∀ y : Y, outside y = 0 → read y = 0 → y = 0)
    (B : ℝ) (hCore : ∀ f : D, ∃ y : Y,
      outside y = 0 ∧ read y = loc f.val ∧ ‖y‖ ≤ B * ‖f.val‖) :
    ∃ ret : L →L[ℝ] Y, (∀ f : L, outside (ret f) = 0) ∧
      (∀ f : L, read (ret f) = loc f) := by
  classical
  choose r hr hs hB using hCore
  have unique (a b : Y) (ha : outside a = 0) (hb : outside b = 0)
      (hab : read a = read b) : a = b :=
    sub_eq_zero.mp (hUnique (a-b) (by rw [map_sub,ha,hb,sub_zero])
      (by rw [map_sub,hab,sub_self]))
  let F : D →ₗ[ℝ] Y :=
    { toFun := r
      map_add' := by
        intro a b
        apply unique _ _ (hr _) (by rw [map_add,hr a,hr b,add_zero])
        rw [hs (a+b),map_add,hs a,hs b]
        exact loc.map_add a.val b.val
      map_smul' := by
        intro c a
        apply unique _ _ (hr _) (by rw [map_smul,hr a,smul_zero])
        rw [hs (c • a),map_smul,hs a]
        exact loc.map_smul c a.val }
  let ret := F.extendOfNorm D.subtype
  have hRet (f : D) : ret f.val = r f :=
    LinearMap.extendOfNorm_eq hDense ⟨B,hB⟩ f
  refine ⟨ret,?_,?_⟩
  · refine hDense.induction ?_ (isClosed_eq (outside.continuous.comp ret.continuous) continuous_const)
    rintro _ ⟨f,rfl⟩
    change outside (ret f.val) = 0
    rw [hRet,hr]
  · refine hDense.induction ?_ (isClosed_eq (read.continuous.comp ret.continuous) loc.continuous)
    rintro _ ⟨f,rfl⟩
    change read (ret f.val) = loc f.val
    rw [hRet,hs]

run_cmd recordBoundary "RESTRICTED_L2_AND_DENSE_LINEAR_EXTENSION_CHECKED"

private abbrev DeckOn (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (Base ≃ₗᵢ[ℝ] Base) × (F ≃ₗᵢ[ℝ] F)

private abbrev Deck := DeckOn ASDAdjoint.AdjointModel

private abbrev CoverTensor (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Base) F

private theorem actual_cutoff_onLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : Set Base) (hQ : IsCompact Q) (χ : Base → ℝ) (hχ : Continuous χ) :
    let μ := (volume : Measure Base).restrict Q
    ∃ M : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ∀ f : Lp F 2 μ, (fun x => M f x) =ᵐ[μ] fun x => χ x • f x := by
  intro μ
  obtain ⟨K,hK⟩ := hQ.exists_bound_of_continuousOn hχ.continuousOn
  have hBound (f : Lp F 2 μ) : ∀ᵐ x ∂μ, ‖χ x • f x‖ ≤ max K 0 * ‖f x‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Base)) hQ.measurableSet] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hK x hx).trans (le_max_left _ _)) (norm_nonneg _)
  let hm (f : Lp F 2 μ) : MemLp (fun x => χ x • f x) 2 μ :=
    (Lp.memLp f).of_le_mul (hχ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)) (hBound f)
  let mul (f : Lp F 2 μ) : Lp F 2 μ := (hm f).toLp _
  have hr (f : Lp F 2 μ) : (fun x => mul f x) =ᵐ[μ] fun x => χ x • f x := (hm f).coeFn_toLp
  let M : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := mul
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hr (f+g),hr f,hr g,Lp.coeFn_add f g,Lp.coeFn_add (mul f) (mul g)]
          with x hfg hf hg hsum hs
        change mul (f+g) x = (mul f + mul g) x
        rw [hfg,hs,hsum]
        change χ x • (f x + g x) = mul f x + mul g x
        rw [hf,hg,smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hr (c • f),hr f,Lp.coeFn_smul c f,Lp.coeFn_smul c (mul f)]
          with x hcf hf hsc hs
        change mul (c • f) x = (c • mul f) x
        rw [hcf,hs,hsc]
        change χ x • (c • f x) = c • mul f x
        rw [hf,smul_comm] }
  refine ⟨M.mkContinuous (max K 0) ?_,hr⟩
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hr f,hBound f] with x hx hb
  change ‖mul f x‖ ≤ max K 0 * ‖f x‖
  rwa [hx]

run_cmd recordBoundary "ORIGINAL_POINTWISE_CUTOFF_CLM_CHECKED"

private abbrev CoverLp (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Base) := Lp (CoverTensor F) 2 μ

set_option maxHeartbeats 450000 in
private def coverDeckLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Base) (g : DeckOn F)
    (hg : MeasurePreserving (g.1.symm : Base → Base) μ μ) :
    CoverLp F μ →L[ℝ] CoverLp F μ :=
  ((fullCoverTensorDeckValue 0 g).compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ (E := CoverTensor F) (p := 2) ℝ
      (g.1.symm : Base → Base) hg).toContinuousLinearMap

run_cmd recordBoundary "ORIGINAL_DECK_PULLBACK_CLM_CHECKED"

set_option maxHeartbeats 450000 in
private theorem coverDeckLp_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Base) (g : DeckOn F)
    (hg : MeasurePreserving (g.1.symm : Base → Base) μ μ)
    (f : CoverLp F μ) (a : Base → CoverTensor F)
    (ha : (fun x => f x) =ᵐ[μ] a) :
    (fun z => coverDeckLp μ g hg f z) =ᵐ[μ] fullCoverTensorDeckTransform 0 g a := by
  let b := Lp.compMeasurePreserving (g.1.symm : Base → Base) hg f
  have hb : (fun z => b z) =ᵐ[μ] fun z => a (g.1.symm z) :=
    (Lp.coeFn_compMeasurePreserving f hg).trans (hg.quasiMeasurePreserving.ae_eq_comp ha)
  exact ((fullCoverTensorDeckValue 0 g).coeFn_compLpL b).trans
    (hb.fun_comp (fullCoverTensorDeckValue 0 g))

run_cmd recordBoundary "ORIGINAL_DECK_PULLBACK_REPRESENTATIVE_CHECKED"

set_option maxHeartbeats 450000 in
private theorem finite_l2_mean_read {I X F : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Base) (D : I → X →L[ℝ] Lp F 2 μ) (f : X) (a : I → Base → F)
    (ha : ∀ i, (fun z => D i f z) =ᵐ[μ] a i) :
    let n : ℝ := (Fintype.card I : ℝ)⁻¹
    (fun z => (n • ∑ i, D i) f z) =ᵐ[μ] fun z => n • ∑ i, a i z := by
  intro n
  have hs : (fun z => (∑ i, D i f) z) =ᵐ[μ] fun z => ∑ i : I, a i z := by
    refine (Lp.coeFn_finsetSum _ (fun i => D i f)).trans ?_
    have hAll : ∀ᵐ z ∂μ, ∀ i : I, D i f z = a i z := ae_all_iff.mpr ha
    filter_upwards [hAll] with z hz
    simp only [Finset.sum_apply,hz]
  simp only [smul_apply,sum_apply]
  exact (Lp.coeFn_smul n _).trans (hs.fun_comp (fun v : F => n • v))

run_cmd recordBoundary "FINITE_L2_MEAN_REPRESENTATIVE_CHECKED"

set_option maxHeartbeats 600000 in
private theorem actual_localized_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : Set Base) (hQ : IsCompact Q)
    (Gamma : Subgroup (DeckOn F)) [Fintype Gamma] (χ : Base → ℝ) (hχ : Continuous χ) :
    let μ := (volume : Measure Base).restrict Q
    (∀ g : Gamma, MeasurePreserving (g.val.1.symm : Base → Base) μ μ) →
    ∃ loc : CoverLp F μ →L[ℝ] CoverLp F μ,
      ∀ (f : CoverLp F μ) (θ : Base → CoverTensor F), (fun z => f z) =ᵐ[μ] θ →
        (fun z => loc f z) =ᵐ[μ] fullCoverTensorDeckAverage 0 Gamma (fun z => χ z • θ z) := by
  intro μ hMP
  obtain ⟨M,hM⟩ := actual_cutoff_onLp (F := CoverTensor F) Q hQ χ hχ
  let D (g : Gamma) : CoverLp F μ →L[ℝ] CoverLp F μ := coverDeckLp μ g.val (hMP g)
  let Avg : CoverLp F μ →L[ℝ] CoverLp F μ := (Fintype.card Gamma : ℝ)⁻¹ • ∑ g, D g
  refine ⟨Avg.comp M,?_⟩
  intro f θ hθ
  let a : Base → CoverTensor F := fun z => χ z • θ z
  have ha : (fun z => M f z) =ᵐ[μ] a :=
    (hM f).trans (hθ.mono fun z hz => congrArg (fun v => χ z • v) hz)
  change (fun z => Avg (M f) z) =ᵐ[μ] fullCoverTensorDeckAverage 0 Gamma a
  exact finite_l2_mean_read μ D (M f) (fun g => fullCoverTensorDeckTransform 0 g.val a)
    (fun g => coverDeckLp_read μ g.val (hMP g) (M f) a ha)

run_cmd recordBoundary "ORIGINAL_LOCALIZED_L2_AVERAGE_CHECKED"

private theorem actual_smooth_localized_average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : Set Base)
    (Gamma : Subgroup (DeckOn F)) [Fintype Gamma]
    (hQ : ∀ g : Gamma, MapsTo (g.val.1 : Base → Base) Q Q)
    (χ : Base → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχQ : tsupport χ ⊆ Q)
    (θ : Base → CoverTensor F) (hθ : ContDiff ℝ ∞ θ) :
    let avg := fullCoverTensorDeckAverage 0 Gamma (fun z => χ z • θ z)
    ContDiff ℝ ∞ avg ∧ tsupport avg ⊆ Q := by
  intro avg
  refine ⟨full_cover_tensor_deck_average_smooth 0 Gamma _ (hχ.smul hθ),?_⟩
  intro z hz
  obtain ⟨g,y,hy,rfl⟩ := Set.mem_iUnion.mp
    (full_cover_tensor_deck_average_tsupport_subset 0 Gamma (fun z => χ z • θ z) hz)
  have ha : tsupport (fun z => χ z • θ z) ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    apply Function.mem_support.mpr
    intro h
    apply (Function.mem_support.mp hx)
    rw [h]
    exact zero_smul ℝ (θ x)
  exact hQ g (hχQ (ha hy))

run_cmd recordBoundary "ORIGINAL_ZERO_CUTOFF_DECK_AVERAGE_AND_COMPACT_SUPPORT_CHECKED"

private theorem compact_saturated_cover_integral {P : Type*} [MeasurableSpace P]
    {A Q : Set Base} (hA : MeasurableSet A) (hQ : MeasurableSet Q)
    {covered target : Set P} (hCovered : MeasurableSet covered) (hSub : covered ⊆ target)
    {μ : Measure P} (φ : A → P) (ρ : Base → ℝ≥0∞) (B : ℝ≥0∞)
    (hMP : MeasurePreserving φ
      ((Measure.comap (Subtype.val : A → Base) volume).withDensity (ρ ∘ Subtype.val))
      (μ.restrict target))
    (hSat : ∀ z : A, φ z ∈ covered ↔ z.val ∈ Q) (hB : ∀ z ∈ Q, ρ z ≤ B)
    (F : P → ℝ≥0∞) (hF : AEMeasurable F (μ.restrict covered))
    (f : Base → ℝ≥0∞) (hf : AEMeasurable f (volume.restrict Q))
    (hRead : ∀ z : A, z.val ∈ Q → F (φ z) = f z.val) :
    (∫⁻ p in covered, F p ∂μ) ≤ B * ∫⁻ z in Q, f z := by
  let ι : A → Base := Subtype.val
  let ν := Measure.comap ι volume
  let νQ := Measure.comap ι (volume.restrict Q)
  let η := ν.withDensity (ρ ∘ ι)
  let V := ι ⁻¹' Q
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hA
  have hV : MeasurableSet V := hι.measurable hQ
  have hνQ : νQ = ν.restrict V := hι.comap_restrict volume Q
  have hφ : φ ⁻¹' covered = V := Set.ext hSat
  have hPush : MeasurePreserving φ (η.restrict V) (μ.restrict covered) := by
    have h := hMP.restrict_preimage hCovered
    rwa [hφ,Measure.restrict_restrict hCovered,Set.inter_eq_left.mpr hSub] at h
  have hUpper : η.restrict V ≤ B • νQ := by
    calc
      _ = νQ.withDensity (ρ ∘ ι) := by
        rw [hνQ]
        exact restrict_withDensity (μ := ν) hV (ρ ∘ ι)
      _ ≤ νQ.withDensity (fun _ => B) := by
        apply withDensity_mono
        rw [hνQ]
        filter_upwards [ae_restrict_mem hV] with z hz
        exact hB z.val hz
      _ = _ := withDensity_const B
  have hAE : ∀ᵐ z ∂νQ, z.val ∈ Q := by
    rw [hνQ]
    exact ae_restrict_mem hV
  have hReadAE : (fun z => F (φ z)) =ᵐ[νQ] fun z => f (ι z) :=
    hAE.mono hRead
  have hImage : Measure.map ι νQ ≤ volume.restrict Q := by
    change Measure.map ι (Measure.comap ι (volume.restrict Q)) ≤ _
    rw [hι.map_comap]
    exact Measure.restrict_le_self
  calc
    _ = ∫⁻ z, F (φ z) ∂(η.restrict V) := by
      rw [← hPush.map_eq] at hF ⊢
      exact lintegral_map' hF hPush.measurable.aemeasurable
    _ ≤ ∫⁻ z, F (φ z) ∂(B • νQ) := lintegral_mono' hUpper le_rfl
    _ = B * ∫⁻ z, f (ι z) ∂νQ := by
      rw [lintegral_smul_measure,lintegral_congr_ae hReadAE,smul_eq_mul]
    _ = B * ∫⁻ z, f z ∂Measure.map ι νQ := by
      rw [lintegral_map' (hf.mono_measure hImage) hι.measurable.aemeasurable]
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono' hImage le_rfl)

private theorem eLpNorm_le_of_same_squares {P F C : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedAddCommGroup C]
    {μ : Measure P} {η : Measure Base} (F₀ : P → F) (f₀ : Base → C)
    (hF : AEStronglyMeasurable F₀ μ) (hf : AEStronglyMeasurable f₀ η) (B : ℝ≥0∞)
    (h : (∫⁻ p, ENNReal.ofReal (‖F₀ p‖^2) ∂μ) ≤ B * ∫⁻ z, ENNReal.ofReal (‖f₀ z‖^2) ∂η) :
    eLpNorm F₀ 2 μ ≤ B ^ (1/2 : ℝ) * eLpNorm f₀ 2 η := by
  have hSq : ∀ {a b : ℝ≥0∞}, a^2 ≤ b^2 ↔ a ≤ b := by
    intro a b
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_natCast]
    apply ENNReal.rpow_le_rpow_iff
    norm_num
  have hb : (B ^ (1/2 : ℝ))^2 = B := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  apply hSq.mp
  rw [mul_pow,hb,← original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq μ F₀ hF,
    ← original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq η f₀ hf]
  exact h

run_cmd recordBoundary "ACTUAL_SATURATED_RESTRICTED_COVER_INTEGRAL_CHECKED"

set_option linter.style.haveILetI false in
private theorem actual_covered_measure_comparison
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    ∀ Q : Set Base, IsCompact Q → Q ⊆ U →
    let covered : Set P := Subtype.val ⁻¹' (ASDGeometry.uniformizingMap G ν C.chart '' Q)
    ∀ (Gamma : Subgroup Deck) [Fintype Gamma],
      (∀ h : Gamma, MapsTo (h.val.1 : Base → Base) Q Q) →
      (∀ k : ℤ, ∃ h : Gamma, ∀ z : Base, h.val.1 z = ASDAdjoint.deckCoordinates ν k z) →
      let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let φ := ASDAdjoint.coverPoint ν C.chart
      MeasurableSet covered ∧
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ (F : P → ℝ≥0∞) (f : Base → ℝ≥0∞),
        AEMeasurable F (μ.restrict covered) → AEMeasurable f (volume.restrict Q) →
        (∀ z : Z, z.val ∈ Q → F (φ z) = f z.val) →
        (∫⁻ p in covered, F p ∂μ) ≤ B * ∫⁻ z in Q, f z := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ C U Q hQ hQU covered Gamma ft hGQ hInteger Z φ
  let muQ : Measure Base := volume.restrict Q
  have hCompactImage : IsCompact ((ASDGeometry.uniformizingMap G ν C.chart) '' Q) :=
    hQ.image_of_continuousOn (fun z hz =>
      (actual_original_uniformizing_map_continuousAt G ν C.chart z (hQU hz)).continuousWithinAt)
  have hCovClosed : IsClosed covered := hCompactImage.isClosed.preimage continuous_subtype_val
  have hCov : MeasurableSet covered := hCovClosed.measurableSet
  have hSat (z : Z) : φ z ∈ covered ↔ z.val ∈ Q := by
    constructor
    · rintro ⟨w,hw,he⟩
      have hwReg : w ∈ Z := ⟨hQU hw,by rw [he]; exact (φ z).property⟩
      let w' : Z := ⟨w,hwReg⟩
      have hEq : φ z = φ w' := Subtype.ext he.symm
      obtain ⟨k,hk⟩ := actual_original_cover_point_fibers_are_integer_deck S.bundle C w' z hEq
      obtain ⟨h,hh⟩ := hInteger k
      rw [hk,← hh]
      exact hGQ h hw
    · intro hz
      exact ⟨z.val,hz,rfl⟩
  have hComparison :
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ (F : P → ℝ≥0∞) (f : Base → ℝ≥0∞),
        AEMeasurable F (μ.restrict covered) → AEMeasurable f muQ →
        (∀ z : Z, z.val ∈ Q → F (φ z) = f z.val) →
        (∫⁻ p in covered, F p ∂μ) ≤ B * ∫⁻ z in Q, f z := by
    by_cases hP : Nonempty P
    · let q : P := Classical.choice hP
      let e := originalComplementAdaptedChart G C.chart q
      obtain ⟨hChart,hCover,_⟩ :=
        KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
          S hGeom s q
      have he : C.chart = S.metricData.normalCharts s := hChart
      rw [← he] at hCover
      have hSub : covered ⊆ e.target := by
        intro p hp
        rw [original_complement_adapted_chart_target]
        change p.val ∈ C.chart.chart.target
        obtain ⟨z,hz,hp⟩ := hp
        rw [← hp]
        exact C.chart.chart.map_source (hQU hz)
      let ρ := fun z : Base => originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) z
      have hρ : Continuous ρ := original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)
      obtain ⟨M,hM⟩ := hQ.bddAbove_image hρ.continuousOn
      refine ⟨ENNReal.ofReal M,ENNReal.ofReal_ne_top,?_⟩
      intro F f hF hf hReadF
      exact compact_saturated_cover_integral (original_off_axis_source_isOpen G ν C.chart).measurableSet
        hQ.measurableSet hCov hSub φ (fun z => ENNReal.ofReal (ρ z)) _ hCover hSat
        (fun z hz => ENNReal.ofReal_le_ofReal (hM ⟨z,hz,rfl⟩)) F hF f hf hReadF
    · letI : IsEmpty P := not_nonempty_iff.mp hP
      refine ⟨1,ENNReal.one_ne_top,?_⟩
      intro F f _ _ _
      have hZero : μ.restrict covered = 0 := Measure.eq_zero_of_isEmpty _
      rw [hZero,lintegral_zero_measure]
      exact zero_le
  exact ⟨hCov,hComparison⟩

run_cmd recordBoundary "ACTUAL_OFF_AXIS_MEASURE_AND_DECK_SATURATION_PRODUCER_CHECKED"

private abbrev NativeCoeff :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0

private def zeroIndex :
    Fin ASDDomains.coefficientDimension ≃
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0 where
  toFun i := (Fin.elim0, i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v,i⟩
    apply Prod.ext
    · funext j
      exact Fin.elim0 j
    · rfl

private def zeroCoordinateIsometry :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) ≃ₗᵢ[ℝ] NativeCoeff :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ zeroIndex

private theorem singleton_jet_norm {V : Fin 1 → Type*} [∀ i, NormedAddCommGroup (V i)]
    (x : PiLp 2 V) : ‖x 0‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]

private theorem empty_tensor_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Base) F) :
    ‖f‖ = ‖f Fin.elim0‖ := (ContinuousMultilinearMap.fin0_apply_norm f).symm

run_cmd recordBoundary "ACTUAL_SINGLE_ZERO_SLOT_AND_FIBER_VALUE_NORMS_CHECKED"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem actual_rank_zero_coefficient_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let E := S.bundle
  let g := S.metricData.metric
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  ∀ (T : ASDAdjoint.CovariantTensor E 0) (p : P),
    ‖CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 p‖ =
      ‖T p Fin.elim0‖ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E g Dref ad b T p
  let coef (T : ASDAdjoint.CovariantTensor E 0) : P → NativeCoeff :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0
  change ‖coef T p‖ = ‖T p Fin.elim0‖
  let v := T p Fin.elim0
  have hv (w : Fin 0 → TangentSpace (𝓡 4) p) : T p w = v :=
    congrArg (T p) (Subsingleton.elim _ _)
  have h : coef T p = zeroCoordinateIsometry (KnotHolonomy.ProofExecution20261113.CFCMetricReadout.originalFiberIsometry ad p b v) := by
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient ad b p (T p _) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b p v i.2
    rw [one_mul,hv]
  rw [h,zeroCoordinateIsometry.norm_map,(KnotHolonomy.ProofExecution20261113.CFCMetricReadout.originalFiberIsometry ad p b).norm_map]

run_cmd recordBoundary "ORIGINAL_NATIVE_RANK_ZERO_COEFFICIENT_ISOMETRY_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem same_native_zero_target_restores_the_actual_localized_deck_average :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := MeasureTheory.Lp Fc 2 muQ;
    let Jnative := ASDDomains.JetSpace μ 0 0;
    let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
    let covered : Set P := Subtype.val ⁻¹' (ASDGeometry.uniformizingMap G ν C.chart '' Q);
    let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0;
    let lift := fun (a : Core) (θ : Model 4 → Fc) =>
      ContDiffOn ℝ ∞ θ U ∧ ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
        (v : Fin 0 → Model 4), θ z.val v = C.fiberIsometry z
          (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)));
    ∀ (Y : Submodule ℝ Jnative), (Y : Set Jnative) = Ynative →
    ∀ (read : Y →L[ℝ] L),
      (∀ (a : Core) (y : Y), y.val = coreJet a →
        ∀ θ : Model 4 → Fc, lift a θ → (fun z => read y z) =ᵐ[muQ] θ) →
    ∀ (Gamma : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
      (∀ h : Gamma, MapsTo (h.val.1 : Model 4 → Model 4) Q Q) →
      (∀ h : Gamma, MeasurePreserving (h.val.1.symm : Model 4 → Model 4) muQ muQ) →
      (∀ k : ℤ, ∃ h : Gamma,
        (∀ z : Model 4, h.val.1 z = ASDAdjoint.deckCoordinates ν k z) ∧
        (∀ v : ad, h.val.2 v = C.isotropy k v)) →
    ∀ (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
      let localized := fun (θ : Model 4 → Fc) =>
        fullCoverTensorDeckAverage 0 Gamma (fun z => χ z • θ z);
      let supported := fun (y : Y) =>
        (fun p : P => y.val 0 p) =ᵐ[μ.restrict coveredᶜ] 0;
      ∃ Ret : L →L[ℝ] Y,
        (∀ f : L, supported (Ret f)) ∧
        (∀ f : L, (fun z => read (Ret f) z) =ᵐ[muQ] localized (fun z => f z)) ∧
        (∀ (f : L) (θ : Model 4 → Fc), ContDiff ℝ ∞ θ →
          (fun z => f z) =ᵐ[muQ] θ →
          ∃ a : Core, a.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (localized θ) ∧
            (Ret f).val = coreJet a) ∧
        (∀ y : Y, supported y → read y = 0 → y = 0)
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad μ hGeom Adj Tan AdjMap TanMap hAdj hTan s C U Core Q hQ hQU
    Fc muQ L Jnative Ynative covered coreJet lift Y hY read hRead Gamma ft hGQ hMP hInteger
    χ hχ hχQ localized supported
  let b := ASDDomains.coefficientBasis
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let φ : Z → P := ASDAdjoint.coverPoint ν C.chart
  let coord := ASDGeometry.uniformizingMap G ν C.chart
  obtain ⟨hCov,B,hB,hCompare⟩ := actual_covered_measure_comparison S hGeom s Q hQ hQU
    Gamma hGQ (fun k => by obtain ⟨h,hh,_⟩ := hInteger k; exact ⟨h,hh⟩)
  run_tac liftM (recordBoundary "ORIGINAL_OFF_AXIS_PUSHFORWARD_AND_DECK_SATURATION_CHECKED")
  let κ : ℝ≥0∞ := B ^ (1/2 : ℝ)
  have hκ : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB
  let coef (T : ASDAdjoint.CovariantTensor E 0) : P → NativeCoeff :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0
  have hNativeNorm := actual_rank_zero_coefficient_norm S
  have hL2Compare (T : ASDAdjoint.CovariantTensor E 0) (θ : Base → Fc)
      (hθMeas : AEStronglyMeasurable θ muQ) (hT : AEStronglyMeasurable (coef T) μ)
      (hr : ∀ (z : Z) (v : Fin 0 → Base), θ z.val v = C.fiberIsometry z
        (T (φ z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) :
      eLpNorm (coef T) 2 (μ.restrict covered) ≤ κ * eLpNorm θ 2 muQ := by
    apply eLpNorm_le_of_same_squares (coef T) θ hT.restrict hθMeas B
    apply hCompare
    · exact (hT.restrict.norm.aemeasurable.pow_const 2).ennreal_ofReal
    · exact (hθMeas.norm.aemeasurable.pow_const 2).ennreal_ofReal
    · intro z _
      have hz := hr z Fin.elim0
      have he : ‖coef T (φ z)‖ = ‖θ z.val‖ := by
        rw [hNativeNorm,empty_tensor_norm,hz,(C.fiberIsometry z).norm_map]
        exact congrArg (fun v : Fin 0 → TangentSpace (𝓡 4) (φ z) => ‖T (φ z) v‖) (Subsingleton.elim _ _)
      rw [he]
  run_tac liftM (recordBoundary "ORIGINAL_CFC_NORM_AND_COVER_INTEGRAL_COMPARE_CHECKED")
  let β : Fin 1 → Type := fun j => ↥(Lp (CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ)
  let p₀ : Jnative →L[ℝ] Lp NativeCoeff 2 μ := PiLp.proj (𝕜 := ℝ) 2 β (0 : Fin 1)
  have hNorm0 (x : Jnative) : ‖p₀ x‖ = ‖x‖ := singleton_jet_norm x
  have hClosure : (Y : Set Jnative) = closure (Set.range coreJet) := hY
  have hYClosed : IsClosed (Y : Set Jnative) := by rw [hClosure]; exact isClosed_closure
  letI : CompleteSpace Y := hYClosed.completeSpace_coe
  let embed (a : Core) : Y := ⟨coreJet a, by
    change coreJet a ∈ (Y : Set Jnative)
    rw [hClosure]
    exact subset_closure (Set.mem_range_self a)⟩
  have hDense : DenseRange embed := by
    intro y
    rw [closure_subtype]
    have hy := y.property
    change y.val ∈ (Y : Set Jnative) at hy
    rw [hClosure] at hy
    refine closure_mono ?_ hy
    rintro x ⟨a,rfl⟩
    exact ⟨embed a,⟨a,rfl⟩,rfl⟩
  have hCoreRead0 (a : Core) : (fun p => p₀ (coreJet a) p) =ᵐ[μ] coef a.val.val :=
    (a.val.property.2 (0 : Fin 1)).coeFn_toLp
  let inside : Y →L[ℝ] Lp NativeCoeff 2 (μ.restrict covered) :=
    (restrictLpL Measure.restrict_le_self).comp (p₀.comp Y.subtypeL)
  let outside : Y →L[ℝ] Lp NativeCoeff 2 (μ.restrict coveredᶜ) :=
    (restrictLpL Measure.restrict_le_self).comp (p₀.comp Y.subtypeL)
  have hOutside (y : Y) : outside y = 0 ↔ supported y :=
    restrictLpL_zero_iff Measure.restrict_le_self (p₀ y.val)
  run_tac liftM (recordBoundary "NATIVE_CORE_IMAGE_DENSE_AND_RESTRICTED_COORDINATES_CHECKED")
  have hInsideBound (y : Y) : ‖inside y‖ ≤ κ.toReal * ‖read y‖ := by
    refine hDense.induction_on (p := fun y : Y => ‖inside y‖ ≤ κ.toReal * ‖read y‖) y
      (isClosed_le (continuous_norm.comp inside.continuous)
        (continuous_const.mul (continuous_norm.comp read.continuous))) ?_
    intro a
    obtain ⟨θ,hθ,hEq,_⟩ := a.property s
    have hθLift : lift a θ := ⟨hθ,hEq⟩
    have hReadAE := hRead a (embed a) rfl θ hθLift
    have hCoe : (fun p => inside (embed a) p) =ᵐ[μ.restrict covered] coef a.val.val :=
      (restrictLpL_read Measure.restrict_le_self (p₀ (coreJet a))).trans
        (ae_mono Measure.restrict_le_self (hCoreRead0 a))
    have hθMeas : AEStronglyMeasurable θ muQ :=
      (Lp.aestronglyMeasurable (read (embed a))).congr hReadAE
    have h := hL2Compare a.val.val θ hθMeas (a.val.property.2 (0 : Fin 1)).aestronglyMeasurable hEq
    have hFinite : eLpNorm θ 2 muQ ≠ ⊤ := by
      rw [← eLpNorm_congr_ae hReadAE]
      exact Lp.eLpNorm_ne_top (read (embed a))
    calc
      ‖inside (embed a)‖ = (eLpNorm (coef a.val.val) 2 (μ.restrict covered)).toReal := by
        rw [Lp.norm_def,eLpNorm_congr_ae hCoe]
      _ ≤ κ.toReal * (eLpNorm θ 2 muQ).toReal := by
        rw [← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top hκ hFinite) h
      _ = κ.toReal * ‖read (embed a)‖ := by
        rw [Lp.norm_def,eLpNorm_congr_ae hReadAE]
  have hUnique (y : Y) (ho : outside y = 0) (hr : read y = 0) : y = 0 := by
    have hi : inside y = 0 := by
      have hb := hInsideBound y
      rw [hr,norm_zero,mul_zero] at hb
      exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    have hh : p₀ y.val = 0 := by
      apply Lp.ext
      apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero NativeCoeff 2 μ).symm
      exact ae_of_ae_restrict_of_ae_restrict_compl covered
        ((restrictLpL_zero_iff Measure.restrict_le_self (p₀ y.val)).mp hi)
        ((restrictLpL_zero_iff Measure.restrict_le_self (p₀ y.val)).mp ho)
    apply Subtype.ext
    change y.val = 0
    apply norm_eq_zero.mp
    rw [← hNorm0 y.val,hh,norm_zero]
  run_tac liftM (recordBoundary "DENSE_NATIVE_READ_CONTROLS_SUPPORTED_ZERO_JET_CHECKED")
  obtain ⟨loc,hLoc⟩ := actual_localized_average (F := ad) Q hQ Gamma χ hχ.continuous hMP
  let good (f : L) (θ : Base → Fc) : Prop :=
    ContDiff ℝ ∞ θ ∧ (fun z => f z) =ᵐ[muQ] θ
  let sameValue (a : Core) (θ : Base → Fc) : Prop :=
    a.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (localized θ)
  have hSmoothCore (f : L) (θ : Base → Fc) (hf : good f θ) :
      ∃ a : Core, sameValue a θ ∧ outside (embed a) = 0 ∧ read (embed a) = loc f ∧
        ‖embed a‖ ≤ (κ.toReal * ‖loc‖) * ‖f‖ := by
    obtain ⟨hθ,hf⟩ := hf
    let F : Base → Fc := localized θ
    have hField : ContDiff ℝ ∞ F ∧ tsupport F ⊆ Q :=
      actual_smooth_localized_average (F := ad) Q Gamma hGQ χ hχ hχQ θ hθ
    have hCompact : HasCompactSupport F := hQ.of_isClosed_subset (isClosed_tsupport F) hField.2
    have hDeck (k : ℤ) (z : Base) (v : Fin 0 → Base) :
        F (ASDAdjoint.deckCoordinates ν k z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = C.isotropy k (F z v) := by
      obtain ⟨h,hPos,hFiber⟩ := hInteger k
      have he := full_cover_tensor_deck_average_covariance 0 Gamma (fun z => χ z • θ z) h z v
      change F (h.val.1 z) (fun i => h.val.1 (v i)) = h.val.2 (F z v) at he
      have hArgs : (fun i : Fin 0 => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) =
          (fun i => h.val.1 (v i)) := Subsingleton.elim _ _
      rw [hArgs]
      simpa only [hPos z,hFiber] using he
    let T := actualOriginalCoverTensorDescend S hGeom s 0 F
    obtain ⟨_,hZero,hSmooth,hOrb,hCover⟩ :=
      OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
        S hGeom s F hField.1 hCompact (hField.2.trans hQU) hDeck
    have hZeroC (p : P) (hp : p ∉ covered) : coef T p = 0 := by
      have hp' : p.val ∉ coord '' tsupport F := fun h => hp (Set.image_mono hField.2 h)
      have hz : T p = 0 := hZero p hp'
      apply norm_eq_zero.mp
      rw [hNativeNorm,hz,zero_apply,norm_zero]
    have hStrong : AEStronglyMeasurable (coef T) μ := by
      letI : MeasurableSpace NativeCoeff := borel NativeCoeff
      letI : BorelSpace NativeCoeff := ⟨rfl⟩
      have hm : @Measurable P NativeCoeff (borel P) (borel NativeCoeff) (coef T) :=
        OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
          S hAdj hTan 0 T hSmooth (fun _ => 1) measurable_const 0
      exact hm.aestronglyMeasurable
    have hLocF : (fun z => loc f z) =ᵐ[muQ] F := hLoc f θ hf
    have hFMeas : AEStronglyMeasurable F muQ := (Lp.aestronglyMeasurable (loc f)).congr hLocF
    have hCmp := hL2Compare T F hFMeas hStrong (fun z v => (hCover z v).symm)
    have hSupp : (coef T).support ⊆ covered := by
      intro p hp
      by_contra hpc
      exact hp (hZeroC p hpc)
    rw [eLpNorm_restrict_eq_of_support_subset hStrong hSupp] at hCmp
    rw [← eLpNorm_congr_ae hLocF] at hCmp
    have hMem : MemLp (coef T) 2 μ :=
      hCmp.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hκ) (Lp.memLp (loc f)).eLpNorm_lt_top)
    let a : Core := ⟨⟨T,hSmooth,fun j => by
      have hj : j = (0 : Fin 1) := Fin.eq_zero j
      subst j
      exact hMem⟩,hOrb⟩
    have hA : a.val.val = T := rfl
    refine ⟨a,rfl,?_,?_,?_⟩
    · apply (hOutside (embed a)).mpr
      have hAe := ae_mono (Measure.restrict_le_self (s := coveredᶜ)) (hCoreRead0 a)
      filter_upwards [hAe,ae_restrict_mem (μ := μ) hCov.compl] with p hp hout
      exact hp.trans (hZeroC p hout)
    · exact Lp.ext ((hRead a (embed a) rfl F ⟨hField.1.contDiffOn,fun z v => (hCover z v).symm⟩).trans hLocF.symm)
    · have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hκ (Lp.eLpNorm_ne_top (loc f))) hCmp
      rw [ENNReal.toReal_mul,← Lp.norm_def] at hb
      have hCoreNorm : ‖embed a‖ = (eLpNorm (coef T) 2 μ).toReal := by
        change ‖coreJet a‖ = _
        rw [← hNorm0 (coreJet a),Lp.norm_def,eLpNorm_congr_ae (hCoreRead0 a),hA]
      rw [hCoreNorm]
      exact hb.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (loc.le_opNorm f) ENNReal.toReal_nonneg)
  run_tac liftM (recordBoundary "THE_SAME_SMOOTH_COMPACT_CORE_AND_ORDER_ZERO_BOUND_CHECKED")
  letI : IsFiniteMeasureOnCompacts muQ :=
    MeasureTheory.instIsFiniteMeasureOnCompactsRestrict (μ := (volume : Measure Base)) (s := Q)
  let D : Submodule ℝ L := smoothValues (F := Fc) muQ
  run_tac liftM (recordBoundary "ACTUAL_SMOOTH_VALUE_SUBMODULE_TYPED")
  have hDenseD : DenseRange D.subtype := smoothValues_dense (F := Fc) muQ
  run_tac liftM (recordBoundary "ACTUAL_SMOOTH_VALUE_SUBMODULE_DENSITY_CHECKED")
  have hDGood (f : D) : ∃ θ, good f.val θ := by
    obtain ⟨θ,hθ,hf⟩ := f.property
    exact ⟨θ,hθ,hf⟩
  run_tac liftM (recordBoundary "ACTUAL_SMOOTH_VALUE_REPRESENTATIVES_TYPED")
  have hOnD (f : D) : ∃ y : Y, outside y = 0 ∧ read y = loc f.val ∧
      ‖y‖ ≤ (κ.toReal * ‖loc‖) * ‖f.val‖ := by
    obtain ⟨θ,hθ⟩ := hDGood f
    obtain ⟨a,_,ho,hr,hn⟩ := hSmoothCore f.val θ hθ
    exact ⟨embed a,ho,hr,hn⟩
  run_tac liftM (recordBoundary "ACTUAL_SUPPORTED_CORE_INPUT_TYPED")
  let O := Lp NativeCoeff 2 (μ.restrict coveredᶜ)
  let iL₁ : NormedAddCommGroup L := inferInstance
  let iL₂ : NormedSpace ℝ L := inferInstance
  let iY₁ : NormedAddCommGroup Y := inferInstance
  let iY₂ : NormedSpace ℝ Y := inferInstance
  let iY₃ : CompleteSpace Y := inferInstance
  let iO₁ : NormedAddCommGroup O := inferInstance
  let iO₂ : NormedSpace ℝ O := inferInstance
  have hExtend := @extend_supported_reconstruction L Y O iL₁ iL₂ iY₁ iY₂ iY₃ iO₁ iO₂
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_EXTENSION_TYPECLASS_ARGUMENTS_TYPED")
  have hExtendOn := hExtend D hDenseD read outside loc
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_EXTENSION_LINEAR_INPUTS_TYPED")
  obtain ⟨Ret,hRetSupp,hRetRead⟩ := hExtendOn hUnique (κ.toReal * ‖loc‖) hOnD
  run_tac liftM (recordBoundary "ACTUAL_SUPPORTED_LINEAR_RETURN_EXTENSION_CHECKED")
  refine ⟨Ret,fun f => (hOutside _).mp (hRetSupp f),?_,?_,?_⟩
  · intro f
    rw [hRetRead]
    exact hLoc f (fun z => f z) Filter.EventuallyEq.rfl
  · intro f θ hθ hf
    obtain ⟨a,ha,ho,hr,_⟩ := hSmoothCore f θ ⟨hθ,hf⟩
    have he : Ret f = embed a :=
      sub_eq_zero.mp (hUnique (Ret f - embed a) (by rw [map_sub,hRetSupp,ho,sub_zero])
        (by rw [map_sub,hRetRead,hr,sub_self]))
    exact ⟨a,ha,congrArg Subtype.val he⟩
  · intro y hy hr
    exact hUnique y ((hOutside y).mpr hy) hr

run_cmd recordBoundary "SAME_NATIVE_TARGET_RETURN_AND_SUPPORTED_INJECTIVITY_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetRestoresItsActualCompactDeckAveragedValue
