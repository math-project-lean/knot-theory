import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped _root_.Topology Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactProbesSeparateTheirSameNativeWindow
universe u

def ExpectedOriginalASDActualCompactProbesSeparateTheirSameNativeWindow : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let N := Lp NativeTargetValue 2 μ
    let B := ASDLinearization.TargetSpace μ 1
    let core := ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (pack : B → N) (U : Set P) (_hU : IsOpen U) (_hσ : IsSigmaCompact U)
      (d : ℕ) (columns : Fin d → P → NativeTargetValue),
      (∀ q ∈ U, Submodule.span ℝ (Set.range (fun i => columns i q)) = nativeTargetValues S q) →
      (∀ (i : Fin d) (g : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) g →
        HasCompactSupport g → tsupport g ⊆ U →
        ∃ y ∈ core, (fun q => pack y q) =ᵐ[μ] (fun q => g q • columns i q)) →
      ∀ z : N, (∀ᵐ q ∂μ, z q ∈ nativeTargetValues S q) →
        (∀ y ∈ core, (∀ᵐ q ∂μ, q ∉ U → pack y q = 0) →
          (∫ q, inner ℝ (z q) (pack y q) ∂μ) = 0) →
        ∀ᵐ q ∂μ, q ∈ U → z q = 0


/-- A genuine L² representative for each cutoff product makes the scalar pairing
locally integrable and supplies its compactly supported tests. -/
private theorem column_pairing_zero_of_actual_probes
    {E H M V B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure M} {U : Set M} (hU : IsOpen U) (hσ : IsSigmaCompact U)
    (pack : B → Lp V 2 μ) (core : Set B) (v : M → V) (z : Lp V 2 μ)
    (hProbe : ∀ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) g →
      HasCompactSupport g → tsupport g ⊆ U →
      ∃ y ∈ core, (fun q => pack y q) =ᵐ[μ] fun q => g q • v q)
    (hZero : ∀ y ∈ core, (∀ᵐ q ∂μ, q ∉ U → pack y q = 0) →
      (∫ q, inner ℝ (z q) (pack y q) ∂μ) = 0) :
    ∀ᵐ q ∂μ, q ∈ U → inner ℝ (z q) (v q) = 0 := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hLocal : LocallyIntegrableOn (fun q => inner ℝ (z q) (v q)) U μ := by
    intro q hq
    have hPoint : ({q} : Set M) ⊆ U := singleton_subset_iff.mpr hq
    obtain ⟨A, hA, hqA, hAU, hACompact⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hU hPoint
    obtain ⟨W, hW, hqW, hWA, _⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hA hqA
    obtain ⟨g, hg, _, hSupport, hOne⟩ :=
      exists_contMDiff_support_eq_eq_one_iff (I := I) (n := (⊤ : ENat))
        hA isClosed_closure hWA
    have hTopSupport : tsupport g = closure A := by rw [tsupport, hSupport]
    have hCompact : HasCompactSupport g := by
      change IsCompact (tsupport g)
      rw [hTopSupport]
      exact hACompact
    have hIn : tsupport g ⊆ U := hTopSupport.symm ▸ hAU
    obtain ⟨y, _, hy⟩ := hProbe g hg hCompact hIn
    have hPair := L2.integrable_inner (𝕜 := ℝ) z (pack y)
    refine ⟨W, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hqW (by simp))), ?_⟩
    apply hPair.integrableOn.congr_fun_ae
    apply (ae_restrict_iff' hW.measurableSet).mpr
    filter_upwards [hy] with x hx hxW
    have hgx : g x = 1 := (hOne x).mp (subset_closure hxW)
    rw [hx, hgx, one_smul]
  apply IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero' I hU hσ hLocal
  intro g hg hCompact hSupport
  obtain ⟨y, hy, hPack⟩ := hProbe g hg hCompact hSupport
  have hOutside : ∀ᵐ q ∂μ, q ∉ U → pack y q = 0 := by
    filter_upwards [hPack] with q hq hNot
    have hgq : g q = 0 :=
      Function.notMem_support.mp (fun hn => hNot (hSupport (subset_tsupport g hn)))
    rw [hq, hgq, zero_smul]
  calc
    (∫ q, g q • inner ℝ (z q) (v q) ∂μ) =
        ∫ q, inner ℝ (z q) (pack y q) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hPack] with q hq
      simp only [hq, real_inner_smul_right, smul_eq_mul]
    _ = 0 := hZero y hy hOutside

/-- Actual compact core probes separate the original native L² restriction. -/
theorem the_original_asd_actual_compact_probes_separate_their_same_native_window :
    ExpectedOriginalASDActualCompactProbesSeparateTheirSameNativeWindow.{u} := by
  intro K disk ν omega S G P μ N B core
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro pack U hU hσ d columns hSpan hProbe z hz hZero
  have hEach (i : Fin d) : ∀ᵐ q ∂μ, q ∈ U → inner ℝ (z q) (columns i q) = 0 :=
    column_pairing_zero_of_actual_probes (𝓡 4) hU hσ
      pack core (columns i) z (hProbe i) hZero
  filter_upwards [ae_all_iff.mpr hEach, hz] with q hPair hNative hq
  let L : NativeTargetValue →L[ℝ] ℝ := innerSL ℝ (z q)
  have hSpanKer : Submodule.span ℝ (Set.range (fun i => columns i q)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hPair i hq
  have hzSpan : z q ∈ Submodule.span ℝ (Set.range (fun i => columns i q)) := by
    rw [hSpan q hq]
    exact hNative
  have hSelf : inner ℝ (z q) (z q) = 0 := hSpanKer hzSpan
  exact inner_self_eq_zero.mp hSelf

end KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactProbesSeparateTheirSameNativeWindow
