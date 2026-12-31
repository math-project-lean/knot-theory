import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsReadEveryLowerNativeJetCompactly

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalASDPhysicalCompactSetsReadEveryLowerNativeJetCompactly

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameLowerRowsOfOneSupportedHigherOutputAreCompact

universe u

/-- The neighborhoods on which individual rows have compact bounds may
depend on the row. Only their finite intersection is needed. -/
private theorem compact_rows
    {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ j, NormedAddCommGroup (Y j)]
    {U : Type*} [NormedAddCommGroup U]
    (f : U → PiLp 2 Y)
    (h : ∀ j, IsCompactOperator (fun z => (f z).ofLp j)) :
    IsCompactOperator f := by
  classical
  have hsets (j : ι) : ∃ K : Set (Y j), IsCompact K ∧
      ∀ᶠ z in 𝓝 (0 : U), (f z).ofLp j ∈ K :=
    h j
  choose K hK hnear using hsets
  let box : Set (∀ j, Y j) := Set.univ.pi K
  have hb : IsCompact box := isCompact_univ_pi hK
  let pack := (PiLp.homeomorph 2 Y).symm
  refine ⟨pack '' box, hb.image pack.continuous, ?_⟩
  have hall : ∀ᶠ z in 𝓝 (0 : U), ∀ j, (f z).ofLp j ∈ K j :=
    Filter.eventually_all.mpr hnear
  exact hall.mono fun z hz =>
    show f z ∈ pack '' box from ⟨(f z).ofLp, fun j _ => hz j, rfl⟩

theorem the_same_lower_rows_of_one_supported_higher_output_are_compact :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
  ∀ (m : ℕ) (X : (k : ℕ) → Submodule ℝ (ASDLinearization.SourceSpace S.measure k)),
    (∀ k, (X k : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k) →
    ∀ (Q : Set (Completion.Ambient disk)), IsCompact Q →
    let V : Set P := (fun q : P => q.val) ⁻¹' Q
    ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] (D : Set U),
      Dense D →
      ∀ (B : U →L[ℝ] X m) (C : U →L[ℝ] X (m+1)),
        (∀ z ∈ D, ∀ j : Fin (m+1),
          let i : Fin (m+1+1) := j.castSucc
          (fun q : P => (B z).val.ofLp j q) =ᵐ[S.measure]
            V.indicator (fun q : P => (C z).val.ofLp i q)) →
        IsCompactOperator (B : U → X m) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro hGeom m X hX Q hQ V U _ _ D hd B C hread
  let F (j : Fin (m+1)) :=
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val
  let Y (j : Fin (m+1)) : Type := Lp (F j) 2 S.measure
  have hclosed : IsClosed (X m : Set (ASDLinearization.SourceSpace S.measure m)) := by
    rw [hX m]
    exact isClosed_closure
  let f : U → PiLp 2 Y := fun z => (B z).val
  have hf : Continuous f := continuous_subtype_val.comp B.continuous
  have hc : IsCompactOperator f := by
    refine compact_rows (Y := Y) f ?_
    intro j
    obtain ⟨Jc, _, hcompact, hvalue⟩ :=
      the_original_asd_physical_compact_sets_read_every_lower_native_jet_compactly
        S hGeom (m+1) (X (m+1)) (hX (m+1)) Q hQ j
    let R : U →L[ℝ] Y j := Jc.comp C
    have hmatch (z : U) (hz : z ∈ D) : (f z).ofLp j = R z := by
      have hcut : (fun q : P => Jc (C z) q) =ᵐ[S.measure]
          V.indicator (fun q : P => (C z).val.ofLp j.castSucc q) :=
        hvalue (C z)
      exact Lp.ext ((hread z hz j).trans hcut.symm)
    have hleft : Continuous (fun z => (f z).ofLp j) :=
      (PiLp.continuous_apply 2 Y j).comp hf
    have heq : (fun z => (f z).ofLp j) = (R : U → Y j) :=
      hd.denseRange_val.equalizer hleft R.continuous
        (funext fun z => hmatch z.val z.property)
    rw [heq]
    exact hcompact.comp_clm C
  have hsource : IsCompactOperator
      (fun z : U => ((B z).val : ASDLinearization.SourceSpace S.measure m)) := hc
  exact hsource.codRestrict (V := X m) (fun z => (B z).property) hclosed

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
  ∀ (m : ℕ) (X : (k : ℕ) → Submodule ℝ (ASDLinearization.SourceSpace S.measure k)),
    (∀ k, (X k : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k) →
    ∀ (Q : Set (Completion.Ambient disk)), IsCompact Q →
    let V : Set P := (fun q : P => q.val) ⁻¹' Q
    ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] (D : Set U),
      Dense D →
      ∀ (B : U →L[ℝ] X m) (C : U →L[ℝ] X (m+1)),
        (∀ z ∈ D, ∀ j : Fin (m+1),
          let i : Fin (m+1+1) := j.castSucc
          (fun q : P => (B z).val.ofLp j q) =ᵐ[S.measure]
            V.indicator (fun q : P => (C z).val.ofLp i q)) →
        IsCompactOperator (B : U → X m) := the_same_lower_rows_of_one_supported_higher_output_are_compact.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameLowerRowsOfOneSupportedHigherOutputAreCompact
