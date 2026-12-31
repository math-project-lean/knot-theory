import KnotHolonomy.ProofExecution20261113.OriginalScalarLowGraphHasBothActualCompactBodySlots
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsReadEveryLowerNativeJetCompactly

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualLowerScalarJetReadsCompactlyOnTheSameBody

universe u


open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalScalarLowGraphHasBothActualCompactBodySlots
open OriginalASDActualNativeReferenceGradientAndCodifferential
open OriginalASDPhysicalCompactSetsReadEveryLowerNativeJetCompactly

private abbrev Index (p j : ℕ) :=
  CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) p j

private abbrev Value (p j : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j

private theorem rankStep (j : ℕ) :
    CovariantSobolev.tensorRank 0 (j+1) = CovariantSobolev.tensorRank 1 j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun n : ℕ => n+1) ih

/-- Reverse the relabeling of the first derivative, leaving the coefficient unchanged. -/
private def undoIndex (j : ℕ) (a : Index 0 (j+1)) : Index 1 j :=
  (fun z => a.1 (Fin.cast (rankStep j).symm z), a.2)

private def undoGradient (j : ℕ) : Value 1 j →L[ℝ] Value 0 (j+1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Index 0 (j+1) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a : Index 0 (j+1) =>
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Index 1 j => ℝ) (undoIndex j a))

private theorem undoGradient_read (j : ℕ) (v : Value 1 j) (w : Value 0 (j+1))
    (h : ∀ a : Index 1 j, v a = w ((fun z => a.1 (Fin.cast (rankStep j) z)), a.2)) :
    undoGradient j v = w := by
  apply PiLp.ext
  intro a
  have hi : ((fun z => (undoIndex j a).1 (Fin.cast (rankStep j) z)),
      (undoIndex j a).2) = a := by
    refine Prod.ext ?_ rfl
    funext z
    have hz : Fin.cast (rankStep j).symm (Fin.cast (rankStep j) z) = z := Fin.ext rfl
    exact congrArg a.1 hz
  exact (h (undoIndex j a)).trans (congrArg (fun b : Index 0 (j+1) => w b) hi)

private theorem transportCut {P : Type} [MeasurableSpace P] (μ : Measure P)
    (V : Set P) (j : ℕ) (y : Lp (Value 1 j) 2 μ)
    (v : P → Value 1 j) (w : P → Value 0 (j+1))
    (hy : (fun q => y q) =ᵐ[μ] V.indicator v)
    (hv : ∀ᵐ q ∂μ, ∀ a : Index 1 j,
      v q a = w q ((fun z => a.1 (Fin.cast (rankStep j) z)), a.2)) :
    (fun q => ((undoGradient j).compLpL 2 μ y) q) =ᵐ[μ] V.indicator w := by
  filter_upwards [(undoGradient j).coeFn_compLpL y, hy, hv] with q hq hcut hslot
  change y q = V.indicator v q at hcut
  change ((undoGradient j).compLpL 2 μ y) q = undoGradient j (y q) at hq
  rw [hq, hcut]
  by_cases hqV : q ∈ V
  · rw [Set.indicator_of_mem hqV, Set.indicator_of_mem hqV]
    exact undoGradient_read j (v q) (w q) hslot
  · rw [Set.indicator_of_notMem hqV, Set.indicator_of_notMem hqV, map_zero]

private def lowIndex (m : ℕ) (hm : 4 ≤ m) (j : Fin (2+1)) : Fin (m+1+1) :=
  ⟨j.val, by omega⟩

private def lowProjection {P : Type} [MeasurableSpace P] (μ : Measure P)
    (m : ℕ) (hm : 4 ≤ m) :
    CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 (m+1) →L[ℝ]
      CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 2 :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun i : Fin (2+1) => Lp (Value 0 i.val) 2 μ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin (2+1) =>
        PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin (m+1+1) => Lp (Value 0 j.val) 2 μ) (lowIndex m hm i))

theorem every_actual_lower_scalar_jet_reads_compactly_on_the_same_body :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  let μ := S.measure;
  let m := S.order;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let JC := fun j : ℕ =>
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j;
  ∀ A : Set (Completion.Ambient disk), IsCompact A →
  let V := (fun p : P => p.val) ⁻¹' A;
  ∃ Jc : (j : Fin (m+1)) → X 0 (m+1) →L[ℝ] Lp (JC j.val) 2 μ,
    (∀ j, IsCompactOperator (Jc j)) ∧
    ∀ (j : Fin (m+1)) (x : X 0 (m+1)), (fun p => Jc j x p) =ᵐ[μ]
      V.indicator (fun p => x.val.ofLp ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩ p) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hS μ m X JC A hA V

  have hm : 4 ≤ m := hS.order_admissible
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let Core (k : ℕ) := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k
  let jet (k : ℕ) (a : Core k) := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  have hClosure (k : ℕ) : (X 0 k : Set (ASDDomains.JetSpace μ 0 k)) =
      closure (range (jet k)) := hX 0 k
  let T : ASDDomains.JetSpace μ 0 (m+1) →L[ℝ] ASDDomains.JetSpace μ 0 2 :=
    lowProjection μ m hm
  -- Keep the tensor, its smoothness, and its actual orbifold extension.
  have hCore (a : Core (m+1)) : ∃ b : Core 2, T (jet (m+1) a) = jet 2 b := by
    let b : Core 2 := ⟨⟨a.val.val, a.val.property.1,
      fun j => a.val.property.2 (lowIndex m hm j)⟩, a.property⟩
    refine ⟨b, ?_⟩
    apply PiLp.ext
    intro i
    rfl
  have hMaps (x : X 0 (m+1)) : T x.val ∈ X 0 2 := by
    have hx : x.val ∈ closure (range (jet (m+1))) := by
      rw [← hClosure]
      exact x.property
    have hsub : range (jet (m+1)) ⊆ T ⁻¹' closure (range (jet 2)) := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hCore a
      exact subset_closure (show T (jet (m+1) a) ∈ range (jet 2) from ⟨b, hb.symm⟩)
    change T x.val ∈ (X 0 2 : Set (ASDDomains.JetSpace μ 0 2))
    rw [hClosure]
    exact closure_minimal hsub (isClosed_closure.preimage T.continuous) hx
  let R : X 0 (m+1) →L[ℝ] X 0 2 :=
    (T.domRestrict (X 0 (m+1))).codRestrict (X 0 2) hMaps
  obtain ⟨L, hL, hLread⟩ :=
    both_lower_scalar_slots_restrict_compactly_to_every_actual_ambient_compact
      S hS (X 0 2) (hX 0 2) A hA
  obtain ⟨D, _, _, _, _, _, hDread, _, _⟩ :=
    the_same_original_reference_first_derivatives_extend_and_compose_on_the_high_native_domain
      S hS X hX
  let slot (j : Fin (m+1)) : Fin (m+1+1) :=
    ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩
  have hSource : (X 1 m : Set (ASDLinearization.SourceSpace μ m)) =
      ASDLinearization.SourceSet E J S.atlas g μ S.reference Dref m := hX 1 m
  have hEach (j : Fin (m+1)) :
      ∃ B : X 0 (m+1) →L[ℝ] Lp (JC j.val) 2 μ, IsCompactOperator B ∧
        ∀ x : X 0 (m+1), (fun p => B x p) =ᵐ[μ]
          V.indicator (fun p => x.val.ofLp (slot j) p) := by
    cases j using Fin.cases
    · refine ⟨(L 0).comp R, (hL 0).comp_clm R, ?_⟩
      intro x
      exact hLread 0 (R x)
    · rename_i i
      obtain ⟨C, _, hC, hCread⟩ :=
        the_original_asd_physical_compact_sets_read_every_lower_native_jet_compactly
          S hS m (X 1 m) hSource A hA i
      let Q := (undoGradient i.val).compLpL 2 μ
      refine ⟨Q.comp (C.comp (D 0 m)), (hC.comp_clm (D 0 m)).clm_comp Q, ?_⟩
      intro x
      let t : Fin (m+1) := ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
      exact transportCut μ V i.val (C (D 0 m x))
        (fun p => (D 0 m x).val.ofLp t p)
        (fun p => x.val.ofLp (slot i.succ) p)
        (hCread (D 0 m x)) (hDread 0 m x t)
  choose Jc hCompact hRead using hEach
  exact ⟨Jc, hCompact, hRead⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  let μ := S.measure;
  let m := S.order;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let JC := fun j : ℕ =>
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j;
  ∀ A : Set (Completion.Ambient disk), IsCompact A →
  let V := (fun p : P => p.val) ⁻¹' A;
  ∃ Jc : (j : Fin (m+1)) → X 0 (m+1) →L[ℝ] Lp (JC j.val) 2 μ,
    (∀ j, IsCompactOperator (Jc j)) ∧
    ∀ (j : Fin (m+1)) (x : X 0 (m+1)), (fun p => Jc j x p) =ᵐ[μ]
      V.indicator (fun p => x.val.ofLp ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩ p) := every_actual_lower_scalar_jet_reads_compactly_on_the_same_body.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualLowerScalarJetReadsCompactlyOnTheSameBody
