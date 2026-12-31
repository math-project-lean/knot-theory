import KnotHolonomy.ProofExecution20261113.OriginalEveryActualLowerScalarJetReadsCompactlyOnTheSameBody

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAllLowerScalarSlotsAreSimultaneouslyCompactInTheGaugeDomain

universe u

open OriginalEveryActualLowerScalarJetReadsCompactlyOnTheSameBody

theorem all_lower_scalar_slots_are_simultaneously_compact_in_the_gauge_domain :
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
  ∃ R : X 0 (m+1) →L[ℝ] (∀ j : Fin (m+1), Lp (JC j.val) 2 μ),
    IsCompactOperator R ∧
    (∀ (j : Fin (m+1)) (x : X 0 (m+1)), (fun p => R x j p) =ᵐ[μ]
      V.indicator (fun p => x.val.ofLp ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩ p)) ∧
    ∀ u : Set (X 0 (m+1)), Bornology.IsBounded u → TotallyBounded (R '' u) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hS μ m X JC A hA V
  obtain ⟨Jc, hJc, hRead⟩ :=
    every_actual_lower_scalar_jet_reads_compactly_on_the_same_body S hS A hA
  let R : X 0 (m+1) →L[ℝ] (∀ j : Fin (m+1), Lp (JC j.val) 2 μ) :=
    ContinuousLinearMap.pi Jc
  have hBoxes (j : Fin (m+1)) :
      ∃ F : Set (Lp (JC j.val) 2 μ), IsCompact F ∧ Jc j '' Metric.closedBall 0 1 ⊆ F :=
    (hJc j).image_closedBall_subset_compact 1
  choose F hF hImage using hBoxes
  have hR : IsCompactOperator R := by
    apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact R).mpr
    refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ zero_lt_one,
      _, isCompact_univ_pi hF, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    intro j _
    exact hImage j ⟨x, hx, rfl⟩
  refine ⟨R, hR, hRead, ?_⟩
  intro u hu
  exact (hR.isCompact_closure_image_of_bounded hu).totallyBounded.subset subset_closure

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
  ∃ R : X 0 (m+1) →L[ℝ] (∀ j : Fin (m+1), Lp (JC j.val) 2 μ),
    IsCompactOperator R ∧
    (∀ (j : Fin (m+1)) (x : X 0 (m+1)), (fun p => R x j p) =ᵐ[μ]
      V.indicator (fun p => x.val.ofLp ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩ p)) ∧
    ∀ u : Set (X 0 (m+1)), Bornology.IsBounded u → TotallyBounded (R '' u) := all_lower_scalar_slots_are_simultaneously_compact_in_the_gauge_domain.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllLowerScalarSlotsAreSimultaneouslyCompactInTheGaugeDomain
