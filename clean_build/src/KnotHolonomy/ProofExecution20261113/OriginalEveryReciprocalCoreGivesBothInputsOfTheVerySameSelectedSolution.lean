import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedSolutionAndItsHigherInputReadOnePhysicalTensor
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Topology ContDiff Manifold BigOperators Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalTheSelectedSolutionAndItsHigherInputReadOnePhysicalTensor

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryReciprocalCoreGivesBothInputsOfTheVerySameSelectedSolution

universe u

/-- Dropping jet slots preserves the actual representative, including at order zero. -/
private theorem restrict_original_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (l : ℕ)
    (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 l) :
    ∃ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (l - 1),
      a.val.val = c.val.val := by
  refine ⟨⟨⟨c.val.val, c.val.property.1, ?_⟩, c.property⟩, rfl⟩
  intro i
  let j : Fin (l + 1) := ⟨i.val, by omega⟩
  exact c.val.property.2 j

set_option linter.style.haveILetI false in
/-- First multiply the original core, then identify its representative pointwise.
The normalized estimates apply to the jets of the product itself. -/
private theorem recover_physical_core_and_normalized_jets :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference;
  let D := S.nativeAdjoint;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1) →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows.NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ T : ASDAdjoint.CovariantTensor E 1,
      ∀ (l : ℕ)
        (b : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 l),
        b.val.val = (fun q => (S.weight q)⁻¹ • T q) →
        (∀ q : P, S.weight q • b.val.val q = T q) ∧
        (∀ i : Fin (l + 1), MemLp (fun q => (S.weight q)⁻¹ •
            CovariantSobolev.weightedJet ad g D.val ASDDomains.coefficientBasis
              (fun _ => 1) T i.val q) 2 S.measure) ∧
        ∃ a : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 (l - 1),
          a.val.val = T := by
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro hGeom isR hReg endRegion hOpen hRegion TY hTY IY targetFrame hRead T l b hb
  obtain ⟨c, hc, hNorm⟩ :=
    same_regular_weight_multiplies_every_original_rank_one_core
      S hGeom isR hReg endRegion hOpen hRegion TY hTY IY targetFrame hRead l b
  obtain ⟨_, hPositive, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hReg endRegion hOpen hRegion
  have hProduct (q : P) : S.weight q • b.val.val q = T q := by
    rw [hb]
    change S.weight q • ((S.weight q)⁻¹ • T q) = T q
    apply ContinuousMultilinearMap.ext
    intro v
    exact smul_inv_smul₀ (ne_of_gt (hPositive q)) (T q v)
  have hPhysical : c.val.val = T := hc.trans (funext hProduct)
  obtain ⟨a, ha⟩ := restrict_original_core S l c
  refine ⟨hProduct, ?_, a, ha.trans hPhysical⟩
  rw [hPhysical] at hNorm
  exact hNorm

set_option linter.style.haveILetI false in
/-- The original solution and the weighted input read the same tensor.
Its lower core uses precisely the slots retained from the multiplied core. -/
theorem every_reciprocal_core_gives_both_inputs_of_the_very_same_selected_solution :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference;
  let D := S.nativeAdjoint;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let ad := ASDAdjoint.AdjointModel;
  ∀ (j : ASDAdjoint.CovariantTensor E 0)
    (γ : ∀ q : P, Tan q [⋀^Fin 2]→L[ℝ] ℝ),
    let F : ASDClosedGraph.TwoForm E := fun q => (γ q).smulRight (j q 0);
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ∀ (α : ∀ q : P, Tan q →L[ℝ] ℝ) (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ad T →
      (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
      (∀ q : P,
        let Z := CovariantSobolev.jetAt ad g D.val T 1 q;
        ∃ a : Tan q [⋀^Fin 2]→L[ℝ] ℝ,
          a + ASDGeometry.hodgeAt G g q a = 0 ∧
          ∀ u v : Tan q,
            Z ![u,v] - Z ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
      S.GeometryConditions →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1) →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows.NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
      ∀ (l : ℕ)
        (b : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 l),
        b.val.val = (fun q => (S.weight q)⁻¹ • T q) →
        ∀ z : ASDDomains.Sobolev E J S.atlas g S.measure A.val.val D 1 l,
          z.val = ASDDomains.jetMap E J S.atlas g S.measure A.val.val D 1 l b →
          (∀ i : Fin (l + 1), MemLp (fun q => (S.weight q)⁻¹ •
            CovariantSobolev.weightedJet ad g D.val ASDDomains.coefficientBasis
              (fun _ => 1) T i.val q) 2 S.measure) ∧
          ∃ X : ASDClosedGraph.OriginalSolution E J S.atlas g S.measure A D l,
            ASDDomains.PhysicalRealization E J S.atlas g S.measure A.val.val D
              1 (l - 1) (fun _ => 1) X.val T ∧
            ASDDomains.PhysicalRealization E J S.atlas g S.measure A.val.val D
              1 l S.weight z T ∧
            ∃ a : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 (l - 1),
              a.val.val = T ∧
              X.val = ASDDomains.ofCore E J S.atlas g S.measure A.val.val D 1 (l - 1) a := by
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro j γ hF α T hT haxis hcurl hGeom isR hReg endRegion hOpen hRegion
    TY hTY IY targetFrame hRead l b hb z hz
  obtain ⟨hProduct, hNorm, a, ha⟩ :=
    recover_physical_core_and_normalized_jets
      S hGeom isR hReg endRegion hOpen hRegion TY hTY IY targetFrame hRead T l b hb
  obtain ⟨X, hX, hLow, hHigh⟩ :=
    the_selected_solution_and_its_higher_input_read_one_physical_tensor
      S j γ hF α T hT haxis hcurl l a b ha hProduct z hz
  exact ⟨hNorm, X, hLow, hHigh, a, ha, hX⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference;
  let D := S.nativeAdjoint;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let ad := ASDAdjoint.AdjointModel;
  ∀ (j : ASDAdjoint.CovariantTensor E 0)
    (γ : ∀ q : P, Tan q [⋀^Fin 2]→L[ℝ] ℝ),
    let F : ASDClosedGraph.TwoForm E := fun q => (γ q).smulRight (j q 0);
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ∀ (α : ∀ q : P, Tan q →L[ℝ] ℝ) (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ad T →
      (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
      (∀ q : P,
        let Z := CovariantSobolev.jetAt ad g D.val T 1 q;
        ∃ a : Tan q [⋀^Fin 2]→L[ℝ] ℝ,
          a + ASDGeometry.hodgeAt G g q a = 0 ∧
          ∀ u v : Tan q,
            Z ![u,v] - Z ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
      S.GeometryConditions →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1) →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows.NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
      ∀ (l : ℕ)
        (b : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 l),
        b.val.val = (fun q => (S.weight q)⁻¹ • T q) →
        ∀ z : ASDDomains.Sobolev E J S.atlas g S.measure A.val.val D 1 l,
          z.val = ASDDomains.jetMap E J S.atlas g S.measure A.val.val D 1 l b →
          (∀ i : Fin (l + 1), MemLp (fun q => (S.weight q)⁻¹ •
            CovariantSobolev.weightedJet ad g D.val ASDDomains.coefficientBasis
              (fun _ => 1) T i.val q) 2 S.measure) ∧
          ∃ X : ASDClosedGraph.OriginalSolution E J S.atlas g S.measure A D l,
            ASDDomains.PhysicalRealization E J S.atlas g S.measure A.val.val D
              1 (l - 1) (fun _ => 1) X.val T ∧
            ASDDomains.PhysicalRealization E J S.atlas g S.measure A.val.val D
              1 l S.weight z T ∧
            ∃ a : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 (l - 1),
              a.val.val = T ∧
              X.val = ASDDomains.ofCore E J S.atlas g S.measure A.val.val D 1 (l - 1) a := every_reciprocal_core_gives_both_inputs_of_the_very_same_selected_solution.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryReciprocalCoreGivesBothInputsOfTheVerySameSelectedSolution
