import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDHighTargetIsDeterminedByItsActualZeroRows
universe u

def ExpectedWholeB2274 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let V₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let V₂ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  let Low := WithLp 2 (Lp V₀ 2 μ × Lp V₂ 2 μ);
  S.GeometryConditions →
  ∀ (m : ℕ),
    let X := ASDLinearization.SourceSpace μ m;
    let Y := ASDLinearization.TargetSpace μ m;
    let Core := ASDLinearization.InputCore E J S.atlas g μ A D m;
    let jet := ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 m;
    ∀ (SX : Submodule ℝ X) (TY : Submodule ℝ Y),
      (SX : Set X) = ASDLinearization.SourceSet E J S.atlas g μ A D m →
      (TY : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ A D m →
      ∃ read : TY →L[ℝ] Low,
        (∀ y : TY, read y = WithLp.toLp 2
          ((WithLp.ofLp (y : Y)).1 0, (WithLp.ofLp (y : Y)).2 0)) ∧
        Function.Injective read ∧
        ∀ (C₁ C₂ : SX →L[ℝ] TY),
          (∀ (v : Core) (x : SX), x.val = jet v →
            (fun q : P => WithLp.toLp 2
              ((WithLp.ofLp (read (C₁ x))).1 q, (WithLp.ofLp (read (C₁ x))).2 q)) =ᵐ[μ]
            fun q => WithLp.toLp 2
              ((WithLp.ofLp (read (C₂ x))).1 q, (WithLp.ofLp (read (C₂ x))).2 q)) →
          C₁ = C₂

open private dense_core_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

set_option linter.style.haveILetI false in
/-- The original zero slots determine the whole original target, and equality
on the actual source core determines a continuous map into that target. -/
theorem the_original_asd_high_target_is_determined_by_its_actual_zero_rows :
    ExpectedWholeB2274.{u} := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ V₀ V₂ Low hGeom m X Y Core jet SX TY hSX hTY
  let slot (p : ℕ) (i : Fin (m-1+1)) : Type :=
    Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p i.val) 2 μ
  let row₀ : TY →L[ℝ] Lp V₀ 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (slot 0) 0).comp
      ((actualOriginalTargetScalarJetProjection S m).comp TY.subtypeL)
  let row₂ : TY →L[ℝ] Lp V₂ 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (slot 2) 0).comp
      ((actualOriginalTargetTwoFormJetProjection S m).comp TY.subtypeL)
  let pack := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp V₀ 2 μ) (Lp V₂ 2 μ)).symm
  let read : TY →L[ℝ] Low := pack.toContinuousLinearMap.comp (row₀.prod row₂)
  have hRead (y : TY) :
      read y = WithLp.toLp 2
        ((WithLp.ofLp (y : Y)).1 0, (WithLp.ofLp (y : Y)).2 0) := rfl
  have hTarget (y : TY) :
      (y : Y) ∈ ASDLinearization.TargetSet E J S.atlas g μ A D m := hTY ▸ y.property
  let scalar (y : TY) : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 0 (m-1) :=
    ⟨(WithLp.ofLp (y : Y)).1,
      actual_original_target_scalar_jet_mem_sobolev_set S m (y : Y) (hTarget y)⟩
  let two (y : TY) : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 2 (m-1) :=
    ⟨(WithLp.ofLp (y : Y)).2,
      actual_original_target_two_form_jet_mem_sobolev_set S m (y : Y) (hTarget y)⟩
  have hFaith₀ : Function.Injective (ASDDomains.zeroJet E J S.atlas g μ A.val.val D 0 (m-1)) :=
    AdjointZeroJetFaithfulness.zeroJetFaithfulGoal E J S.atlas g μ A.val.val D 0 (m-1) hGeom.volume
  have hFaith₂ : Function.Injective (ASDDomains.zeroJet E J S.atlas g μ A.val.val D 2 (m-1)) :=
    AdjointZeroJetFaithfulness.zeroJetFaithfulGoal E J S.atlas g μ A.val.val D 2 (m-1) hGeom.volume
  have hInjective : Function.Injective read := by
    intro a b h
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · have hz : ASDDomains.zeroJet E J S.atlas g μ A.val.val D 0 (m-1) (scalar a) =
          ASDDomains.zeroJet E J S.atlas g μ A.val.val D 0 (m-1) (scalar b) :=
        congrArg (fun z : Low => (WithLp.ofLp z).1) h
      exact congrArg Subtype.val (hFaith₀ hz)
    · have hz : ASDDomains.zeroJet E J S.atlas g μ A.val.val D 2 (m-1) (two a) =
          ASDDomains.zeroJet E J S.atlas g μ A.val.val D 2 (m-1) (two b) :=
        congrArg (fun z : Low => (WithLp.ofLp z).2) h
      exact congrArg Subtype.val (hFaith₂ hz)
  refine ⟨read, hRead, hInjective, ?_⟩
  intro C₁ C₂ hAgree
  have hCarrier : (SX : Set X) = closure (Set.range jet) := hSX
  let lift (v : Core) : SX := ⟨jet v, by
    change jet v ∈ (SX : Set X)
    rw [hCarrier]
    exact subset_closure (Set.mem_range_self v)⟩
  have hDense : DenseRange lift := dense_core_map jet SX hCarrier
  have hOnCore (v : Core) : C₁ (lift v) = C₂ (lift v) := by
    apply hInjective
    have h := hAgree v (lift v) rfl
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [h] with q hq
      exact congrArg (fun z : WithLp 2 (V₀ × V₂) => (WithLp.ofLp z).1) hq
    · apply Lp.ext
      filter_upwards [h] with q hq
      exact congrArg (fun z : WithLp 2 (V₀ × V₂) => (WithLp.ofLp z).2) hq
  apply ContinuousLinearMap.ext
  exact congrFun (hDense.equalizer C₁.continuous C₂.continuous (funext hOnCore))

end KnotHolonomy.ProofExecution20261113.OriginalASDHighTargetIsDeterminedByItsActualZeroRows
