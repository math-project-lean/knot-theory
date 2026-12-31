import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAxisWeakAdjointJetsHaveTheirActualOrbifoldCore
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000000


open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal

open Bundle Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

open scoped InnerProductSpace
open KnotHolonomy.Family
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
open OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex
open OriginalASDActualRegularEndWeightExists

open private weighted_jet_is_smooth_tensor_readout native_weighted_tensor_aestronglyMeasurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactAxisWeakAdjointJetsHaveTheirActualOrbifoldCore
open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheHighReferenceSuppliesTheLowOrbitIndexThreshold

universe u

private def MainEvidence {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) : Prop :=
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
  let OldCore := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint;
  let old := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint;
  (∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ j : ℕ, AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure) ∧
  ∀ (p k : ℕ),
    (∀ a b : OldCore p k, ∃ t : OldCore p k,
      t.val.val = a.val.val + b.val.val ∧ old p k t = old p k a + old p k b) ∧
    ∀ (c : ℝ) (a : OldCore p k), ∃ t : OldCore p k,
      t.val.val = c • a.val.val ∧ old p k t = c • old p k a

private def HighReferenceOne {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) : Prop :=
  MainEvidence S →
  let old := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint;
  let OX := ASDLinearization.SourceSpace S.measure S.order;
  let OY := ASDLinearization.TargetSpace S.measure S.order;
  ∀ (P : Submodule ℝ OX) (Q : Submodule ℝ OY),
    (P : Set OX) = closure (Set.range (old 1 S.order)) →
    (Q : Set OY) = closure (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order) →
    ∃ D : P →L[ℝ] Q, ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order S.weight 0 P Q D ∧ D.IsFredholm ∧ D.index = 1

section
variable {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega)

private theorem main_evidence (h : ActualSourceFrameReads S) : MainEvidence S := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  constructor
  · intro p T hT j
    rw [weighted_jet_is_smooth_tensor_readout S T hT j]
    exact native_weighted_tensor_aestronglyMeasurable S
      (fun a => (h a).1) (fun a => (h a).2.2.2) _
      (AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j)
  intro p k
  constructor
  · intro a b
    exact ⟨core_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a b,
      rfl,jetMap_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a b⟩
  · intro c a
    exact ⟨core_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k c a,
      rfl,jetMap_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k c a⟩

/-- The zero background is only a configuration. No ASD equation is asserted for it. -/
private theorem one_configuration (hS : S.GeometryConditions) (h : ActualSourceFrameReads S)
    (hhigh : HighReferenceOne S) : ∃ u : S.Configuration, S.IndexRelation u 1 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨SX,TY,hX,hY,_⟩ :=
    the_same_asd_closed_carriers_supply_their_fredholm_source_coordinates S hS
  obtain ⟨L,hL,hf,hi⟩ := hhigh (main_evidence S h)
    (SX S.order) (TY S.order) (hX S.order) (hY S.order)
  let j := S.order - 1
  have hz : (0 : ASDLinearization.SourceSpace S.measure j) ∈
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint j := by
    rw [← hX j]
    exact (SX j).zero_mem
  let u : S.Configuration := ⟨0,hz⟩
  have he : ⇑(u.val 0) =ᵐ[S.measure] 0 :=
    Lp.coeFn_zero (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0) 2 S.measure
  have hu : ASDLinearization.RepresentsBackground S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u 0 := by
    change ∀ᵐ q ∂S.measure, CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (0 : ASDAdjoint.CovariantTensor S.bundle 1) q = (1 : ℝ) • u.val 0 q
    filter_upwards [he] with q hq
    rw [hq, Pi.zero_apply, smul_zero]
    apply WithLp.ofLp_injective 2
    funext i
    simp [CovariantWeakSobolev.weightedTensor, CovariantSobolev.metricFiberCoefficient]
  have hidx := (the_original_asd_background_has_its_unique_actual_closed_graph_index S u).2.2.2
    0 (SX S.order) (TY S.order) L hu hL hf
  exact ⟨u, (hidx.2 1).2 hi.symm⟩

end

theorem same_raw_one_threshold :
∀ (_I : EndpointIndexContracts.Task0306.Input),
  let NoUnitCut {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) : Prop :=
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let V₂ := EuclideanSpace ℝ (Fin 6);
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
    (¬ ∃ (Γ : ℕ → F)
      (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
      (h : P → V₂)
      (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
      (u : ℕ → P → V₂)
      (D : ℕ → P → ℝ),
      (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
      (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
        (ASDGeometry.uniformizingSource G n (S.atlas.charts s).chart)) ∧
      (∀ m s, let C := (S.atlas.charts s).chart
        ∀ y : ASDAdjoint.OffAxisSource n C, ∀ v : Fin 2 → Model 4,
          liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint n C y)
            (fun j => ASDAdjoint.coverTangent n C y (v j))) ∧
      (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        7 / 4 < p.2.val → ∀ q : P,
          q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
      (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        7 / 4 < p.2.val →
        let C := (S.atlas.charts s).chart
        ∀ z ∈ ASDGeometry.uniformizingSource G n C,
          ASDGeometry.uniformizingMap G n C z = ASDGeometry.openEndMap (d := disk) side p →
            liftΓ m s z = 0) ∧
      (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
      (∀ m, MemLp (u m) 2 μ) ∧
      MemLp h 2 μ ∧
      Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂μ)
        atTop (𝓝 1) ∧
      (∀ m, ∀ᵐ q ∂μ,
        let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
        let c := chartAt (Model 4) q
        let t := extChartAt (𝓡 4) q
        let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
          fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
        let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
          fun y => (α (t.symm y)).compContinuousLinearMap (L y)
        let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
        ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
        let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
        let z := c q
        let V := EuclideanSpace ℝ (Fin 3)
        let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
          WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
        (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
          (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
          (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧
        ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
        let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
        a₀ =ᶠ[𝓝 z] a ∧
        l z = d ∧
        fderiv ℝ l z (f 0) = -(σ * ρ) ∧
        (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
        (∀ i : Fin 3,
          ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
            extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
        σ ^ 2 = 1 ∧
        u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
        2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
        (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
          (A : V) (W : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
        u m q = six A A ∧
        2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
      (∀ m, Integrable (D m) μ) ∧
      Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0));
  let BothCharges {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) : Prop :=
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∃ F : ASDClosedGraph.TwoForm S.bundle,
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
      (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
        = 4 * (positiveDoublePointCount disk : ℝ) * omega^2 ∧
      ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S F Ω →
        fullSurfaceMonopoleIntegral S.completion Ω =
          -8 * (positiveDoublePointCount disk : ℝ) * omega;
  let HighRead {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) : Prop :=
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let OldCore := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint;
    let old := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint;
    let CoreRead : Prop :=
      (∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ∀ j : ℕ, AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure) ∧
      ∀ (p k : ℕ),
        (∀ a b : OldCore p k, ∃ t : OldCore p k,
          t.val.val = a.val.val + b.val.val ∧ old p k t = old p k a + old p k b) ∧
        ∀ (c : ℝ) (a : OldCore p k), ∃ t : OldCore p k,
          t.val.val = c • a.val.val ∧ old p k t = c • old p k a;
    CoreRead →
    let OX := ASDLinearization.SourceSpace S.measure S.order;
    let OY := ASDLinearization.TargetSpace S.measure S.order;
    ∀ (P : Submodule ℝ OX) (Q : Submodule ℝ OY),
      (P : Set OX) = closure (Set.range (old 1 S.order)) →
      (Q : Set OY) = closure (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order) →
      ∃ D : P →L[ℝ] Q, ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order S.weight 0 P Q D ∧ D.IsFredholm ∧ D.index = 1;
  let DiskGate : Prop :=
    EndpointIndexContracts.Task0306.Input →
    ∀ (x : TargetSpectralPoint) (n : ℕ), 3 ≤ n → 0 < n →
      (∃ ell : ℕ, (n : ℝ) * (x.omega : ℝ) = (ell : ℝ)) →
      ∀ (d : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative x.m))
        (S : ASDSetup.Raw.{u} d n (x.omega : ℝ)),
        S.GeometryConditions →
        ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
        ReductionEndCondition S.bundle S.normalReduction →
        ∀ (ρ₀ : Bool → ℝ) (φ₀ : ASDGeometry.Complement S.completion → ℝ),
          KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
            (withWeight S ρ₀ φ₀) (fun _ => True) →
          NoUnitCut S ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ),
              (∀ side : Bool, 0 < δ side ∧ δ side < ε) →
              KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                (withWeight S δ φ) (fun _ => True) →
              BothCharges S → HighRead (withWeight S δ φ);
  DiskGate →
  ∀ (x : TargetSpectralPoint) (d₀ : ℕ), d₀ = 4 ∨ d₀ = 5 →
    ((21 * x.m * d₀ : ℕ) : ℝ) * (x.omega : ℝ) = ((2 * d₀ : ℕ) : ℝ) →
  ∀ (disk : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative x.m))
    (T : ASDSetup.Raw.{u} disk (21*x.m*d₀) (x.omega : ℝ)),
    ASDNormalConventions.PositiveNormalConvention T →
    AbelianBoundary T → ReductionEndCondition T.bundle T.normalReduction →
    let S₀ := {T with order := 4};
    S₀.GeometryConditions → ActualSourceFrameReads S₀ →
    NoUnitCut S₀ ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (l : ℝ) (φ : ASDGeometry.Complement S₀.completion → ℝ),
      0 < l → l < ε →
      let W := withWeight S₀ (fun _ => l) φ;
      W.GeometryConditions →
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        W (fun _ => True) →
      BothCharges T → ∃ u : W.Configuration, W.IndexRelation u 1 := by
  intro I NoUnitCut BothCharges HighRead DiskGate gate x d₀ hd₀ hc disk T hT hAb hR
    S₀ hS hF
  have h₃ : 3 ≤ 21 * x.m * d₀ := by
    have hm := x.hm
    rcases hd₀ with rfl | rfl <;> omega
  have hpos : 0 < 21 * x.m * d₀ := lt_of_lt_of_le (by decide : 0 < 3) h₃
  obtain ⟨φ₀,hW₀,_⟩ :=
    the_same_original_raw_admits_positive_regular_weights_at_both_ends
      S₀ hpos hS (fun _ => True) (fun _ => 1) (fun _ _ => zero_lt_one)
  obtain ⟨hno,ε,hε,hi⟩ :=
    gate I x _ h₃ hpos ⟨2*d₀,hc⟩ disk S₀ hS hT hAb hR (fun _ => 1) φ₀ hW₀
  refine ⟨hno,ε,hε,?_⟩
  intro l φ hl he W hG hW hcharge
  exact one_configuration W hG hF
    (hi (fun _ => l) φ (fun _ => ⟨hl,he⟩) hW hcharge)

private theorem checkedExpected :
  ∀ (_I : EndpointIndexContracts.Task0306.Input),
  let NoUnitCut {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) : Prop :=
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let V₂ := EuclideanSpace ℝ (Fin 6);
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
    (¬ ∃ (Γ : ℕ → F)
      (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
      (h : P → V₂)
      (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
      (u : ℕ → P → V₂)
      (D : ℕ → P → ℝ),
      (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
      (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
        (ASDGeometry.uniformizingSource G n (S.atlas.charts s).chart)) ∧
      (∀ m s, let C := (S.atlas.charts s).chart
        ∀ y : ASDAdjoint.OffAxisSource n C, ∀ v : Fin 2 → Model 4,
          liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint n C y)
            (fun j => ASDAdjoint.coverTangent n C y (v j))) ∧
      (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        7 / 4 < p.2.val → ∀ q : P,
          q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
      (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        7 / 4 < p.2.val →
        let C := (S.atlas.charts s).chart
        ∀ z ∈ ASDGeometry.uniformizingSource G n C,
          ASDGeometry.uniformizingMap G n C z = ASDGeometry.openEndMap (d := disk) side p →
            liftΓ m s z = 0) ∧
      (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
      (∀ m, MemLp (u m) 2 μ) ∧
      MemLp h 2 μ ∧
      Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂μ)
        atTop (𝓝 1) ∧
      (∀ m, ∀ᵐ q ∂μ,
        let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
        let c := chartAt (Model 4) q
        let t := extChartAt (𝓡 4) q
        let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
          fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
        let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
          fun y => (α (t.symm y)).compContinuousLinearMap (L y)
        let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
        ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
        let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
        let z := c q
        let V := EuclideanSpace ℝ (Fin 3)
        let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
          WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
        (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
          (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
          (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧
        ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
        let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
        a₀ =ᶠ[𝓝 z] a ∧
        l z = d ∧
        fderiv ℝ l z (f 0) = -(σ * ρ) ∧
        (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
        (∀ i : Fin 3,
          ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
            extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
        σ ^ 2 = 1 ∧
        u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
        2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
        (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
          (A : V) (W : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
        u m q = six A A ∧
        2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
      (∀ m, Integrable (D m) μ) ∧
      Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0));
  let BothCharges {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) : Prop :=
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∃ F : ASDClosedGraph.TwoForm S.bundle,
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
      (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
        = 4 * (positiveDoublePointCount disk : ℝ) * omega^2 ∧
      ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S F Ω →
        fullSurfaceMonopoleIntegral S.completion Ω =
          -8 * (positiveDoublePointCount disk : ℝ) * omega;
  let HighRead {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega) : Prop :=
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let OldCore := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint;
    let old := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint;
    let CoreRead : Prop :=
      (∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ∀ j : ℕ, AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure) ∧
      ∀ (p k : ℕ),
        (∀ a b : OldCore p k, ∃ t : OldCore p k,
          t.val.val = a.val.val + b.val.val ∧ old p k t = old p k a + old p k b) ∧
        ∀ (c : ℝ) (a : OldCore p k), ∃ t : OldCore p k,
          t.val.val = c • a.val.val ∧ old p k t = c • old p k a;
    CoreRead →
    let OX := ASDLinearization.SourceSpace S.measure S.order;
    let OY := ASDLinearization.TargetSpace S.measure S.order;
    ∀ (P : Submodule ℝ OX) (Q : Submodule ℝ OY),
      (P : Set OX) = closure (Set.range (old 1 S.order)) →
      (Q : Set OY) = closure (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order) →
      ∃ D : P →L[ℝ] Q, ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order S.weight 0 P Q D ∧ D.IsFredholm ∧ D.index = 1;
  let DiskGate : Prop :=
    EndpointIndexContracts.Task0306.Input →
    ∀ (x : TargetSpectralPoint) (n : ℕ), 3 ≤ n → 0 < n →
      (∃ ell : ℕ, (n : ℝ) * (x.omega : ℝ) = (ell : ℝ)) →
      ∀ (d : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative x.m))
        (S : ASDSetup.Raw.{u} d n (x.omega : ℝ)),
        S.GeometryConditions →
        ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
        ReductionEndCondition S.bundle S.normalReduction →
        ∀ (ρ₀ : Bool → ℝ) (φ₀ : ASDGeometry.Complement S.completion → ℝ),
          KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
            (withWeight S ρ₀ φ₀) (fun _ => True) →
          NoUnitCut S ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ),
              (∀ side : Bool, 0 < δ side ∧ δ side < ε) →
              KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                (withWeight S δ φ) (fun _ => True) →
              BothCharges S → HighRead (withWeight S δ φ);
  DiskGate →
  ∀ (x : TargetSpectralPoint) (d₀ : ℕ), d₀ = 4 ∨ d₀ = 5 →
    ((21 * x.m * d₀ : ℕ) : ℝ) * (x.omega : ℝ) = ((2 * d₀ : ℕ) : ℝ) →
  ∀ (disk : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative x.m))
    (T : ASDSetup.Raw.{u} disk (21*x.m*d₀) (x.omega : ℝ)),
    ASDNormalConventions.PositiveNormalConvention T →
    AbelianBoundary T → ReductionEndCondition T.bundle T.normalReduction →
    let S₀ := {T with order := 4};
    S₀.GeometryConditions → ActualSourceFrameReads S₀ →
    NoUnitCut S₀ ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (l : ℝ) (φ : ASDGeometry.Complement S₀.completion → ℝ),
      0 < l → l < ε →
      let W := withWeight S₀ (fun _ => l) φ;
      W.GeometryConditions →
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        W (fun _ => True) →
      BothCharges T → ∃ u : W.Configuration, W.IndexRelation u 1 := same_raw_one_threshold.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheHighReferenceSuppliesTheLowOrbitIndexThreshold
