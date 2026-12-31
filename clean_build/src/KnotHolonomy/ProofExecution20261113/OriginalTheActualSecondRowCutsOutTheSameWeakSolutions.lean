import KnotHolonomy.ProofExecution20261113.OriginalTheSameGraphPairReadsTheHighPolynomialSecondComponent
import KnotHolonomy.ProofExecution20261113.OriginalActualTraceLimitsAndClosedSaturatedReturnsGiveBothCompactQuotients
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 156000
set_option synthInstance.maxHeartbeats 5900000
set_option synthInstance.maxSize 7800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Pointwise ENNReal NNReal InnerProductSpace Bundle Classical
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)

open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows

open OriginalASDMeasuredAffineCoreGraphUsesItsPublishedProjection

open Topology TopologicalSpace
open OriginalActualTraceLimitsAndClosedSaturatedReturnsGiveBothCompactQuotients
open OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient

open KnotHolonomy.ProofExecution20261113.OriginalTheSameGraphPairReadsTheHighPolynomialSecondComponent
open private a_pointwise_scalar_relation_on_the_literal_core_graph_survives_its_closure
  the_second_target_jet_vanishes_exactly_at_the_original_solution from KnotHolonomy.ProofExecution20261113.OriginalTheSameGraphPairReadsTheHighPolynomialSecondComponent

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondRowCutsOutTheSameWeakSolutions

universe u

/-- The input extracted from a convergent low orbit sequence is just a
Cauchy sequence upstairs. The high limit, its equation, the limit arrow
and the closed saturated return are all outputs. -/
private theorem cofinal_cauchy_representatives_of_the_same_high_equation_suffice_for_the_actual_compact_quotient.{v,w} :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    let X : Set S.Configuration := {x | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) x}
    (∀ x ∈ X, ∀ y, S.Equivalent x y → y ∈ X) →
    (∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
        ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
          StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
          (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) →
    ∀ {W : Type v} [MetricSpace W] [CompleteSpace W] {V : Type w}
      [TopologicalSpace V] [T1Space V] [Zero V],
    ∀ (incl : W → S.Configuration) (c : W → V),
    Continuous incl → Continuous c →
    (∀ x, incl x ∈ X ↔ c x = 0) →
    (∀ u : ℕ → W, (∀ n, c (u n) = 0) →
      ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (incl (u n)) (z n)) →
      CauchySeq z →
      ∃ (φ : ℕ → ℕ) (s : ℕ → W), Tendsto φ atTop atTop ∧ CauchySeq s ∧
        ∀ n, S.Equivalent (incl (u (φ n))) (incl (s n))) →
    let Z := {x : W | c x = 0}
    let R := fun a b : ↥Z => S.Equivalent (incl a.val) (incl b.val)
    let j : Quot R → Ambient S :=
      Quot.lift (fun a => Quot.mk S.Equivalent (incl a.val)) (fun _ _ h => Quot.sound h)
    IsClosed Z ∧
    (∀ x ∈ Z, ∀ y, S.Equivalent (incl x) (incl y) → y ∈ Z) ∧
    IsClosedEmbedding j ∧ CompactSpace (Quot R) ∧ T2Space (Quot R) ∧
    SecondCountableTopology (Quot R) := by
  intro K disk ν omega S hG hM X hSat hseq W tW cW V tV sV zV incl c hi hc he lift Z R j
  have hZ : IsClosed Z := (isClosed_singleton (x := (0 : V))).preimage hc
  have hZS : ∀ x ∈ Z, ∀ y, S.Equivalent (incl x) (incl y) → y ∈ Z :=
    fun x hx y h => (he y).mp (hSat _ ((he x).mpr hx) _ h)
  let i : ↥Z → S.Configuration := fun a => incl a.val
  have hmem : ∀ a, i a ∈ X := fun a => (he a.val).mpr a.property
  obtain ⟨hadm, _, hclosed, _⟩ :=
    the_same_original_gauge_graph_separates_every_restricted_quotient S hG hM
  have hr : Equivalence S.Equivalent := hadm.original_orbits
  refine ⟨hZ, hZS,
    (the_same_actual_trace_limits_give_the_low_quotient_and_every_closed_saturated_return_quotient.{u,v}
      S hG hM X hSat hseq).2 i (hi.comp continuous_subtype_val) hmem ?_⟩
  intro U hU hUS a ha z p heq _ _ hlim
  obtain ⟨φ, s, hφ, hs, hsame⟩ :=
    lift (fun n => (a n).val) (fun n => (a n).property) z heq hlim.cauchySeq
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hs
  have hsZ (n : ℕ) : s n ∈ Z :=
    hZS _ (a (φ n)).property _ (hsame n)
  have hbZ : b ∈ Z := hZ.mem_of_tendsto hb (Eventually.of_forall hsZ)
  let b' : ↥Z := ⟨b, hbZ⟩
  let s' : ℕ → ↥Z := fun n => ⟨s n, hsZ n⟩
  have hb' : Tendsto s' atTop (𝓝 b') := tendsto_subtype_rng.mpr hb
  refine ⟨b', hU.mem_of_tendsto hb'
    (Eventually.of_forall fun n => hUS _ (ha (φ n)) _ (hsame n)), ?_⟩
  have hpair : Tendsto (fun n => (incl (s n), z (φ n))) atTop (𝓝 (incl b, p)) :=
    ((hi.tendsto b).comp hb).prodMk_nhds (hlim.comp hφ)
  exact hclosed.mem_of_tendsto hpair (Eventually.of_forall fun n =>
    hr.trans (hr.symm (hsame n)) (heq (φ n)))

/-- The two row laws here are the actual hrows.1 and hrows.2.1 in
B5697N's proof, originating in B5680N. The sign is + and the factor
is exactly 1/2. No condition on the first component is imposed. -/
theorem the_same_high_weighted_quadratic_second_component_cuts_out_exactly_the_original_weak_solutions :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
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
    let T := ASDAdjoint.CovariantTensor E
    let TF := ASDClosedGraph.TwoForm E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)
    S.GeometryConditions → ActualFlatNormalConvention S → ActualSourceFrameReads S →
    S.OriginalAdmissionOutput → ∀ isR : Bool → Prop, S.EndWeightConditions isR →
    ∀ (a : S.Solution) (β : T 1), phys a.val β →
    ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (hX : (X : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D m),
    let enc := fun x : X =>
      (⟨x.val, by rw [← show (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ
        A.val.val D 1 m from hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ (incl : X → S.Configuration),
    (∀ (x : X) (v : T 1), PhysOne x v → phys (incl x) (fun q => β q + φ q • v q)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
      (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
    ∀ L : X →L[ℝ] Y,
    ASDLinearization.Realizes E J S.atlas g μ A D m φ β X Y L →
    Continuous incl →
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    let f := fun x : X => L x + (1/2 : ℝ) • B x x
    ∃ Φ : S.Configuration → Low, Continuous Φ ∧
      (∀ x z, (x,z) ∈ ASDClosedGraph.OriginalNonlinearGraph E J S.atlas g μ A D m ↔ Φ x = z) ∧
      (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
          (fun _ => 1) (Φ x) (fun q => (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap)) ∧
      Continuous f ∧
      Continuous (fun x : X => (WithLp.ofLp (f x).val).2) ∧
      ∀ x : X,
        (∀ᵐ q ∂μ, (Φ (incl x)).val 0 q = φ q • ((WithLp.ofLp (f x).val).2 0 q)) ∧
        (ASDClosedGraph.IsSolution E J S.atlas g μ A D m (fun _ => 1) (incl x) ↔
          (WithLp.ofLp (f x).val).2 = 0) := by
  intro K disk ν omega S G P E J g μ D A φ m
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro T TF phys
    hG hn hF hadm isR hφ a β hβ X hX enc PhysOne incl hi Y targetFrame
    Aall B hrow hpair L hL hic Low f
  obtain ⟨Φ, hΦc, hgraph, _, hΦ, hPDE⟩ :=
    the_same_original_measured_projection_gives_its_closed_core_graph_and_weak_equation
      S hG.metric.1 hG hn hadm.unperturbed.flat_ends hF
  have hf : Continuous f :=
    L.continuous.add ((B.continuous.clm_apply continuous_id).const_smul (1 / 2 : ℝ))
  let secondProj : ASDLinearization.TargetSpace μ m →L[ℝ] ASDDomains.JetSpace μ 2 (m-1) :=
    WithLp.sndL 2 ℝ _ _
  have hc : Continuous (fun x : X => (WithLp.ofLp (f x).val).2) :=
    secondProj.continuous.comp (continuous_subtype_val.comp hf)
  refine ⟨Φ, hΦc, hgraph, hΦ, hf, hc, ?_⟩
  let V := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
  let low : X → Lp V 2 μ := fun x => (Φ (incl x)).val 0
  let high : X → Lp V 2 μ := fun x => (WithLp.ofLp (f x).val).2 0
  have hlow : Continuous low :=
    (PiLp.continuous_apply 2 _ (0 : Fin (m-2+1))).comp
      (continuous_subtype_val.comp (hΦc.comp hic))
  have hhigh : Continuous high :=
    (PiLp.continuous_apply 2 _ (0 : Fin (m-1+1))).comp
      hc
  let core := ASDLinearization.CoreGraph E J S.atlas g μ A D m φ β
  have hcore : ∀ x : X, (x.val, (L x).val) ∈ core →
      ∀ᵐ q ∂μ, low x q = φ q • high x q := by
    intro x hx
    exact the_same_graph_pair_reads_the_actual_second_component_of_the_high_polynomial
      S Φ hΦ hG hφ.1.1 hPDE a β hβ X hX incl hi Y targetFrame Aall B hrow hpair x (L x) hx
  have all := a_pointwise_scalar_relation_on_the_literal_core_graph_survives_its_closure
    μ φ (X : Set _) (Y : Set _) (fun x => L x) core hL.2.2.2.2 low high hlow hhigh hcore
  intro x
  have hy : (f x).val ∈ ASDLinearization.TargetSet E J S.atlas g μ A D m := by
    rw [← hL.2.1]
    exact (f x).property
  exact ⟨all x, the_second_target_jet_vanishes_exactly_at_the_original_solution
    S hadm.domain_gauge (fun q => (hφ.1.2.1 q).1) Φ hgraph (incl x) (f x).val hy (all x)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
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
    let T := ASDAdjoint.CovariantTensor E
    let TF := ASDClosedGraph.TwoForm E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)
    S.GeometryConditions → ActualFlatNormalConvention S → ActualSourceFrameReads S →
    S.OriginalAdmissionOutput → ∀ isR : Bool → Prop, S.EndWeightConditions isR →
    ∀ (a : S.Solution) (β : T 1), phys a.val β →
    ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (hX : (X : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D m),
    let enc := fun x : X =>
      (⟨x.val, by rw [← show (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ
        A.val.val D 1 m from hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ (incl : X → S.Configuration),
    (∀ (x : X) (v : T 1), PhysOne x v → phys (incl x) (fun q => β q + φ q • v q)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
      (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
    ∀ L : X →L[ℝ] Y,
    ASDLinearization.Realizes E J S.atlas g μ A D m φ β X Y L →
    Continuous incl →
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    let f := fun x : X => L x + (1/2 : ℝ) • B x x
    ∃ Φ : S.Configuration → Low, Continuous Φ ∧
      (∀ x z, (x,z) ∈ ASDClosedGraph.OriginalNonlinearGraph E J S.atlas g μ A D m ↔ Φ x = z) ∧
      (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
          (fun _ => 1) (Φ x) (fun q => (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap)) ∧
      Continuous f ∧
      Continuous (fun x : X => (WithLp.ofLp (f x).val).2) ∧
      ∀ x : X,
        (∀ᵐ q ∂μ, (Φ (incl x)).val 0 q = φ q • ((WithLp.ofLp (f x).val).2 0 q)) ∧
        (ASDClosedGraph.IsSolution E J S.atlas g μ A D m (fun _ => 1) (incl x) ↔
          (WithLp.ofLp (f x).val).2 = 0) := the_same_high_weighted_quadratic_second_component_cuts_out_exactly_the_original_weak_solutions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondRowCutsOutTheSameWeakSolutions
