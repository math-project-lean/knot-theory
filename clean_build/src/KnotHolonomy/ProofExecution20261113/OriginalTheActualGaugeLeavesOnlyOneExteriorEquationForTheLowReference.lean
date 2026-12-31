import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeOnSmoothVariationsDeterminesTheWholeScalarRow
import KnotHolonomy.ProofExecution20261113.OriginalOneDenseScalarIdentityAndOneActualExteriorEquationDetermineTheLowReference

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 90000000

open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open OriginalTheActualGaugeOnSmoothVariationsDeterminesTheWholeScalarRow
open OriginalOneDenseScalarIdentityAndOneActualExteriorEquationDetermineTheLowReference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeLeavesOnlyOneExteriorEquationForTheLowReference

universe u

theorem the_actual_gauge_leaves_only_one_exterior_equation_for_the_low_reference :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    let m := S.order;
    ∀ (hm : 4 ≤ m),
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    ∀ Yplus : Submodule ℝ (ASDLinearization.TargetSpace S.measure (m+1)),
      (Yplus : Set (ASDLinearization.TargetSpace S.measure (m+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (m+1) →
    ∃ Pm : X 1 m →L[ℝ] Y,
    ∃ C : X 1 m →L[ℝ] X 1 m →L[ℝ] Yplus,
    ∃ M : X 1 m →L[ℝ] X 1 m,
      let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q);
      let sd := fun (T : Tensor 2) (q : P) =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
      let Tr := originalScalarMetricTrace S.bundle S.metricData.metric;
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight 0 (X 1 m) Y Pm ∧
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight 0} ∧
      (∀ (x y : X 1 m) (a b : Tensor 1),
        Phys 1 m x a → Phys 1 m y b →
        ∃ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d q ![v,v] = 0) ∧
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d q ![v,w] - d q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w])) ∧
          Tr d = 0 ∧
          ∀ᵐ q ∂S.measure,
            (WithLp.ofLp (C x y).val).1 0 q = val 0 (-Tr c) q ∧
            (WithLp.ofLp (C x y).val).2 0 q = val 2 (sd c) q ∧
            (WithLp.ofLp (C (M y) y).val).1 0 q = 0 ∧
            (WithLp.ofLp (C (M y) y).val).2 0 q = val 2 (sd d) q) ∧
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
      ∀ (β : X 1 m) (γ : X 1 m →L[ℝ] X 0 (m-1)),
        ∀ (a : Tensor 1)
          (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint
            (ASDAdjoint.addToConnection S.bundle S.reference.val.val a)),
        Phys 1 m β a →
        (∀ (x : X 1 m) (v : Tensor 1)
            (hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v),
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 m S.weight (enc 1 m x) v →
          (fun q : P => (show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0) q) =ᵐ[S.measure]
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
              ASDDomains.coefficientBasis (fun _ => 1)
              (fun q => (S.weight q)⁻¹ • Tr
                (AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric DA.val v hv) q) 0) →
        ∀ (z : X 1 m) (xlow : SX),
          xlow.val = actualOriginalJetRestriction S 1 1 m
            (Nat.le_trans (by decide : 1 ≤ 4) hm) z.val →
          (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (Pm z).val).2 0) +
            (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C β z).val).2 0) +
            (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C (M z) z).val).2 0) = 0 →
          ∀ b : Tensor 1, Phys 1 m z b →
            let r : Lp (NativeCoordinate 0) 2 S.measure := (γ z).val 0
            ∃ c₀ d₀ : Tensor 2,
              let low := Pref xlow
              (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
                c₀ q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
                  (a q ![v]) (b q ![w])) ∧
              (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
                  d₀ q ![v,w] - d₀ q ![w,v] =
                    (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                      (b q ![v]) (b q ![w])) ∧
              (∀ᵐ q ∂S.measure,
                (WithLp.ofLp low.val).1 0 q = -r q - val 0 (-Tr c₀) q ∧
                (WithLp.ofLp low.val).2 0 q =
                  -(val 2 (sd c₀) q + (1 / 2 : ℝ) • val 2 (sd d₀) q)) := by
  intro K disk ν omega S hGeom q₀ G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    SX Pref hPref m hm X Tensor enc Phys Y hY Yplus hYplus
  obtain ⟨Pm, C, M, hPm, hdense, hCM, hlow⟩ :=
    one_dense_scalar_identity_and_one_actual_exterior_equation_determine_the_low_reference
      S hGeom q₀ isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
      SX Pref hPref hm Y hY Yplus hYplus
  refine ⟨Pm, C, M, ?_⟩
  intro val sd Tr
  refine ⟨hPm, hdense, hCM, ?_⟩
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
  intro β γ a DA ha hGauge z xlow hx he b hb
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hRegular.1.1
  have hpos : ∀ q : P, 0 < S.weight q := fun q => (hRegular.1.2.1 q).1
  have hscalar :=
    the_actual_gauge_on_smooth_variations_determines_the_whole_scalar_row
      S hφ hpos Y Pm (fun x y => (C x y).val) M hPm hdense hCM
        (fun u => continuous_subtype_val.comp (C u).continuous) β a ha DA γ hGauge
  exact hlow β γ (fun _ x _ => hscalar x) z xlow hx he a b ha hb

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
    (_q₀ : ASDGeometry.Complement S.completion),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    let m := S.order;
    ∀ (hm : 4 ≤ m),
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let enc := fun p k (x : X p k) =>
      (⟨x.val,by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) (enc p k x) a;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    ∀ Yplus : Submodule ℝ (ASDLinearization.TargetSpace S.measure (m+1)),
      (Yplus : Set (ASDLinearization.TargetSpace S.measure (m+1))) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint (m+1) →
    ∃ Pm : X 1 m →L[ℝ] Y,
    ∃ C : X 1 m →L[ℝ] X 1 m →L[ℝ] Yplus,
    ∃ M : X 1 m →L[ℝ] X 1 m,
      let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q);
      let sd := fun (T : Tensor 2) (q : P) =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
      let Tr := originalScalarMetricTrace S.bundle S.metricData.metric;
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight 0 (X 1 m) Y Pm ∧
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight 0} ∧
      (∀ (x y : X 1 m) (a b : Tensor 1),
        Phys 1 m x a → Phys 1 m y b →
        ∃ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d q ![v,v] = 0) ∧
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d q ![v,w] - d q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w])) ∧
          Tr d = 0 ∧
          ∀ᵐ q ∂S.measure,
            (WithLp.ofLp (C x y).val).1 0 q = val 0 (-Tr c) q ∧
            (WithLp.ofLp (C x y).val).2 0 q = val 2 (sd c) q ∧
            (WithLp.ofLp (C (M y) y).val).1 0 q = 0 ∧
            (WithLp.ofLp (C (M y) y).val).2 0 q = val 2 (sd d) q) ∧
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
      ∀ (β : X 1 m) (γ : X 1 m →L[ℝ] X 0 (m-1)),
        ∀ (a : Tensor 1)
          (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint
            (ASDAdjoint.addToConnection S.bundle S.reference.val.val a)),
        Phys 1 m β a →
        (∀ (x : X 1 m) (v : Tensor 1)
            (hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v),
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 m S.weight (enc 1 m x) v →
          (fun q : P => (show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0) q) =ᵐ[S.measure]
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
              ASDDomains.coefficientBasis (fun _ => 1)
              (fun q => (S.weight q)⁻¹ • Tr
                (AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric DA.val v hv) q) 0) →
        ∀ (z : X 1 m) (xlow : SX),
          xlow.val = actualOriginalJetRestriction S 1 1 m
            (Nat.le_trans (by decide : 1 ≤ 4) hm) z.val →
          (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (Pm z).val).2 0) +
            (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C β z).val).2 0) +
            (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C (M z) z).val).2 0) = 0 →
          ∀ b : Tensor 1, Phys 1 m z b →
            let r : Lp (NativeCoordinate 0) 2 S.measure := (γ z).val 0
            ∃ c₀ d₀ : Tensor 2,
              let low := Pref xlow
              (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
                c₀ q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
                  (a q ![v]) (b q ![w])) ∧
              (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
                  d₀ q ![v,w] - d₀ q ![w,v] =
                    (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                      (b q ![v]) (b q ![w])) ∧
              (∀ᵐ q ∂S.measure,
                (WithLp.ofLp low.val).1 0 q = -r q - val 0 (-Tr c₀) q ∧
                (WithLp.ofLp low.val).2 0 q =
                  -(val 2 (sd c₀) q + (1 / 2 : ℝ) • val 2 (sd d₀) q)) := the_actual_gauge_leaves_only_one_exterior_equation_for_the_low_reference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeLeavesOnlyOneExteriorEquationForTheLowReference
