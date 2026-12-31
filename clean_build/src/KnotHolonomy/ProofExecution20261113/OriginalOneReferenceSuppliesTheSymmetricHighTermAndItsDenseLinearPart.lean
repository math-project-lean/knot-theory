import KnotHolonomy.ProofExecution20261113.OriginalTheSameHighQuadraticTermHasItsPhysicalSymmetricPolarization
import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeLeavesOnlyOneExteriorEquationForTheLowReference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 300000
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
open OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open private antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open OriginalTheSameHighQuadraticTermHasItsPhysicalSymmetricPolarization
open OriginalTheActualGaugeLeavesOnlyOneExteriorEquationForTheLowReference

namespace KnotHolonomy.ProofExecution20261113.OriginalOneReferenceSuppliesTheSymmetricHighTermAndItsDenseLinearPart

universe u

theorem one_reference_supplies_the_symmetric_high_term_and_its_dense_linear_part :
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
    4 ≤ m →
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
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := p) ASDAdjoint.AdjointModel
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
      ∀ (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
        (R : Yplus →L[ℝ] Z) (A : Z →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
        (∀ y : Yplus, ∀ᵐ q ∂S.measure, targetFrame q (A (R y) q) =
          WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) →
        ∃ B : X 1 m →L[ℝ] X 1 m →L[ℝ] Z,
          (∀ x z, B x z = (1 / 2 : ℝ) • (R (C (M x) z) + R (C (M z) x))) ∧
          (∀ x z, B x z = B z x) ∧
          (∀ x, B x x = R (C (M x) x)) ∧
          ∀ (p z : X 1 m) (U V : Tensor 1), Phys 1 m p U → Phys 1 m z V → ∀ᵐ q ∂S.measure,
            let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber S.bundle q => ∀ t : S.bundle.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
                (V := ASDAdjoint.Fiber S.bundle) (p := 2) ASDAdjoint.AdjointModel S.metricData.metric q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G S.metricData.metric q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
              targetFrame q ((A (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber S.bundle q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = S.weight q • (u - v) := by
  intro K disk ν omega S hGeom q₀ G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    SX Pref hPref m hm X Tensor enc Phys Y hY Yplus hYplus
  obtain ⟨Pm, C, M, hPm, hdense, hCM, _⟩ :=
    the_actual_gauge_leaves_only_one_exterior_equation_for_the_low_reference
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
  intro Z _ _ _ R A hRA
  refine the_same_high_quadratic_term_has_its_physical_symmetric_polarization
    S targetFrame (X 1 m) (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m)
      (↥Yplus) C M Z R A ?_
  intro x b hb
  obtain ⟨_, d, _, _, hd, _, hrows⟩ := hCM x x b b hb hb
  filter_upwards [hrows, hRA (C (M x) x)] with q hq ha
  refine ⟨antisymmetricPart (d q), ?_, ?_⟩
  · intro v w
    rw [antisymmetricPart_read]
    exact hd q v w
  · change targetFrame q (A (R (C (M x) x)) q) =
        WithLp.toLp 2 ((WithLp.ofLp (C (M x) x).val).1 0 q,
          (WithLp.ofLp (C (M x) x).val).2 0 q) at ha
    rw [hq.2.2.1, hq.2.2.2] at ha
    exact ha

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
    4 ≤ m →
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
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := p) ASDAdjoint.AdjointModel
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
      ∀ (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
        (R : Yplus →L[ℝ] Z) (A : Z →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
        (∀ y : Yplus, ∀ᵐ q ∂S.measure, targetFrame q (A (R y) q) =
          WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) →
        ∃ B : X 1 m →L[ℝ] X 1 m →L[ℝ] Z,
          (∀ x z, B x z = (1 / 2 : ℝ) • (R (C (M x) z) + R (C (M z) x))) ∧
          (∀ x z, B x z = B z x) ∧
          (∀ x, B x x = R (C (M x) x)) ∧
          ∀ (p z : X 1 m) (U V : Tensor 1), Phys 1 m p U → Phys 1 m z V → ∀ᵐ q ∂S.measure,
            let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber S.bundle q => ∀ t : S.bundle.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
                (V := ASDAdjoint.Fiber S.bundle) (p := 2) ASDAdjoint.AdjointModel S.metricData.metric q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G S.metricData.metric q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q,
              targetFrame q ((A (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber S.bundle q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = S.weight q • (u - v) := one_reference_supplies_the_symmetric_high_term_and_its_dense_linear_part.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneReferenceSuppliesTheSymmetricHighTermAndItsDenseLinearPart
