import KnotHolonomy.ProofExecution20261113.OriginalOneHighReferenceAndItsActualCoreKeepExactlyTheLowRows
import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightedQuadraticCorrectionHasZeroScalarAndTheSignedPhysicalRows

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
open OriginalTheActualWeightedQuadraticCorrectionHasZeroScalarAndTheSignedPhysicalRows
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 90000000

open OriginalOneHighReferenceAndItsActualCoreKeepExactlyTheLowRows
open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDenseScalarIdentityAndOneActualExteriorEquationDetermineTheLowReference

universe u

private theorem readEquations
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (p c r : Lp (NativeCoordinate 0) 2 μ)
    (e f d : Lp (NativeCoordinate 2) 2 μ)
    (hs : p + c = -r) (he : e + f + (1 / 2 : ℝ) • d = 0) :
    ∀ᵐ q ∂μ, p q = -r q - c q ∧ e q = -(f q + (1 / 2 : ℝ) • d q) := by
  have hp : p = -r - c := eq_sub_iff_add_eq.mpr hs
  have hx : e = -(f + (1 / 2 : ℝ) • d) :=
    eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans he)
  rw [hp, hx]
  filter_upwards [Lp.coeFn_sub (-r) c, Lp.coeFn_neg r,
    Lp.coeFn_neg (f + (1 / 2 : ℝ) • d),
    Lp.coeFn_add f ((1 / 2 : ℝ) • d), Lp.coeFn_smul (1 / 2 : ℝ) d] with q h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁.trans (congrArg (fun x => x - c q) h₂),
    h₃.trans (congrArg Neg.neg (h₄.trans (congrArg (fun x => f q + x) h₅)))⟩

theorem one_dense_scalar_identity_and_one_actual_exterior_equation_determine_the_low_reference :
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
      ∀ (β : X 1 m) (γ : X 1 m →L[ℝ] X 0 (m-1)),
        (∀ (u : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 m) (x : X 1 m),
          x.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 m u →
          (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (Pm x).val).1 0) +
            (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (C β x).val).1 0) =
            -(show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0)) →
        ∀ (z : X 1 m) (xlow : SX),
          xlow.val = actualOriginalJetRestriction S 1 1 m
            (Nat.le_trans (by decide : 1 ≤ 4) hm) z.val →
          (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (Pm z).val).2 0) +
            (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C β z).val).2 0) +
            (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C (M z) z).val).2 0) = 0 →
          ∀ (a b : Tensor 1), Phys 1 m β a → Phys 1 m z b →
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
  obtain ⟨Pm, hPm, hdense, hlow⟩ :=
    one_high_reference_and_its_actual_core_keep_exactly_the_low_rows
      S hGeom isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
      SX Pref hPref Y hY
  obtain ⟨C, M, hCM⟩ :=
    the_actual_weighted_quadratic_correction_has_zero_scalar_and_the_signed_physical_rows
      S hGeom q₀ isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
      m hm Yplus hYplus
  refine ⟨Pm, C, M, ?_⟩
  intro val sd Tr
  refine ⟨hPm, hdense, hCM, ?_⟩
  intro β γ hcore z xlow hx he a b ha hb r
  have hproj (k : ℕ) : Continuous (fun v : ASDDomains.JetSpace S.measure 0 k =>
      (show Lp (NativeCoordinate 0) 2 S.measure from v 0)) :=
    PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hsc (k : ℕ) : Continuous (fun v : ASDLinearization.TargetSpace S.measure k =>
      (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp v).1 0)) :=
    (hproj (k-1)).comp (WithLp.continuous_fst 2 _ _)
  have hclosed : IsClosed {x : X 1 m |
      (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (Pm x).val).1 0) +
            (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (C β x).val).1 0) =
            -(show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0)} :=
    isClosed_eq (((hsc m).comp (continuous_subtype_val.comp Pm.continuous)).add
      ((hsc (m+1)).comp (continuous_subtype_val.comp (C β).continuous)))
      ((hproj (m-1)).comp (continuous_subtype_val.comp γ.continuous)).neg
  have hs : (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (Pm z).val).1 0) +
            (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (C β z).val).1 0) = -r := by
    refine closure_minimal ?_ hclosed (hdense z)
    rintro x ⟨y, u, u₀, u₂, r₀, r₂, F, hu, _⟩
    exact hcore u x hu
  obtain ⟨h0, h2⟩ := hlow z xlow hx
  obtain ⟨c, d, hc, _, hd, _, hrows⟩ := hCM β z a b ha hb
  refine ⟨c, d, ?_⟩
  intro low
  refine ⟨hc, hd, ?_⟩
  filter_upwards [hrows, readEquations _ _ _ _ _ _ hs he] with q hq hread
  obtain ⟨hc0, hc2, _, hd2⟩ := hq
  dsimp only [low]
  rw [h0, h2, hread.1, hread.2, hc0, hc2, hd2]
  exact ⟨rfl, rfl⟩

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
      ∀ (β : X 1 m) (γ : X 1 m →L[ℝ] X 0 (m-1)),
        (∀ (u : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 m) (x : X 1 m),
          x.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 m u →
          (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (Pm x).val).1 0) +
            (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (C β x).val).1 0) =
            -(show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0)) →
        ∀ (z : X 1 m) (xlow : SX),
          xlow.val = actualOriginalJetRestriction S 1 1 m
            (Nat.le_trans (by decide : 1 ≤ 4) hm) z.val →
          (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (Pm z).val).2 0) +
            (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C β z).val).2 0) +
            (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C (M z) z).val).2 0) = 0 →
          ∀ (a b : Tensor 1), Phys 1 m β a → Phys 1 m z b →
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
                  -(val 2 (sd c₀) q + (1 / 2 : ℝ) • val 2 (sd d₀) q)) := one_dense_scalar_identity_and_one_actual_exterior_equation_determine_the_low_reference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneDenseScalarIdentityAndOneActualExteriorEquationDetermineTheLowReference
