import KnotHolonomy.ProofExecution20261113.OriginalTheActualSelectedCoreValueHasBothUnprojectedPhysicalTests
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoRotatedPhysicalRowsFormAClosedPointwiseRelation
import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSplitCircleGivesTheQuarterTurnOnEveryPhysicalHighRead
import KnotHolonomy.ProofExecution20261113.OriginalOneParallelGaugeCarriesTheTwoUnprojectedRowsBeforeHodge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal
open scoped Matrix
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalTheActualSelectedCoreValueHasBothUnprojectedPhysicalTests
open OriginalTheTwoRotatedPhysicalRowsFormAClosedPointwiseRelation
open OriginalOneParallelGaugeCarriesTheTwoUnprojectedRowsBeforeHodge
open private quarterConjugate from KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSplitCircleGivesTheQuarterTurnOnEveryPhysicalHighRead

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualCoreOutputsAlreadyHaveTheSameQuarterTurn

universe u

private theorem removeCommonWeight {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Submodule ℝ (V × V)) (c : ℝ) (hc : c ≠ 0) (x y : V)
    (h : (c • x, c • y) ∈ W) : (x,y) ∈ W := by
  have hh : c⁻¹ • c • (x,y) ∈ W := W.smul_mem c⁻¹ h
  rw [inv_smul_smul₀ hc] at hh
  exact hh

private theorem turnOfIntertwining {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedSpace ℝ V]
    (Z : V →L[ℝ] V) (hZ : ∀ s, Z (Z s) = -s)
    (D : ℂ → V ≃L[ℂ] V) (hD : ∀ w : ℂ, ‖w‖ = 1 → ∀ s, D w s = w.re • s + w.im • Z s)
    (A B : V →L[ℝ] V) :
    let w : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
    (∀ s, B (D w s) = D w (A s)) →
    ∀ t, (2 : ℂ) • B t =
      (A t - A (Z t)) + (Z (A t) - Z (A (Z t))) := by
  intro w h t
  have ht := h ((D w).symm t)
  rw [ContinuousLinearEquiv.apply_symm_apply] at ht
  rw [ht]
  exact quarterConjugate Z hZ D hD A t

theorem the_two_actual_core_outputs_already_have_the_same_quarter_turn :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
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
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let m := S.order
    let Aref := S.reference
    let Dref := S.nativeAdjoint
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (b : ASDAdjoint.CovariantTensor E 1),
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m
      S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let XT := fun m => ASDLinearization.SourceSpace S.measure m;
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY₁ : Submodule ℝ (YT 1))
      (_hTY₁ : (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT 1)).1 0 q,(WithLp.ofLp (IY f : YT 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    4 ≤ m →
    ∀ (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m S.weight aHigher b →
    ∀ (X : Submodule ℝ (XT m)) (Y : Submodule ℝ (YT m)) (T : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight b X Y T →
    ∀ (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ y : Y, ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) →
    let Core := ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m
    let jet := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
    ∀ (j : ASDAdjoint.CovariantTensor E 0) (δ : ℂ → S.Gauge),
    (∀ (q : P) (s : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
      (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
      w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
    inter (δ w₀) a.val a.val →
    ∀ R₁ : X →L[ℝ] X,
    let γ := (δ w₀).val.1.map
    (∀ (v : Core) (x : X), x.val = jet v → ∃ t : Core, (R₁ x).val = jet t ∧
      ∀ (q : P) (d : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
          γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s)) →
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
      let test := fun x : X => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
      ∀ (v : Core) (x : X), x.val = jet v → test x := by
  intro K disk ν omega S hGeom G P E g ad μ m Aref Dref Tan hWeight a U b hrep hA inter
    XT YT isR hReg endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hFrame hm aHigher
    hPhys X Y T hT Aall hRead Core jet j δ hj hδ w₀ hStab R₁ γ hcore rot pair read test
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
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
  intro v x hx
  obtain ⟨t, ht, htγ⟩ := hcore v x hx
  have hm₁ : 1 ≤ m := le_trans (by decide : 1 ≤ (4 : ℕ)) hm
  have rows := the_actual_selected_core_value_has_both_unprojected_physical_tests
    S hGeom isR hReg endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hFrame
    m hm₁ b aHigher hPhys X Y T hT Aall hRead
  obtain ⟨r, F, hF, hr, hv⟩ := rows v x hx
  obtain ⟨r', F', hF', hr', ht'⟩ := rows t (R₁ x) ht
  have hboth := one_parallel_gauge_carries_the_two_unprojected_rows_before_hodge
    S hGeom hWeight a U b hrep hA (δ w₀) hStab v t htγ r r' F F' ⟨hF, hr⟩ ⟨hF', hr'⟩
  unfold test
  filter_upwards [hv, ht', hboth] with q hvq htq hq
  let I := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  let D := fun w : ℂ => (δ w).val.1.map q
  have hD (w : ℂ) (hw : ‖w‖ = 1) (s : E.Fiber q) :
      D w s = w.re • s + w.im • I (j q 0) s :=
    hδ w hw q s
  have turn (d z : ASDAdjoint.Fiber E q)
      (h : ∀ s, I z (γ q s) = γ q (I d s)) : rot q d z :=
    turnOfIntertwining (I (j q 0)) (hj q) D hD (I d) (I z) h
  obtain ⟨W, _, hW⟩ := the_two_rotated_physical_rows_form_a_closed_pointwise_relation S j q
  apply (hW (read (T x) q) (read (T (R₁ x)) q)).mp
  apply removeCommonWeight W (S.weight q) (hWeight.1.2.1 q).1.ne'
  apply (hW (S.weight q • read (T x) q) (S.weight q • read (T (R₁ x)) q)).mpr
  exact ⟨r, r', F q, F' q, hvq, htq, turn _ _ hq.1, fun d f => turn _ _ (hq.2 d f)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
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
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let μ := S.measure
    let m := S.order
    let Aref := S.reference
    let Dref := S.nativeAdjoint
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (b : ASDAdjoint.CovariantTensor E 1),
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m
      S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let XT := fun m => ASDLinearization.SourceSpace S.measure m;
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY₁ : Submodule ℝ (YT 1))
      (_hTY₁ : (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT 1)).1 0 q,(WithLp.ofLp (IY f : YT 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    4 ≤ m →
    ∀ (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m S.weight aHigher b →
    ∀ (X : Submodule ℝ (XT m)) (Y : Submodule ℝ (YT m)) (T : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight b X Y T →
    ∀ (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ y : Y, ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) →
    let Core := ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m
    let jet := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
    ∀ (j : ASDAdjoint.CovariantTensor E 0) (δ : ℂ → S.Gauge),
    (∀ (q : P) (s : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
      (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
      w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
    inter (δ w₀) a.val a.val →
    ∀ R₁ : X →L[ℝ] X,
    let γ := (δ w₀).val.1.map
    (∀ (v : Core) (x : X), x.val = jet v → ∃ t : Core, (R₁ x).val = jet t ∧
      ∀ (q : P) (d : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
          γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s)) →
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
      let test := fun x : X => ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
        (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
        read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
        rot q (a q 0) (a' q 0) ∧
        ∀ v w, rot q (F ![v,w]) (F' ![v,w]);
      ∀ (v : Core) (x : X), x.val = jet v → test x := the_two_actual_core_outputs_already_have_the_same_quarter_turn.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualCoreOutputsAlreadyHaveTheSameQuarterTurn
