import KnotHolonomy.ProofExecution20261113.OriginalASDClosedReferenceHasTheActualAmbientCompactGreenEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedInverseHasTheReferenceWeakEquationWithItsExactConnectionForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualFullAxisLocalLift
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113
open scoped Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"AGY57:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem dependent_piLp_selection_norm_le {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (F : J → Type*) [∀ j, SeminormedAddCommGroup (F j)]
    (x : PiLp 2 F) :
    ‖(WithLp.toLp 2 (fun i => x.ofLp (e i)) : PiLp 2 (fun i => F (e i)))‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  change (∑ i : I, ‖x.ofLp (e i)‖ ^ 2) ≤ ∑ j : J, ‖x.ofLp j‖ ^ 2
  calc
    (∑ i : I, ‖x.ofLp (e i)‖ ^ 2) =
        (∑ j ∈ (Finset.univ : Finset I).map e, ‖x.ofLp j‖ ^ 2) :=
      (Finset.sum_map _ e (fun j => ‖x.ofLp j‖ ^ 2)).symm
    _ ≤ ∑ j : J, ‖x.ofLp j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg ‖x.ofLp j‖

private def dependentPiLpSelection {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (F : J → Type*) [∀ j, SeminormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] :
    PiLp 2 F →L[ℝ] PiLp 2 (fun i => F (e i)) := by
  let L : PiLp 2 F →ₗ[ℝ] PiLp 2 (fun i => F (e i)) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x.ofLp (e i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact dependent_piLp_selection_norm_le e F x)

private theorem exists_proj0_clm
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (J : ℕ → Type*) [∀ k, NormedAddCommGroup (J k)] [∀ k, NormedSpace ℝ (J k)]
    (φ : P → ℝ) (hPos : ∀ p : P, 0 < φ p)
    {Core2 Core0 : Type*}
    (coreJet2 : Core2 → PiLp 2 (fun j : Fin 3 => Lp (J j.val) 2 μ))
    (coreJet0 : Core0 → PiLp 2 (fun j : Fin 1 => Lp (J j.val) 2 μ))
    (hCoreMap : ∀ a : Core2, ∃ b : Core0, (coreJet0 b).ofLp 0 = (coreJet2 a).ofLp 0)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ (PiLp 2 (fun j : Fin 1 => Lp (J j.val) 2 μ)))
    (hY : (Y : Set _) = closure (range coreJet0))
    (encX : X ≃ₜ ↥(closure (range coreJet2)))
    (fX : X → P → J 0)
    (hfAdd : ∀ x₁ x₂ p, fX (x₁ + x₂) p = fX x₁ p + fX x₂ p)
    (hfSmul : ∀ (c : ℝ) x p, fX (c • x) p = c • fX x p)
    (hfAE : ∀ x : X, fX x =ᵐ[μ] fun p => φ p • (encX x).val.ofLp 0 p) :
    ∃ toZero : X →L[ℝ] Y,
      ∀ x : X, (toZero x).val.ofLp 0 = (encX x).val.ofLp 0 := by
  let subIndex : Fin 1 ↪ Fin 3 :=
    ⟨Fin.castLE (by decide : 1 ≤ 3), Fin.castLE_injective (by decide : 1 ≤ 3)⟩
  let proj0 : PiLp 2 (fun j : Fin 3 => Lp (J j.val) 2 μ) →L[ℝ]
      PiLp 2 (fun j : Fin 1 => Lp (J j.val) 2 μ) :=
    dependentPiLpSelection subIndex (fun j : Fin 3 => Lp (J j.val) 2 μ)
  have hProjCore (a : Core2) : ∃ b : Core0, proj0 (coreJet2 a) = coreJet0 b := by
    obtain ⟨b, hb⟩ := hCoreMap a
    refine ⟨b, ?_⟩
    apply PiLp.ext
    intro i
    rcases i with ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    change (coreJet2 a).ofLp 0 = (coreJet0 b).ofLp 0
    exact hb.symm
  have hProjMem (x : X) : proj0 (encX x).val ∈ Y := by
    have hx : (encX x).val ∈ closure (range coreJet2) := (encX x).property
    change proj0 (encX x).val ∈ (Y : Set _)
    rw [hY]
    change (encX x).val ∈ proj0 ⁻¹' closure (range coreJet0)
    have hRange : range coreJet2 ⊆ proj0 ⁻¹' closure (range coreJet0) := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hProjCore a
      change proj0 (coreJet2 a) ∈ closure (range coreJet0)
      rw [hb]
      exact subset_closure (mem_range_self b)
    exact closure_minimal hRange (isClosed_closure.preimage proj0.continuous) hx
  let toZeroFun (x : X) : Y := ⟨proj0 (encX x).val, hProjMem x⟩
  have hToZeroAdd (x₁ x₂ : X) : toZeroFun (x₁ + x₂) = toZeroFun x₁ + toZeroFun x₂ := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    rcases i with ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    change (encX (x₁ + x₂)).val.ofLp 0 = (encX x₁).val.ofLp 0 + (encX x₂).val.ofLp 0
    apply Lp.ext
    filter_upwards [hfAE (x₁ + x₂), hfAE x₁, hfAE x₂,
      Lp.coeFn_add ((encX x₁).val.ofLp 0) ((encX x₂).val.ofLp 0)] with p h12 h1 h2 hadd
    have hEq : φ p • (encX (x₁ + x₂)).val.ofLp 0 p =
        φ p • (((encX x₁).val.ofLp 0 + (encX x₂).val.ofLp 0) p) := by
      change fX (x₁ + x₂) p = φ p • (encX (x₁ + x₂)).val.ofLp 0 p at h12
      change fX x₁ p = φ p • (encX x₁).val.ofLp 0 p at h1
      change fX x₂ p = φ p • (encX x₂).val.ofLp 0 p at h2
      rw [← h12, hfAdd, h1, h2, ← smul_add, hadd]
      rfl
    have hInv := congrArg ((φ p)⁻¹ • ·) hEq
    simpa only [smul_smul, inv_mul_cancel₀ (hPos p).ne', one_smul] using hInv
  have hToZeroSmul (c : ℝ) (x : X) : toZeroFun (c • x) = c • toZeroFun x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    rcases i with ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    change (encX (c • x)).val.ofLp 0 = c • (encX x).val.ofLp 0
    apply Lp.ext
    filter_upwards [hfAE (c • x), hfAE x,
      Lp.coeFn_smul c ((encX x).val.ofLp 0)] with p hcx hx hsmul
    have hEq : φ p • (encX (c • x)).val.ofLp 0 p =
        φ p • ((c • (encX x).val.ofLp 0) p) := by
      change fX (c • x) p = φ p • (encX (c • x)).val.ofLp 0 p at hcx
      change fX x p = φ p • (encX x).val.ofLp 0 p at hx
      rw [← hcx, hfSmul, hx, smul_comm, hsmul]
      rfl
    have hInv := congrArg ((φ p)⁻¹ • ·) hEq
    simpa only [smul_smul, inv_mul_cancel₀ (hPos p).ne', one_smul] using hInv
  refine ⟨{ toFun := toZeroFun
            map_add' := hToZeroAdd
            map_smul' := hToZeroSmul
            cont := Continuous.subtype_mk
              (proj0.continuous.comp (continuous_subtype_val.comp encX.continuous)) hProjMem },
    fun _ => rfl⟩

private theorem abstract_cover_fields
    {Vc ad Mat EndA T0 Zoff : Type*}
    {U : Set Vc}
    [NormedAddCommGroup Vc] [NormedSpace ℝ Vc]
    [NormedAddCommGroup ad] [NormedSpace ℝ ad]
    [NormedAddCommGroup Mat] [NormedSpace ℝ Mat]
    [NormedAddCommGroup EndA] [NormedSpace ℝ EndA]
    {PosDef : Mat → Prop}
    {SmoothT : T0 → Prop}
    {ReadT : T0 → (Vc → ad) → Prop}
    {LHS : T0 → (Vc → ad) → Zoff → ad}
    {Op : (Vc → Mat) → (Fin 4 → Vc → EndA) → (Vc → EndA) → (Vc → ad) → Zoff → ad}
    {gram : Vc → Mat} {lower : Fin 4 → Vc → EndA} {zero : Vc → EndA}
    (h : ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, PosDef (gram x)) ∧
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      ∀ (T : T0) (θ : Vc → ad), SmoothT T → ContDiffOn ℝ ∞ θ U → ReadT T θ →
        ∀ z : Zoff, LHS T θ z = Op gram lower zero θ z) :
    ∃ (g : Vc → Mat) (l : Fin 4 → Vc → EndA) (z0 : Vc → EndA),
      ContDiffOn ℝ ∞ g U ∧ (∀ x ∈ U, PosDef (g x)) ∧
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (l i) U) ∧ ContDiffOn ℝ ∞ z0 U ∧
      ∀ (T : T0) (θ : Vc → ad), SmoothT T → ContDiffOn ℝ ∞ θ U → ReadT T θ →
        ∀ z : Zoff, Op g l z0 θ z = LHS T θ z :=
  ⟨gram, lower, zero, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun T θ hT hθ hR z => (h.2.2.2.2 T θ hT hθ hR z).symm⟩

run_cmd recordBoundary "POLY_HELPERS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  0 < ν →
  S.GeometryConditions → S.BoundaryIsFlat →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    (∀ e, Measurable (r e)) →
    ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
    let Jet0 := ASDDomains.JetSpace S.measure 0 0;
    let Native0 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 0;
    ∀ (X : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (Y : Submodule ℝ Jet0),
      (Y : Set Jet0) = Native0 →
    ∀ (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ y : Y, (encY y).val = y.val) →
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core2) =>
        encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core2) (p : P) => S.weight p • a.val.val p;
      (∀ a : Core2, readX (liftCore a) = physicalCore a ∧
        CovariantSobolev.SmoothTensor ad (physicalCore a)) →
      ∀ (Nref : X →L[ℝ] Y) (Qref : Y →L[ℝ] X),
        (∀ a : Core2, ∀ᵐ p ∂S.measure,
          readY (Nref (liftCore a)) p 0 = Δref (physicalCore a) p 0) →
        IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp Nref : X →L[ℝ] X) →
        IsCompactOperator (ContinuousLinearMap.id ℝ Y - Nref.comp Qref : Y →L[ℝ] Y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      (∀ q ∈ region false,
        OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle false q
          (ζ q 0) = AdjointModelIdentification.modelIdentification.val.symm FixedCone.referenceColor) →
    ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
      let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
      let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
      let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
      let EndR := fun e : Bool => Lp SU2HilbertTrace.HilbertSU2 2 (μb e);
      let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
      let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2;
      let V := lp (fun _ : ℕ => ℂ) 2;
      ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
        (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
        (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → V →ₗ.[ℂ] V),
        (∀ e x, let xy := WithLp.ofLp (readScalar e x);
          readScalar e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
        (∀ e (f : EndR e), (fun y : B e => ι e f y) =ᵐ[μb e]
          fun y => FixedCone.zeroFormInclusion (f y)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔
          let xx := WithLp.ofLp (readScalar e x);
          let yy := WithLp.ofLp (readScalar e y);
          (∃ z : EndH e, (ι e xx.1,z) ∈ (H e).graph ∧ (z,ι e yy.1) ∈ (H e).graph) ∧
          (∃ z : EndH e, (ι e xx.2,z) ∈ (H e).graph ∧ (z,ι e yy.2) ∈ (H e).graph)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔ ∀ j : ℕ,
          b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        ∀ γ : ℝ, 0 < γ → 0 < S.delta false → S.delta false < γ →
          freq false 0 = 0 →
          (∀ e j, γ ≤ freq e j ∨ e = false ∧ j = 0 ∧ freq e j = 0) →
        let color := FixedCone.referenceColor;
        ∀ hc : MemLp (fun _ : B false => color) 2 (μb false),
          let fR := hc.toLp (fun _ : B false => color);
          0 < ‖fR‖⁻¹ →
          readScalar false (b 0) = WithLp.toLp 2 (‖fR‖⁻¹ • fR,0) →
        let step : Bool → ℝ → P → ℝ := by
          classical
          exact fun e a q =>
            if q ∈ region e then Real.smoothTransition (r e q-a) else 0;
        let cR : Tensor 0 := fun q => step false 2 q • ζ q;
        ∃ (L₀ : X →L[ℝ] Y) (gR gRef : ℝ →L[ℝ] Y) (L LrefExt : D →L[ℝ] Y),
          CovariantSobolev.SmoothTensor ad cR ∧
          (∀ a : Core2, ∀ᵐ p ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0) ∧
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gR c) p 0 = ΔA (c • cR) p 0) ∧
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gRef c) p 0 = Δref (c • cR) p 0) ∧
          (∀ x : D, L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) ∧
          (∀ x : D, LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) ∧
          IsCompactOperator (L - LrefExt : D →L[ℝ] Y) ∧
          L.IsFredholm ∧ LrefExt.IsFredholm ∧ LrefExt.rangeᗮ = ⊥ ∧
          L.range = ⊤ ∧ LrefExt.range = ⊤ ∧ L.index = 0 ∧ LrefExt.index = 0 ∧
          ∃ (R : D ≃L[ℝ] L.range) (Rfull : D ≃L[ℝ] Y),
            (∀ x : D, (R x : Y) = L x) ∧ (∀ x : D, Rfull x = L x) ∧
            (∀ y : L.range, Rfull.symm y.val = R.symm y) ∧
            L.comp Rfull.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Y ∧
            Rfull.symm.toContinuousLinearMap.comp L = ContinuousLinearMap.id ℝ D ∧
            ∃ C > (0 : ℝ),
              (∀ y : L.range, ‖R.symm y‖ ≤ C * ‖y‖) ∧
              (∀ y : Y, ‖Rfull.symm y‖ ≤ C * ‖y‖) ∧
              let Z := CovariantSobolev.JetValue (n := 4)
                (r := ASDDomains.coefficientDimension) 0 0;
              let val := fun (T : Tensor 0) (q : P) =>
                (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
                  ad g q ASDDomains.coefficientBasis (T q) : Z);
              let testAdj := fun (v : Tensor 0) (q : P) =>
                S.weight q • ΔA (fun p => (S.weight p)⁻¹ • v p) q;
              let testAdjRef := fun (v : Tensor 0) (q : P) =>
                S.weight q • Δref (fun p => (S.weight p)⁻¹ • v p) q;
              let Test := fun (U : Set P) (v : Tensor 0) =>
                CovariantSobolev.SmoothTensor ad v ∧
                ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ p : P, p ∉ Kc → v p = 0;
              (∀ (U : Set P), IsOpen U → ∀ (v : Tensor 0), Test U v →
                MemLp (val v) 2 μ ∧ MemLp (val (testAdj v)) 2 μ ∧ Test U (testAdj v) ∧
                MemLp (val (testAdjRef v)) 2 μ ∧ Test U (testAdjRef v) ∧
                ∀ y : Y,
                  let d := Rfull.symm y;
                  let x := (WithLp.ofLp d).1;
                  let c := (WithLp.ofLp d).2;
                  ((∫ q : P, inner ℝ ((encX x).val.ofLp 0 q) (val (testAdj v) q) ∂(Measure.restrict μ U)) =
                    ∫ q : P, inner ℝ ((y - gR c).val.ofLp 0 q) (val v q) ∂(Measure.restrict μ U)) ∧
                  (∫ q : P, inner ℝ ((encX x).val.ofLp 0 q) (val (testAdjRef v) q) ∂(Measure.restrict μ U)) =
                    ∫ q : P, inner ℝ ((y - gR c - (L₀ - Nref) x).val.ofLp 0 q) (val v q) ∂(Measure.restrict μ U)) ∧
              ∃ toZero : X →L[ℝ] Y,
                (∀ x : X, (toZero x).val.ofLp 0 = (encX x).val.ofLp 0) ∧
                ∀ (a₀ : P) (s : Completion.Surface disk),
                  let G := S.completion;
                  let chart := S.atlas.charts s;
                  let U := ASDGeometry.uniformizingSource G ν chart.chart;
                  let Zoff := ASDAdjoint.OffAxisSource (G := G) ν chart.chart;
                  let pc := fun z : Zoff => ASDAdjoint.coverPoint ν chart.chart z;
                  let ec := originalComplementAdaptedChart G chart.chart a₀;
                  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
                  let Vc := Model 4;
                  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
                  let EndA := ad →L[ℝ] ad;
                  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                  ∃ (w : Vc → ℝ) (gram : Vc → Mat) (lower : Fin 4 → Vc → EndA) (zero : Vc → EndA)
                    (Gamma : Subgroup ((Vc ≃ₗᵢ[ℝ] Vc) × (ad ≃ₗᵢ[ℝ] ad))) (iGamma : Fintype Gamma),
                    letI := iGamma;
                    let act := fun (h : Gamma) (f : Vc → ad) (x : Vc) => h.val.2 (f (h.val.1.symm x));
                    let isDeck := fun (h : Gamma) (j : ℤ) =>
                      (∀ x : Vc, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                      (∀ a : ad, h.val.2 a = chart.isotropy j a);
                    let Pcover := fun (v : Vc → ad) (x : Vc) =>
                      -(∑ i : Fin 4, ∑ j : Fin 4,
                        ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
                          fderiv ℝ (fun y => fderiv ℝ v y (d j)) x (d i)) +
                        (∑ i : Fin 4, lower i x (fderiv ℝ v x (d i))) + zero x (v x);
                    let Qstar := fun (v : Vc → ad) (x : Vc) =>
                      (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
                    ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
                    (∀ z : Zoff, w z.val = S.weight (pc z)) ∧
                    ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, (gram x).PosDef) ∧
                    (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
                    ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
                    (∀ h : Gamma, MapsTo (h.val.1 : Vc → Vc) U U) ∧
                    (∀ h : Gamma, ∃ j : ℤ, isDeck h j) ∧
                    (∀ j : ℤ, ∃ h : Gamma, isDeck h j) ∧
                    (∀ (z : Zoff) (h : Gamma), h.val.1 z.val = z.val → h = 1) ∧
                    (∀ (h : Gamma) x, x ∈ U → w (h.val.1 x) = w x) ∧
                    (∀ (T : Tensor 0) (v : Vc → ad), CovariantSobolev.SmoothTensor ad T →
                      ContDiffOn ℝ ∞ v U →
                      (∀ z : Zoff, v z.val = chart.fiberIsometry z (T (pc z) 0)) →
                      ∀ z : Zoff, Pcover v z.val = chart.fiberIsometry z
                        (((S.weight (pc z))⁻¹) • Δref (fun p => S.weight p • T p) (pc z) 0)) ∧
                    (∀ v : Vc → ad, ContDiff ℝ ∞ v →
                      ContDiffOn ℝ ∞ (Pcover v) U ∧ tsupport (Pcover v) ⊆ tsupport v ∧
                      ∀ (h : Gamma) x, x ∈ U → Pcover (act h v) x = act h (Pcover v) x) ∧
                    ∀ x₀ ∈ U, ∃ Wc : Set Vc,
                      IsOpen Wc ∧ x₀ ∈ Wc ∧ IsCompact (closure Wc) ∧ closure Wc ⊆ U ∧
                      (∀ h : Gamma, MapsTo (h.val.1 : Vc → Vc) Wc Wc) ∧
                      (∀ z : Zoff, z.val ∈ closure Wc → pc z ∈ ec.target) ∧
                      let flat := (volume : Measure Vc).restrict Wc;
                      let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
                      let mZ := (((volume : Measure Vc).comap (Subtype.val : Zoff → Vc)).withDensity
                        (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' Wc);
                      ∀ y : Y,
                        let d := Rfull.symm y;
                        let x := (WithLp.ofLp d).1;
                        let c := (WithLp.ofLp d).2;
                        let fY := y - gR c - (L₀ - Nref) x;
                        let v := fun p : P => (S.weight p)⁻¹ • readX x p;
                        let f := fun p : P => (S.weight p)⁻¹ • readY fY p;
                        fY = Nref x ∧
                        ∃ vG fG : Lp ad 2 phys,
                          ((fun z : Zoff => vG z.val) =ᵐ[mZ] fun z => chart.fiberIsometry z (v (pc z) 0)) ∧
                          ((fun z : Zoff => fG z.val) =ᵐ[mZ] fun z => chart.fiberIsometry z (f (pc z) 0)) ∧
                          MemLp (fun x : Vc => vG x) 2 flat ∧ MemLp (fun x : Vc => fG x) 2 flat ∧
                          (∀ h : Gamma, act h (fun x : Vc => vG x) =ᵐ[phys] (fun x : Vc => vG x) ∧
                                        act h (fun x : Vc => fG x) =ᵐ[phys] (fun x : Vc => fG x)) ∧
                          ∀ ξ : Vc → ad, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Wc →
                            ContinuousOn (Qstar ξ) Wc ∧ tsupport (Qstar ξ) ⊆ tsupport ξ ∧
                            Integrable (fun x : Vc => inner ℝ (vG x) (Qstar ξ x)) phys ∧
                            Integrable (fun x : Vc => inner ℝ (fG x) (ξ x)) phys ∧
                            (∫ x : Vc, inner ℝ (vG x) (Qstar ξ x) ∂phys) =
                              ∫ x : Vc, inner ℝ (fG x) (ξ x) ∂phys

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_original_inverse_and_its_exact_corrected_forcing_satisfy_the_full_axis_reference_equation :
    literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S hνPos hGeom hFlat hRegular P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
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
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hTime hTimeMeas
    A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model Jet0 Native0
    X _ _ _ Y hY encX encY readX readY hEncY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit
    μ coeff D hζValue hν z₀ Kb B μb EndR EndH H V b freq readScalar ι TB hRot hι hNativeGraph
    hDiag γ hγ hδ hGap hFreqZero hFreqGap color hc fR hfInv hb step cR
  have hB1417 :=
    OriginalASDWeightedInverseHasTheReferenceWeakEquationWithItsExactConnectionForcing.the_same_weighted_inverse_has_both_weak_equations_with_the_literal_connection_difference
      S hGeom hFlat hRegular hFrames region r hOpen hDisj hRegion hTime hTimeMeas
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y hY encX encY readX readY hEncY hPhysX hPhysY hLinearX hLinearY
      hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit hζValue
      hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
      γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb
  rcases hB1417 with ⟨L₀, gR, gRef, L, LrefExt, hCartanSmooth, hL₀Core, hgRCore, hgRefCore, hL, hLref, hCompact,
      hFred, hRefFred, hRefCoker, hRange, hRefRange, hIndex, hRefIndex,
      R, Rfull, hR, hRfull, hInverse, hRight, hLeft, bound, hBound, hBoundRange, hBoundFull, hWeakBoth⟩
  obtain ⟨_, hWeightSmooth, hWeightPositive, hWeightLift⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hPos (p : P) : 0 < S.weight p := (hWeightPositive p).1
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let val (T : Tensor 0) (p : P) : Z :=
    CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff (T p)
  have hReadX (x : X) :
      val (readX x) =ᵐ[μ] (fun p => S.weight p • (encX x).val.ofLp 0 p) := by
    have h := hPhysX x
    change (fun p : P => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) (readX x) p)
      =ᵐ[μ] (fun p => S.weight p • (encX x).val.ofLp 0 p) at h
    simpa only [val, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using h
  have hReadY (y : Y) :
      val (readY y) =ᵐ[μ] (fun p => S.weight p • y.val.ofLp 0 p) := by
    have h := hPhysY y
    change (fun p : P => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) (readY y) p)
      =ᵐ[μ] (fun p => S.weight p • (encY y).val.ofLp 0 p) at h
    rw [hEncY y] at h
    simpa only [val, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using h
  have hReadXAdd (x₁ x₂ : X) : readX (x₁ + x₂) = readX x₁ + readX x₂ := by
    simpa only [one_smul] using hLinearX x₁ x₂ 1
  have hReadXZero : readX 0 = 0 := by
    have h : readX 0 + readX 0 = readX 0 + 0 := by
      rw [← hReadXAdd 0 0, add_zero, add_zero]
    exact add_left_cancel h
  have hReadXSmul (c : ℝ) (x : X) : readX (c • x) = c • readX x := by
    simpa only [zero_add, hReadXZero] using hLinearX 0 x c
  obtain ⟨toZero, hToZero⟩ :=
    exists_proj0_clm μ
      (fun k => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 k)
      S.weight hPos
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref 0 2)
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref 0 0)
      (fun a => ⟨⟨⟨a.val.val, a.val.property.1,
        fun i => a.val.property.2 (Fin.castLE (by decide : 1 ≤ 3) i)⟩, a.property⟩, rfl⟩)
      X Y hY encX (fun x p => val (readX x) p)
      (fun x₁ x₂ p => by
        rw [hReadXAdd]
        exact (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff).map_add
          (readX x₁ p) (readX x₂ p))
      (fun c x p => by
        rw [hReadXSmul]
        exact (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff).map_smul
          c (readX x p))
      hReadX
  have hValInj (T U : Tensor 0) (p : P) (h : val T p = val U p) : T p 0 = U p 0 := by
    let I := CFCMetricReadout.originalFiberIsometry (V := AdjV) ad p coeff
    apply I.injective
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : Z => z.ofLp (Fin.elim0, i)) h
    change CovariantSobolev.metricFiberCoefficient ad (V := AdjV) coeff p
        (T p (fun j : Fin 0 => CovariantSobolev.metricFrame g p (Fin.elim0 j))) i =
      CovariantSobolev.metricFiberCoefficient ad (V := AdjV) coeff p
        (U p (fun j : Fin 0 => CovariantSobolev.metricFrame g p (Fin.elim0 j))) i at hi
    change CovariantSobolev.metricFiberCoefficient ad (V := AdjV) coeff p (T p 0) i =
      CovariantSobolev.metricFiberCoefficient ad (V := AdjV) coeff p (U p 0) i
    have h0 : (fun j : Fin 0 => CovariantSobolev.metricFrame g p (Fin.elim0 j)) = 0 := by
      funext j
      exact Fin.elim0 j
    rwa [h0] at hi
  have hReadXY (x : X) : ∀ᵐ p : P ∂μ, readY (toZero x) p 0 = readX x p 0 := by
    filter_upwards [hReadY (toZero x), hReadX x] with p hpY hpX
    apply hValInj (readY (toZero x)) (readX x) p
    change val (readY (toZero x)) p = S.weight p • (toZero x).val.ofLp 0 p at hpY
    change val (readX x) p = S.weight p • (encX x).val.ofLp 0 p at hpX
    rw [hpY, hpX, hToZero x]
    rfl
  refine ⟨L₀, gR, gRef, L, LrefExt, hCartanSmooth, hL₀Core, hgRCore, hgRefCore, hL, hLref, hCompact,
    hFred, hRefFred, hRefCoker, hRange, hRefRange, hIndex, hRefIndex,
    R, Rfull, hR, hRfull, hInverse, hRight, hLeft, bound, hBound, hBoundRange, hBoundFull,
    hWeakBoth, toZero, hToZero, ?_⟩
  clear hWeakBoth hBoundFull hBoundRange hBound bound hLeft hRight hInverse hR R hRefIndex hIndex
    hRefRange hRange hRefCoker hRefFred hFred hCompact hLref hgRefCore hgRCore hL₀Core hCartanSmooth
    LrefExt gRef hValInj hReadXSmul hReadXZero hReadXAdd hReadX hWeightPositive
    cR step hb hfInv fR hc color hFreqGap hFreqZero hGap hδ hγ γ hDiag hNativeGraph hι hRot TB ι
    readScalar freq b V H EndH EndR μb B Kb z₀ hν hζValue hUnit hPar hζ ζ hQy hQx Qref hCore ΔA
    model DA hAc Aactual Ac hAWeighted hAReal aH aRef A hTimeMeas hTime hRegion hDisj hOpen r
    region off cyl hLinearY hLinearX hPhysX
  have hNormY (u : Y) :
      val (fun p : P => (S.weight p)⁻¹ • readY u p) =ᵐ[μ] (fun p => u.val.ofLp 0 p) := by
    filter_upwards [hReadY u] with p hp
    change (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff)
      ((S.weight p)⁻¹ • readY u p) = u.val.ofLp 0 p
    rw [map_smul]
    change (S.weight p)⁻¹ • val (readY u) p = u.val.ofLp 0 p
    change val (readY u) p = S.weight p • u.val.ofLp 0 p at hp
    rw [hp, smul_smul, inv_mul_cancel₀ (hPos p).ne', one_smul]
  have hAGY55 :=
    OriginalASDClosedReferenceHasTheActualAmbientCompactGreenEquation.the_same_closed_native_reference_satisfies_green_for_every_ambient_compact_core_test
      S hGeom hFlat hRegular hFrames X Y hY encX encY readY hEncY hPhysY Nref hNref
  clear hFlat hRegular hEncY hPhysY hNref encY liftCore physicalCore
  intro a₀ s G chart U Zoff pc ec ρ Vc Mat EndA dir
  obtain ⟨w, hwDiff, hwRead, hwDeckZ, hwPos, _, _⟩ := hWeightLift s
  obtain ⟨_, _, _, Gamma, iGamma, hActual, hFromDeck, hCenter, hFree, _⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  letI : Fintype Gamma := iGamma
  have hGammaU (h : Gamma) : MapsTo (h.val.1 : Vc → Vc) U U := (hCenter h).2
  have hwDeckGamma (h : Gamma) (x : Vc) (hx : x ∈ U) : w (h.val.1 x) = w x := by
    obtain ⟨j, hj, _⟩ := hActual h
    rw [hj x]
    exact hwDeckZ j x hx
  clear hWeightLift hCenter hwDeckZ
  obtain ⟨_, _, hQuasi, _, hNeighborhood, _⟩ :=
    OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs.the_same_actual_cone_cover_preserves_the_native_measure_and_reciprocal_deck_read
      S hGeom s Gamma hActual hFromDeck a₀
  obtain ⟨gc, B, hConnB, hMetricB, hB1156⟩ :=
    OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
      S hGeom hWeightSmooth s w hwDiff hwPos hwRead
  obtain ⟨gram, lower, zero, hGram, hGramPos, hLower, hZero, hNativeRead⟩ :=
    abstract_cover_fields
      (U := U)
      (PosDef := Matrix.PosDef)
      (SmoothT := CovariantSobolev.SmoothTensor ad)
      (ReadT := fun (T : Tensor 0) (v : Vc → ad) =>
        ∀ z : Zoff, v z.val = chart.fiberIsometry z (T (pc z) 0))
      (LHS := fun (T : Tensor 0) (_ : Vc → ad) (z : Zoff) =>
        chart.fiberIsometry z (((S.weight (pc z))⁻¹) • Δref (fun p => S.weight p • T p) (pc z) 0))
      (Op := fun (g0 : Vc → Mat) (l0 : Fin 4 → Vc → EndA) (z0 : Vc → EndA) (v : Vc → ad) (z : Zoff) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv Mat Matrix.inv (g0 z.val)) i j) •
            fderiv ℝ (fun y => fderiv ℝ v y (dir j)) z.val (dir i)) +
          (∑ i : Fin 4, l0 i z.val (fderiv ℝ v z.val (dir i))) + z0 z.val (v z.val))
      hB1156
  clear hB1156 hMetricB hConnB gc B
  obtain ⟨hρDiff, hρPos, _, _⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hνPos (S.metricData.surfaceMetrics s)
  obtain ⟨hPcoverDeck, hB1419Local⟩ :=
    OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover.the_two_native_values_satisfy_the_same_inhomogeneous_reference_weak_equation_on_the_full_axis
      S hGeom s (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2) hWeightSmooth hPos
      Gamma hGammaU hActual hFromDeck hFree
      gram lower zero hGram hGramPos hLower hZero hNativeRead
  refine ⟨w, gram, lower, zero, Gamma, iGamma,
    hwDiff, hwPos, hwRead, hGram, hGramPos, hLower, hZero, hρDiff, hρPos,
    hGammaU, hActual, hFromDeck, hFree, hwDeckGamma, hNativeRead, hPcoverDeck, ?_⟩
  clear hPcoverDeck hρDiff hρPos hGram hGramPos hLower hZero hNativeRead hGammaU hActual hFromDeck
    hFree hWeightSmooth hFrames hGeom hνPos
  intro x₀ hx₀
  obtain ⟨Wc, hWcOpen, hx₀Wc, hWcComp, hWcSub, hWcDeck, hWcTarget⟩ := hNeighborhood x₀ hx₀
  refine ⟨Wc, hWcOpen, hx₀Wc, hWcComp, hWcSub, hWcDeck, hWcTarget, ?_⟩
  intro flat phys mZ y d x c fY v f
  have hSolveInverse : L d = y := (hRfull d).symm.trans (Rfull.apply_symm_apply y)
  have hSum : L₀ x + gR c = y := (hL d).symm.trans hSolveInverse
  have hfYEq : fY = Nref x := by
    dsimp only [fY]
    rw [sub_apply, ← hSum]
    abel
  let adjTest (u : Tensor 0) (p : P) := S.weight p • Δref (fun q => (S.weight q)⁻¹ • u q) p
  have hAmbientGreen :
      ∀ a : Core2,
        (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧
          ∀ p : P, p.val ∉ Kc → a.val.val p = 0) →
        let ξ : Tensor 0 := fun p : P => (S.weight p) ^ 2 • a.val.val p
        MemLp (val ξ) 2 μ ∧ MemLp (val (adjTest ξ)) 2 μ ∧
        (∫ p : P, inner ℝ (val (fun q => (S.weight q)⁻¹ • readY (toZero x) q) p)
            (val (adjTest ξ) p) ∂μ) =
          ∫ p : P, inner ℝ (val f p) (val ξ p) ∂μ := by
    rintro a ⟨Kc, hKc, haZero⟩ ξ
    obtain ⟨hξMem, hAdjMem, hEqAll⟩ := hAGY55 a Kc hKc haZero
    refine ⟨hξMem, hAdjMem, ?_⟩
    calc
      _ = ∫ p : P, inner ℝ ((encX x).val.ofLp 0 p) (val (adjTest ξ) p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hNormY (toZero x)] with p hp
        rw [hToZero x] at hp
        exact congrArg (fun z : Z => inner ℝ z (val (adjTest ξ) p)) hp
      _ = ∫ p : P, inner ℝ ((Nref x).val.ofLp 0 p) (val ξ p) ∂μ := hEqAll x
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hNormY fY] with p hp
        rw [← hfYEq]
        exact (congrArg (fun z : Z => inner ℝ z (val ξ p)) hp).symm
  obtain ⟨vG, fG, hvGRead', hfGRead, hvGFlat, hfGFlat, hEquiv, hTests⟩ :=
    hB1419Local a₀ Wc hWcOpen hWcComp hWcSub hWcDeck hWcTarget w hwDiff hwPos hwRead hwDeckGamma
      Y hY readY (toZero x) fY (hReadY (toZero x)) (hReadY fY) hAmbientGreen
  have hReadZFull :=
    hQuasi.ae (p := fun p : P => readY (toZero x) p 0 = readX x p 0) (hReadXY x)
  have hReadZ := ae_restrict_of_ae (s := (Subtype.val : Zoff → Vc) ⁻¹' Wc) hReadZFull
  have hvGRead : (fun z : Zoff => vG z.val) =ᵐ[mZ] fun z => chart.fiberIsometry z (v (pc z) 0) := by
    filter_upwards [hvGRead', hReadZ] with z hz hEq
    change vG z.val = chart.fiberIsometry z ((S.weight (pc z))⁻¹ • readY (toZero x) (pc z) 0) at hz
    change vG z.val = chart.fiberIsometry z ((S.weight (pc z))⁻¹ • readX x (pc z) 0)
    rw [hz, hEq]
  exact ⟨hfYEq, vG, fG, hvGRead, hfGRead, hvGFlat, hfGFlat, hEquiv,
    fun ξ h1 h2 h3 => hTests ξ ⟨h1, h2, h3⟩⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
