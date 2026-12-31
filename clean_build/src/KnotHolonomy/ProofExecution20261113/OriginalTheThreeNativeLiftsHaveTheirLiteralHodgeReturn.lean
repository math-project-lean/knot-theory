import KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralCommutatorRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDHighTargetIsDeterminedByItsActualZeroRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal Matrix
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false


open OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
open OriginalASDRegularSourcePRO002HigherNativeTargetReturn
open OriginalASDRegularSourcePRO002HigherHodgeWeightedJets

open KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralCommutatorRows
open private row0 row2 from
  KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralHodgeReturn

universe u

private theorem native_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let X := originalNativeSobolevSubmodule S
    let Y := fun n : ℕ => ASDLinearization.TargetSpace S.measure n
    let V := EuclideanSpace ℝ (Fin 12)
    ∀ (TY : Submodule ℝ (Y 1))
      (_hTY : (TY : Set (Y 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp V 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → V →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp V 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : Y 1)).1 0 q,(WithLp.ofLp (IY f : Y 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ k : ℕ, ∃ (R₀ : X 2 k →L[ℝ] X 0 k) (R₂ : X 2 k →L[ℝ] X 2 k),
      ∀ t : X 2 k, ∀ᵐ q ∂S.measure,
        let r := nativeFirstRows (preferredOrientationSign G q) (t.val 0 q)
        (R₀ t).val 0 q = row0 r ∧ (R₂ t).val 0 q = row2 r := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro X Y V TY hTY IY targetFrame hRead k
  have hX (p n : ℕ) :
      (X p n : Set (ASDDomains.JetSpace S.measure p n)) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p n :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p n
  obtain ⟨_,W,_,hW,_⟩ :=
    the_same_asd_closed_carriers_supply_their_fredholm_source_coordinates S hGeom
  obtain ⟨R,hR⟩ :=
    same_actual_all_order_hodge_rows_supply_the_original_high_target_return S hGeom
      (same_physical_selfdual_antisym_has_all_original_weighted_jet_rows S hGeom)
      TY hTY IY targetFrame hRead (k+1) (X 2 k) (hX 2 k) (W (k+1)) (hW (k+1))
  have hw (w : W (k+1)) :
      w.val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint (k+1) := by
    rw [← hW]
    exact w.property
  let P₀ : W (k+1) →L[ℝ] X 0 k :=
    ((actualOriginalTargetScalarJetProjection S (k+1)).comp (W (k+1)).subtypeL).codRestrict
      (X 0 k) (fun w => by
        change (WithLp.ofLp w.val).1 ∈ (X 0 k : Set (ASDDomains.JetSpace S.measure 0 k))
        rw [hX]
        exact actual_original_target_scalar_jet_mem_sobolev_set S (k+1) w.val (hw w))
  let P₂ : W (k+1) →L[ℝ] X 2 k :=
    ((actualOriginalTargetTwoFormJetProjection S (k+1)).comp (W (k+1)).subtypeL).codRestrict
      (X 2 k) (fun w => by
        change (WithLp.ofLp w.val).2 ∈ (X 2 k : Set (ASDDomains.JetSpace S.measure 2 k))
        rw [hX]
        exact actual_original_target_two_form_jet_mem_sobolev_set S (k+1) w.val (hw w))
  refine ⟨P₀.comp R,P₂.comp R,?_⟩
  intro t
  filter_upwards [hR t] with q hq
  exact ⟨congrArg row0 hq,congrArg row2 hq⟩


theorem three_lifts_and_return :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  P →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let X := originalNativeSobolevSubmodule S;
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val,x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let val := fun (p : ℕ) (a : Tensor p) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (a q);
    let φ := S.weight;
    let wPhys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k φ (enc p k x) a;
    let drift := fun (q : P) (v : Tan q) => (φ q)⁻¹ * mvfderiv (𝓡 4) φ q v;
    let s := preferredOrientationSign G;
    let d : ∀ q : P, Tan q →L[ℝ] ℝ := fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let cut := fun q : P => actualOriginalCutoffRows (s q)
      (fun i => d q (CovariantSobolev.metricFrame g q i));
    (∀ q, 0 < φ q) →
    ∀ (β : Tensor 1) (b : X 1 4), Phys 1 4 b β →
    let br := fun q : P => actualOriginalBracketRows (s q) (val 1 β q);
    ∀ M : ∀ p k : ℕ, X p k →L[ℝ] X (p+1) k,
      (∀ (p k : ℕ) (x : X p k) (a : Tensor p), wPhys p k x a →
        ∃ v : Tensor (p+1), wPhys (p+1) k (M p k x) v ∧
          ∀ᵐ q ∂μ, ∀ (t : Tan q) (z : Fin p → Tan q),
            v q (Fin.cons t z) = drift q t • a q z) →
    let Y := fun n : ℕ => ASDLinearization.TargetSpace S.measure n;
    let V := EuclideanSpace ℝ (Fin 12);
    ∀ (TY : Submodule ℝ (Y 1))
      (_hTY : (TY : Set (Y 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp V 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → V →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp V 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : Y 1)).1 0 q,(WithLp.ofLp (IY f : Y 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ k : ℕ, k < 3 →
      ∃ (D : X 1 (k+1) →L[ℝ] X 2 k) (C M' : X 1 k →L[ℝ] X 2 k)
        (R₀ : X 2 k →L[ℝ] X 0 k) (R₂ : X 2 k →L[ℝ] X 2 k),
        (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val 0 q = v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ,
          (WithLp.ofLp (nativeFirstRows (s q) ((C x).val 0 q))).1 = -(WithLp.ofLp (br q (x.val 0 q))).1 ∧
          (WithLp.ofLp (nativeFirstRows (s q) ((C x).val 0 q))).2 = (WithLp.ofLp (br q (x.val 0 q))).2) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ, nativeFirstRows (s q) ((M' x).val 0 q) = cut q (x.val 0 q)) ∧
        (∀ t : X 2 k, ∀ᵐ q ∂μ,
          (R₀ t).val 0 q = (WithLp.ofLp (nativeFirstRows (s q) (t.val 0 q))).1 ∧
          (R₂ t).val 0 q = (WithLp.ofLp (nativeFirstRows (s q) (t.val 0 q))).2) := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref μ ad Tan hGeom q₀ Tensor X enc Phys val φ wPhys drift s d cut
    hp β b hb br M hM Y V TY hTY IY targetFrame hRead k hk
  have hX (p l : ℕ) :
      (X p l : Set (ASDDomains.JetSpace μ p l)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p l :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p l
  obtain ⟨D,C,hD,hC,hdr⟩ := three_lifts S hGeom q₀ X hX hp β b hb M hM k (by omega)
  obtain ⟨R₀,R₂,hR⟩ := native_return S hGeom TY hTY IY targetFrame hRead k
  exact ⟨D,C,M 1 k,R₀,R₂,hD,hC,hdr,hR⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  P →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let X := originalNativeSobolevSubmodule S;
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val,x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let val := fun (p : ℕ) (a : Tensor p) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (a q);
    let φ := S.weight;
    let wPhys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k φ (enc p k x) a;
    let drift := fun (q : P) (v : Tan q) => (φ q)⁻¹ * mvfderiv (𝓡 4) φ q v;
    let s := preferredOrientationSign G;
    let d : ∀ q : P, Tan q →L[ℝ] ℝ := fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let cut := fun q : P => actualOriginalCutoffRows (s q)
      (fun i => d q (CovariantSobolev.metricFrame g q i));
    (∀ q, 0 < φ q) →
    ∀ (β : Tensor 1) (b : X 1 4), Phys 1 4 b β →
    let br := fun q : P => actualOriginalBracketRows (s q) (val 1 β q);
    ∀ M : ∀ p k : ℕ, X p k →L[ℝ] X (p+1) k,
      (∀ (p k : ℕ) (x : X p k) (a : Tensor p), wPhys p k x a →
        ∃ v : Tensor (p+1), wPhys (p+1) k (M p k x) v ∧
          ∀ᵐ q ∂μ, ∀ (t : Tan q) (z : Fin p → Tan q),
            v q (Fin.cons t z) = drift q t • a q z) →
    let Y := fun n : ℕ => ASDLinearization.TargetSpace S.measure n;
    let V := EuclideanSpace ℝ (Fin 12);
    ∀ (TY : Submodule ℝ (Y 1))
      (_hTY : (TY : Set (Y 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp V 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → V →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp V 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : Y 1)).1 0 q,(WithLp.ofLp (IY f : Y 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ k : ℕ, k < 3 →
      ∃ (D : X 1 (k+1) →L[ℝ] X 2 k) (C M' : X 1 k →L[ℝ] X 2 k)
        (R₀ : X 2 k →L[ℝ] X 0 k) (R₂ : X 2 k →L[ℝ] X 2 k),
        (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val 0 q = v.val (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ,
          (WithLp.ofLp (nativeFirstRows (s q) ((C x).val 0 q))).1 = -(WithLp.ofLp (br q (x.val 0 q))).1 ∧
          (WithLp.ofLp (nativeFirstRows (s q) ((C x).val 0 q))).2 = (WithLp.ofLp (br q (x.val 0 q))).2) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ, nativeFirstRows (s q) ((M' x).val 0 q) = cut q (x.val 0 q)) ∧
        (∀ t : X 2 k, ∀ᵐ q ∂μ,
          (R₀ t).val 0 q = (WithLp.ofLp (nativeFirstRows (s q) (t.val 0 q))).1 ∧
          (R₂ t).val 0 q = (WithLp.ofLp (nativeFirstRows (s q) (t.val 0 q))).2) := three_lifts_and_return.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralHodgeReturn
