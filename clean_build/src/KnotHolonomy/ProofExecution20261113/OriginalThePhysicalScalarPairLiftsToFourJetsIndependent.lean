import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarPairLiftsToFourJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDActualNativeReferenceGradientAndCodifferential
open Module KnotHolonomy.Dots.Development.GaugeGeometry
open scoped MeasureTheory _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal NNReal Matrix
open private orderRankShift from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private inner_split norm_split_le from
  KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps
open KnotHolonomy.Dots.Development.ManifoldConnections

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarPairLiftsToFourJets

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarPairLiftsToFourJetsIndependent

universe u

private theorem scalar_rows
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
  let X := AdjointCoreSubspace.sobolevSubmodule S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
  let DSpace := ∀ k : ℕ, X 0 (k+1) →L[ℝ] X 1 k
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  let jet := fun (p k : ℕ) => ASDDomains.jetMap S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  ∃ D : DSpace,
    (∀ k, ‖D k‖ ≤ 1) ∧
    (∀ k (x : X 0 (k+1)), ‖x‖ ≤ ‖x.val 0‖ + ‖D k x‖) ∧
    (∀ k (x : X 0 (k+1)), ∀ᵐ q ∂S.measure,
      (D k x).val 0 q = x.val (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
    ∀ (a : Core 0 4) (x : X 0 4), x.val = jet 0 4 a →
      ∃ b : Core 1 3,
        b.val.val = (fun q : P => AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint
          S.metricData.metric S.nativeAdjoint.val a.val.val a.val.property.1 q) ∧
        (D 3 x).val = jet 1 3 b := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro X DSpace Core jet
  obtain ⟨D,_,hD,_,hcD,_,hd,_,_⟩ :=
    the_same_original_reference_first_derivatives_extend_and_compose_on_the_high_native_domain
      S hGeom X (AdjointCoreSubspace.sobolevSubmodule_carrier S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint)
  refine ⟨D 0,hD 0,?_,?_,hcD 0 3⟩
  · intro k x
    exact norm_split_le _ _ _
      (inner_split (X 0 (k+1)) (X 1 k) (D 0 k) (orderRankShift 0) (hd 0 k) x x)
  · intro k x
    filter_upwards [hd 0 k x 0] with q hq
    apply PiLp.ext
    intro i
    exact hq i

theorem scalar_rows_and_weight :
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
  let X : (p k : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p k) := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet (p k : ℕ) : Core p k → ASDDomains.JetSpace μ p k := ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys (p k : ℕ) (x : X p k) (t : Tensor p) : Prop :=
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  let φ : P → ℝ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref β))
    (aH : X 1 4), WPhys 1 4 aH β →
  let FirstA (t : Tensor 0) (h : CovariantSobolev.SmoothTensor ad t) : Tensor 1 :=
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val t h q;
  ∀ (ι : X 1 4 →L[ℝ] X 1 3)
    (d : X 0 5 →L[ℝ] X 1 4) (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q : P ∂μ, (ι a : X 1 3).val.ofLp (0 : Fin 4) q = φ q • a.val.ofLp (0 : Fin 5) q) →
    (∀ (u : Core 0 5) (x : X 0 5), x.val = jet 0 5 u →
      let f : Tensor 0 := fun q : P => φ q • u.val.val q;
      ∀ hf : CovariantSobolev.SmoothTensor ad f, WPhys 1 4 (d x : X 1 4) (FirstA f hf)) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a : X 1 4) t ∧
        ∀ (q : P) (w : Tan q), t q (![w] : Fin 1 → Tan q) = Br q (f q (0 : Fin 0 → Tan q)) (v q (![w] : Fin 1 → Tan q))) →
  ∃ D : (∀ k : ℕ, X 0 (k+1) →L[ℝ] X 1 k),
    (∀ k : ℕ, ‖D k‖ ≤ 1) ∧
    (∀ (k : ℕ) (x : X 0 (k+1)), ‖x‖ ≤ ‖x.val.ofLp (0 : Fin (k+1+1))‖ + ‖(D k x : X 1 k)‖) ∧
    (∀ (k : ℕ) (x : X 0 (k+1)), ∀ᵐ q : P ∂μ,
      (D k x : X 1 k).val.ofLp (0 : Fin (k+1)) q = x.val.ofLp (0 : Fin (k+1)).succ q) ∧
  ∃ j : X 0 5 →L[ℝ] X 0 4,
    (∀ x : X 0 5, ∀ᵐ q : P ∂μ, (j x : X 0 4).val.ofLp (0 : Fin 5) q = φ q • x.val.ofLp (0 : Fin 6) q) ∧
    (∀ x : X 0 5, D 3 (j x) = ι ((d x : X 1 4) + (K x aH : X 1 4))) := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys
    Br φ hReg β DA aH hβ FirstA ι d K hι hd hK
  obtain ⟨D,hD,hNorm,hRead,hCore⟩ := scalar_rows S hGeom
  refine ⟨D,hD,hNorm,hRead,?_⟩
  exact scalar_weight_gradient S hGeom hReg β DA aH hβ ι d K hι hd hK
    (D 3) hCore (hNorm 3)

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
  let X : (p k : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p k) := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet (p k : ℕ) : Core p k → ASDDomains.JetSpace μ p k := ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys (p k : ℕ) (x : X p k) (t : Tensor p) : Prop :=
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  let φ : P → ℝ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref β))
    (aH : X 1 4), WPhys 1 4 aH β →
  let FirstA (t : Tensor 0) (h : CovariantSobolev.SmoothTensor ad t) : Tensor 1 :=
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val t h q;
  ∀ (ι : X 1 4 →L[ℝ] X 1 3)
    (d : X 0 5 →L[ℝ] X 1 4) (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q : P ∂μ, (ι a : X 1 3).val.ofLp (0 : Fin 4) q = φ q • a.val.ofLp (0 : Fin 5) q) →
    (∀ (u : Core 0 5) (x : X 0 5), x.val = jet 0 5 u →
      let f : Tensor 0 := fun q : P => φ q • u.val.val q;
      ∀ hf : CovariantSobolev.SmoothTensor ad f, WPhys 1 4 (d x : X 1 4) (FirstA f hf)) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a : X 1 4) t ∧
        ∀ (q : P) (w : Tan q), t q (![w] : Fin 1 → Tan q) = Br q (f q (0 : Fin 0 → Tan q)) (v q (![w] : Fin 1 → Tan q))) →
  ∃ D : (∀ k : ℕ, X 0 (k+1) →L[ℝ] X 1 k),
    (∀ k : ℕ, ‖D k‖ ≤ 1) ∧
    (∀ (k : ℕ) (x : X 0 (k+1)), ‖x‖ ≤ ‖x.val.ofLp (0 : Fin (k+1+1))‖ + ‖(D k x : X 1 k)‖) ∧
    (∀ (k : ℕ) (x : X 0 (k+1)), ∀ᵐ q : P ∂μ,
      (D k x : X 1 k).val.ofLp (0 : Fin (k+1)) q = x.val.ofLp (0 : Fin (k+1)).succ q) ∧
  ∃ j : X 0 5 →L[ℝ] X 0 4,
    (∀ x : X 0 5, ∀ᵐ q : P ∂μ, (j x : X 0 4).val.ofLp (0 : Fin 5) q = φ q • x.val.ofLp (0 : Fin 6) q) ∧
    (∀ x : X 0 5, D 3 (j x) = ι ((d x : X 1 4) + (K x aH : X 1 4))) := scalar_rows_and_weight.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarPairLiftsToFourJetsIndependent
