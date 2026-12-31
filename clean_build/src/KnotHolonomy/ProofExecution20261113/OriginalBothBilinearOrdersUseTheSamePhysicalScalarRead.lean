import Mathlib.Analysis.Normed.Operator.Banach
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalOneNativeProductBoundControlsBothGaugeEnergies

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical Matrix
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalOneNativeProductBoundControlsBothGaugeEnergies


namespace KnotHolonomy.ProofExecution20261113.OriginalBothBilinearOrdersUseTheSamePhysicalScalarRead

universe u

private theorem lower_bilinears :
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
  let _ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let _Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let φ := S.weight;
  ∀ (ι : X 1 4 →L[ℝ] X 1 3) (j : X 0 5 →L[ℝ] X 0 4)
    (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q ∂μ, (ι a).val 0 q = φ q • a.val 0 q) →
    (∀ x : X 0 5, ∀ᵐ q ∂μ, (j x).val 0 q = φ q • x.val 0 q) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a) t ∧
        ∀ (q : P) (w : Tan q), t q ![w] = Br q (f q 0) (v q ![w])) →
  P →
  (∃ H : X 0 4 →L[ℝ] X 1 3 →L[ℝ] X 1 3, ∀ x a, ι (K x a) = H (j x) (ι a)) ∧
  ∀ a b : X 1 4, (∀ᵐ q ∂μ, b.val 0 q = φ q • a.val 0 q) →
  ∀ k : ℕ, k ≤ 3 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X 0 5) (w : X 0 k) (z : X 1 k),
      w.val 0 = (j x).val 0 → z.val 0 = (ι (K x a)).val 0 → ‖z‖ ≤ C * ‖w‖ := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Tensor enc Phys WPhys
    Br φ ι j K hι' hj' hK q₀
  have hι (a : X 1 4) : (fun q => (ι a).val 0 q) =ᵐ[μ] (fun q => φ q • a.val 0 q) := hι' a
  have hj (x : X 0 5) : (fun q => (j x).val 0 q) =ᵐ[μ] (fun q => φ q • x.val 0 q) := hj' x
  let b₀ := ASDDomains.coefficientBasis
  let val := fun (p : ℕ) (t : Tensor p) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b₀ (t q)
  let raw {p : ℕ} (t : Tensor p) :=
    CovariantWeakSobolev.weightedTensor ad g b₀ (fun _ => 1) t
  have cfc {p : ℕ} (t : Tensor p) : raw t = val p t := by
    funext q
    apply PiLp.ext
    intro i
    simp [raw,val,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value]
  have hPlain {p k : ℕ} (x : X p k) (t : Tensor p) :
      Phys p k x t ↔ (val p t) =ᵐ[μ] (fun q => x.val 0 q) := by
    change (raw t =ᵐ[μ] (fun q => (1:ℝ) • x.val 0 q)) ↔ _
    simp only [one_smul,cfc]
  have hWeight {p k : ℕ} (x : X p k) (t : Tensor p) :
      WPhys p k x t ↔ (val p t) =ᵐ[μ] (fun q => φ q • x.val 0 q) := by
    change (raw t =ᵐ[μ] (fun q => φ q • x.val 0 q)) ↔ _
    rw [cfc]
  have hX (p k : ℕ) :
      (X p k : Set (ASDDomains.JetSpace μ p k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  have swap (q : P) (u v : ASDAdjoint.Fiber E q) : Br q u v = -Br q v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  have chooseT (p k : ℕ) (x : X p k) : ∃ t : Tensor p, WPhys p k x t := by
    let t : Tensor p := fun q => pointTensorOfReadout E J g q p (φ q • x.val 0 q)
    exact ⟨t,(hWeight _ _).2 (ae_of_all μ fun q => readout_pointTensor E J g q p _)⟩
  have inj (k : ℕ) (u v : X 1 k) (h : u.val 0 = v.val 0) : u = v := by
    have hh : enc 1 k u = enc 1 k v :=
      AdjointZeroJetFaithfulness.zeroJetFaithfulGoal E J S.atlas g μ Aref Dref 1 k hGeom.volume h
    exact Subtype.ext (congrArg Subtype.val hh)
  constructor
  · obtain ⟨B,block,hblock,_,hB⟩ :=
      the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
        S hGeom q₀ X hX 1 0 3 4 3 le_rfl (by decide) le_rfl
    refine ⟨-B.flip,?_⟩
    intro x a
    obtain ⟨f,hf⟩ := chooseT 0 5 x
    obtain ⟨v,hv⟩ := chooseT 1 4 a
    obtain ⟨t,ht,hbr⟩ := hK x a f v hf hv
    have hf' : Phys 0 4 (j x) f :=
      (hPlain _ _).2 (((hWeight _ _).1 hf).trans (hj x).symm)
    have hv' : Phys 1 3 (ι a) v :=
      (hPlain _ _).2 (((hWeight _ _).1 hv).trans (hι a).symm)
    have ht' := ((hWeight _ _).1 ht).trans (hι (K x a)).symm
    have hw := (hPlain _ _).1 (hB (ι a) (j x) v f hv' hf')
    have he : t = -block v f := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro u
      have hu : u = ![u 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      have hb := hblock v f q ![u 0] 0
      have ha : Fin.append (![u 0] : Fin 1 → Tan q) (0 : Fin 0 → Tan q) = ![u 0] := by
        funext i
        fin_cases i
        rfl
      rw [ha] at hb
      change t q u = -(block v f q u)
      rw [hu,hbr,hb,swap q (f q 0)]
    apply inj 3
    change (ι (K x a)).val 0 = -(B (ι a) (j x)).val 0
    apply Lp.ext
    filter_upwards [ht',hw,Lp.coeFn_neg ((B (ι a) (j x)).val 0)] with q eq eq' hq
    rw [hq]
    change (ι (K x a)).val 0 q = -((B (ι a) (j x)).val 0 q)
    change val 1 t q = (ι (K x a)).val 0 q at eq
    change val 1 (block v f) q = (B (ι a) (j x)).val 0 q at eq'
    rw [← eq,← eq',he]
    exact map_neg (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b₀)
      (block v f q)
  · intro a b hb' k hk
    have hb : (fun q => b.val 0 q) =ᵐ[μ] (fun q => φ q • a.val 0 q) := hb'
    obtain ⟨B,block,hblock,_,hB⟩ :=
      the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
        S hGeom q₀ X hX 0 1 k 4 k le_rfl (by omega) le_rfl
    let L : X 0 k →L[ℝ] X 1 k := B.flip b
    refine ⟨‖L‖,norm_nonneg L,?_⟩
    intro x w z hw hz
    obtain ⟨f,hf⟩ := chooseT 0 5 x
    obtain ⟨v,hv⟩ := chooseT 1 4 a
    obtain ⟨t,ht,hbr⟩ := hK x a f v hf hv
    have hf' : Phys 0 k w f := by
      rw [hPlain,hw]
      exact ((hWeight _ _).1 hf).trans (hj x).symm
    have hv' : Phys 1 4 b v :=
      (hPlain _ _).2 (((hWeight _ _).1 hv).trans hb.symm)
    have hbt := (hPlain _ _).1 (hB w b f v hf' hv')
    have e : block f v = t := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro u
      have hu : u = ![u 0] := by
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        exact (congrArg u hi).trans (congrArg (![u 0] : Fin 1 → Tan q) hi.symm)
      have hb' := hblock f v q 0 ![u 0]
      have ha : Fin.append (0 : Fin 0 → Tan q) (![u 0] : Fin 1 → Tan q) = ![u 0] := by
        funext i
        fin_cases i
        rfl
      rw [ha] at hb'
      rw [hu,hb',hbr]
    have he : z = B w b := by
      apply inj
      rw [hz]
      rw [e] at hbt
      exact Lp.ext ((((hWeight _ _).1 ht).trans (hι (K x a)).symm).symm.trans hbt)
    rw [he]
    exact L.le_opNorm w

private theorem higher_bilinear :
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
  let _ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let _Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let _jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let _Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (j : X 0 5 →L[ℝ] X 0 4)
    (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ x : X 0 5, ∀ᵐ q ∂μ, (j x).val 0 q = φ q • x.val 0 q) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a) t ∧
        ∀ (q : P) (w : Tan q), t q ![w] = Br q (f q 0) (v q ![w])) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖K x‖ ≤ C * ‖j x‖ := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc Phys WPhys
    Br φ hReg j K hj hK
  let b₀ := ASDDomains.coefficientBasis
  let val := fun (p : ℕ) (t : Tensor p) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b₀ (t q)
  let raw {p : ℕ} (t : Tensor p) :=
    CovariantWeakSobolev.weightedTensor ad g b₀ (fun _ => 1) t
  have cfc {p : ℕ} (t : Tensor p) : raw t = val p t := by
    funext q
    apply PiLp.ext
    intro i
    simp [raw,val,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value]
  have hPlain {p k : ℕ} (x : X p k) (t : Tensor p) :
      Phys p k x t ↔ (val p t) =ᵐ[μ] (fun q => x.val 0 q) := by
    change (raw t =ᵐ[μ] (fun q => (1:ℝ) • x.val 0 q)) ↔ _
    simp only [one_smul,cfc]
  have hWeight {p k : ℕ} (x : X p k) (t : Tensor p) :
      WPhys p k x t ↔ (val p t) =ᵐ[μ] (fun q => φ q • x.val 0 q) := by
    change (raw t =ᵐ[μ] (fun q => φ q • x.val 0 q)) ↔ _
    rw [cfc]
  have hX (p k : ℕ) :
      (X p k : Set (ASDDomains.JetSpace μ p k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  have swap (q : P) (u v : ASDAdjoint.Fiber E q) : Br q u v = -Br q v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  have hLift :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hLift.2.1
  have hp (q : P) : φ q ≠ 0 := (hLift.2.2.1 q).1.ne'
  have hOrb : ASDDomains.OrbifoldScalar E S.atlas φ := by
    intro w
    obtain ⟨v,hv,hr,he,_⟩ := hLift.2.2.2 w
    exact ⟨v,hv,hr,he⟩
  have dense (p k : ℕ) :
      Dense {x : X p k | ∃ u : Core p k, x.val = jet p k u} := by
    intro x
    apply closure_subtype.mpr
    have hx : x.val ∈ closure (Set.range (jet p k)) := by
      change x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
      rw [← hX]
      exact x.property
    refine closure_mono ?_ hx
    rintro _ ⟨u,rfl⟩
    have hu : jet p k u ∈ (X p k : Set _) := by
      rw [hX]
      exact subset_closure (mem_range_self u)
    exact ⟨⟨jet p k u,hu⟩,⟨u,rfl⟩,rfl⟩
  have core {p k : ℕ} (u : Core p k) (x : X p k) (hx : x.val = jet p k u) :
      WPhys p k x (fun q => φ q • u.val.val q) := by
    have hu : Phys p k x u.val.val :=
      same_original_core_has_its_literal_unweighted_physical_realization S p k u (enc p k x) hx
    rw [hWeight]
    filter_upwards [(hPlain _ _).1 hu] with q hq
    change val p (fun q => φ q • u.val.val q) q = φ q • x.val 0 q
    change val p u.val.val q = x.val 0 q at hq
    rw [← hq]
    exact map_smul (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ad g q b₀) (φ q) (u.val.val q)
  obtain ⟨C,hC,H⟩ := native_product_bound S hGeom X hX
  refine ⟨C,hC,?_⟩
  intro x
  refine (K x).opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) ?_
  intro v
  have huNorm : Continuous (fun u : X 0 5 => ‖K u v‖) :=
    continuous_norm.comp (K.flip v).continuous
  have hjNorm : Continuous (fun u : X 0 5 => ‖j u‖) :=
    continuous_norm.comp j.continuous
  refine closure_minimal ?_
    (isClosed_le huNorm (((continuous_const (y := C)).mul hjNorm).mul
      (continuous_const (y := ‖v‖)))) (dense 0 5 x)
  rintro u ⟨b,hu⟩
  let f : Tensor 0 := fun q => φ q • b.val.val q
  have hf : CovariantSobolev.SmoothTensor ad f :=
    original_smooth_scalar_mul_tensor E J _ hφ 0 _ b.val.property.1
  have ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 f :=
    original_orbifold_scalar_mul_tensor E S.atlas _ hOrb 0 _ b.property
  have hw : WPhys 0 5 u f := core b u hu
  have hju : Phys 0 4 (j u) f := by
    have e : (fun q => (j u).val 0 q) =ᵐ[μ] fun q => φ q • u.val 0 q := hj u
    exact (hPlain _ _).2 (((hWeight _ _).1 hw).trans e.symm)
  change ‖K u v‖ ≤ C * ‖j u‖ * ‖v‖
  have haNorm : Continuous (fun a : X 1 4 => ‖K u a‖) :=
    continuous_norm.comp (K u).continuous
  refine closure_minimal ?_
    (isClosed_le haNorm
      ((continuous_const (y := C * ‖j u‖)).mul continuous_norm)) (dense 1 4 v)
  rintro a ⟨c,ha⟩
  obtain ⟨t,ht,hbr⟩ := hK u a f (fun q => φ q • c.val.val q) hw (core c a ha)
  let z := -(K u a)
  let w : Tensor 1 := fun q => (φ q)⁻¹ • (-(t q))
  have hwz : Phys 1 4 z w := by
    rw [hPlain]
    filter_upwards [(hWeight _ _).1 ht,Lp.coeFn_neg ((K u a).val 0)] with q eq hq
    change val 1 t q = φ q • (K u a).val 0 q at eq
    let r := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b₀
    change r ((φ q)⁻¹ • (-(t q))) = (-((K u a).val 0)) q
    change r (t q) = φ q • (K u a).val 0 q at eq
    rw [map_smul,map_neg,eq,smul_neg,inv_smul_smul₀ (hp q),hq]
    rfl
  have hwbr (q : P) (v : Fin 1 → Tan q) :
      w q v = Br q (c.val.val q v) (f q 0) := by
    have h : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hlin (s : ℝ) (a b : ASDAdjoint.Fiber E q) :
        Br q a (s • b) = s • Br q a b :=
      map_smul (originalAdjointCommutatorLinear (E.Fiber q) a) s b
    have h' : t q ![v 0] = Br q (f q 0) (φ q • c.val.val q ![v 0]) := hbr q (v 0)
    change (φ q)⁻¹ • (-(t q v)) = _
    rw [h,h',hlin,swap q (f q 0),smul_neg,inv_smul_smul₀ (hp q),neg_neg]
  have hn := (H c a z f hf ha ho ⟨w,hwz,hwbr⟩).1 (j u) hju
  change ‖K u a‖ ≤ C * ‖j u‖ * ‖a‖
  exact (norm_neg (K u a)).symm.le.trans hn

theorem both_bilinear_orders :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (ι : X 1 4 →L[ℝ] X 1 3) (j : X 0 5 →L[ℝ] X 0 4)
    (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q ∂μ, (ι a).val 0 q = φ q • a.val 0 q) →
    (∀ x : X 0 5, ∀ᵐ q ∂μ, (j x).val 0 q = φ q • x.val 0 q) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a) t ∧
        ∀ (q : P) (w : Tan q), t q ![w] = Br q (f q 0) (v q ![w])) →
  P →
  ((∃ H : X 0 4 →L[ℝ] X 1 3 →L[ℝ] X 1 3, ∀ x a, ι (K x a) = H (j x) (ι a)) ∧
  ∀ a b : X 1 4, (∀ᵐ q ∂μ, b.val 0 q = φ q • a.val 0 q) →
  ∀ k : ℕ, k ≤ 3 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X 0 5) (w : X 0 k) (z : X 1 k),
      w.val 0 = (j x).val 0 → z.val 0 = (ι (K x a)).val 0 → ‖z‖ ≤ C * ‖w‖) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖K x‖ ≤ C * ‖j x‖) := by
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
  intro E J g Aref Dref μ Tan hGeom X Tensor enc WPhys
    Br φ hReg ι j K hι hj hK q₀
  exact ⟨lower_bilinears S hGeom ι j K hι hj hK q₀,
    higher_bilinear S hGeom hReg j K hj hK⟩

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
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (ι : X 1 4 →L[ℝ] X 1 3) (j : X 0 5 →L[ℝ] X 0 4)
    (K : X 0 5 →L[ℝ] X 1 4 →L[ℝ] X 1 4),
    (∀ a : X 1 4, ∀ᵐ q ∂μ, (ι a).val 0 q = φ q • a.val 0 q) →
    (∀ x : X 0 5, ∀ᵐ q ∂μ, (j x).val 0 q = φ q • x.val 0 q) →
    (∀ (x : X 0 5) (a : X 1 4) (f : Tensor 0) (v : Tensor 1),
      WPhys 0 5 x f → WPhys 1 4 a v →
      ∃ t : Tensor 1, WPhys 1 4 (K x a) t ∧
        ∀ (q : P) (w : Tan q), t q ![w] = Br q (f q 0) (v q ![w])) →
  P →
  ((∃ H : X 0 4 →L[ℝ] X 1 3 →L[ℝ] X 1 3, ∀ x a, ι (K x a) = H (j x) (ι a)) ∧
  ∀ a b : X 1 4, (∀ᵐ q ∂μ, b.val 0 q = φ q • a.val 0 q) →
  ∀ k : ℕ, k ≤ 3 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X 0 5) (w : X 0 k) (z : X 1 k),
      w.val 0 = (j x).val 0 → z.val 0 = (ι (K x a)).val 0 → ‖z‖ ≤ C * ‖w‖) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖K x‖ ≤ C * ‖j x‖) := both_bilinear_orders.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothBilinearOrdersUseTheSamePhysicalScalarRead
