import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket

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
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open private selectCFCSlot selectCFCSlot_apply nativeBracketHasFixedCFCValue from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
open private pointTensorOfReadout readout_pointTensor originalTensorReadout_bijective from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

open private Z V bracketSlot bracketSlot_apply from
  KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
open KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal NNReal Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent

universe u

theorem physical_slot :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := G.ambientT2;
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
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let Realize := fun (θ : P → ℝ) (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k θ (enc p k x) t;
  ∀ (j : Tensor 0) (A : ∀ (p k : ℕ), X p k →L[ℝ] X p k),
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
    ∃ a : ∀ (p : ℕ), Tensor p → Tensor p,
      (∀ (p : ℕ) (x : Tensor p) (q : P) (v : Fin p → Tan q),
        a p x q v = Br q (x q v) (j q 0)) ∧
      (∀ (θ : P → ℝ) (p k : ℕ) (x : X p k), ∃ t : Tensor p, Realize θ p k x t) ∧
      (∀ (θ : P → ℝ) (p k : ℕ) (x : X p k) (t : Tensor p), Realize θ p k x t →
        Realize θ p k (A p k x) (a p t)) ∧
      (∀ (θ : P → ℝ), (∀ q, θ q ≠ 0) →
        ∀ (p k : ℕ) (x y : X p k) (t t' : Tensor p),
          Realize θ p k x t → Realize θ p k y t' → ((∀ᵐ q ∂μ, t q = t' q) ↔ x = y)) ∧
      (∀ (p h k : ℕ) (θ : P → ℝ) (ι : X p h →L[ℝ] X p k),
        (∀ x, ∀ᵐ q ∂μ, (ι x).val 0 q = θ q • x.val 0 q) →
          ∀ x, ι (A p h x) = A p k (ι x)) ∧
      let TanMap := Model 4 →L[ℝ] Model 4;
      let AdjMap := ad →L[ℝ] ad;
      (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
        (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
      (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
        (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
      ∀ (hj : CovariantSobolev.SmoothTensor ad j),
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
        (∀ q : P, ‖j q 0‖ = 1) →
        (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) →
        ∃ Anew : ∀ (p k : ℕ), X p k →L[ℝ] X p k,
          (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
            (Anew p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) ∧
          ∀ (p k : ℕ) (b : Core p k) (x : X p k), x.val = jet p k b →
            ∃ z : Core p k, (Anew p k x).val = jet p k z ∧
              ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc First
    Br CF Realize j A hA
  let d := ASDDomains.coefficientDimension
  let b₀ := ASDDomains.coefficientBasis
  let frame (q : P) := CovariantSobolev.metricFrame g q
  let V₀ := ASDAdjoint.Fiber E
  let B (q : P) : V₀ q →L[ℝ] V₀ q := by
    letI : FiniteDimensional ℝ (V₀ q) :=
      FiniteDimensional.of_injective (CF q).toLinearMap (CF q).injective
    let F := originalAdjointCommutatorLinear (E.Fiber q) (j q 0)
    let L : V₀ q →ₗ[ℝ] V₀ q :=
      { toFun := fun x => F x
        map_add' := fun x y => map_add F x y
        map_smul' := fun r x => map_smul F r x }
    exact -L.toContinuousLinearMap
  let a (p : ℕ) (x : Tensor p) : Tensor p :=
    fun q => (B q).compContinuousMultilinearMap (x q)
  have ha (p : ℕ) (x : Tensor p) (q : P) (v : Fin p → Tan q) :
      a p x q v = Br q (x q v) (j q 0) := by
    change -Br q (j q 0) (x q v) = _
    symm
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ (x q v)).comp (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)) -
      (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)).comp (ASDAdjoint.AdjointFiber.toEnd _ (x q v)) =
      -(_ - _)
    rw [neg_sub]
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
  have hr {θ : P → ℝ} {p k : ℕ} (x : X p k) (t : Tensor p) :
      Realize θ p k x t ↔ val p t =ᵐ[μ] (fun q => θ q • x.val 0 q) := by
    change (raw t =ᵐ[μ] (fun q => θ q • x.val 0 q)) ↔ _
    rw [cfc]
  have slot (p : ℕ) (x : Tensor p) (q : P) (α : Fin p → Fin 4) :
      selectCFCSlot d p 0 α (val p x q) = CF q (x q (fun i => frame q (α i))) := by
    apply PiLp.ext
    intro k
    simp only [selectCFCSlot_apply,val,CF,CFCMetricReadout.originalTensorReadout_full_value]
    rfl
  have cv (p : ℕ) (x : Tensor p) (q : P) :
      val p (a p x) q = bracketSlot p 0 (CF q (j q 0)) (val p x q) := by
    apply PiLp.ext
    intro i
    have he : selectCFCSlot d p 0 i.1 (val p (a p x) q) =
        originalModelCFCCommutator d b₀ (selectCFCSlot d p 0 i.1 (val p x q)) (CF q (j q 0)) := by
      rw [slot,slot,ha]
      exact nativeBracketHasFixedCFCValue E J d b₀ q _ _
    rw [bracketSlot_apply]
    exact congrArg (fun e : V => e i.2) he
  have inj {p k : ℕ} (u v : X p k) (h : u.val 0 = v.val 0) : u = v := by
    have hh : enc p k u = enc p k v :=
      AdjointZeroJetFaithfulness.zeroJetFaithfulGoal E J S.atlas g μ Aref Dref p k hGeom.volume h
    exact Subtype.ext (congrArg Subtype.val hh)
  refine ⟨a,ha,?_,?_,?_,?_,?_⟩
  · intro θ p k x
    let t : Tensor p := fun q => pointTensorOfReadout E J g q p (θ q • x.val 0 q)
    exact ⟨t,(hr _ _).2 (ae_of_all μ fun q => readout_pointTensor E J g q p _)⟩
  · intro θ p k x t ht
    rw [hr] at ht ⊢
    filter_upwards [ht,hA p k x 0] with q hq hq'
    change val p (a p t) q = θ q • (A p k x).val 0 q
    rw [cv,hq,hq',map_smul]
    rfl
  · intro θ hθ p k x y t t' ht ht'
    rw [hr] at ht ht'
    constructor
    · intro h
      apply inj
      apply Lp.ext
      filter_upwards [ht,ht',h] with q hx hy hq
      apply smul_right_injective (Z p 0) (hθ q)
      exact hx.symm.trans ((congrArg
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b₀) hq).trans hy)
    · rintro rfl
      filter_upwards [ht.trans ht'.symm] with q hq
      exact (originalTensorReadout_bijective E J g q p).1 hq
  · intro p h k θ ι hι x
    apply inj
    apply Lp.ext
    filter_upwards [hι (A p h x),hι x,hA p h x 0,hA p k (ι x) 0] with q hx hx' ha ha'
    rw [hx,ha',ha,hx',map_smul]
    rfl
  · intro TanMap AdjMap hTan hAdj hj ho hu hD
    obtain ⟨Anew,hSlots,hCore⟩ := all_native_slots S hGeom hTan hAdj j hj ho hu hD
    refine ⟨Anew,?_,hCore⟩
    intro p k x i
    filter_upwards [hSlots p k x i] with q hq
    rw [hq]
    apply PiLp.ext
    intro l
    exact (bracketSlot_apply p i.val (CF q (j q 0)) (x.val i q) l).symm

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := G.ambientT2;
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
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let Realize := fun (θ : P → ℝ) (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k θ (enc p k x) t;
  ∀ (j : Tensor 0) (A : ∀ (p k : ℕ), X p k →L[ℝ] X p k),
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
    ∃ a : ∀ (p : ℕ), Tensor p → Tensor p,
      (∀ (p : ℕ) (x : Tensor p) (q : P) (v : Fin p → Tan q),
        a p x q v = Br q (x q v) (j q 0)) ∧
      (∀ (θ : P → ℝ) (p k : ℕ) (x : X p k), ∃ t : Tensor p, Realize θ p k x t) ∧
      (∀ (θ : P → ℝ) (p k : ℕ) (x : X p k) (t : Tensor p), Realize θ p k x t →
        Realize θ p k (A p k x) (a p t)) ∧
      (∀ (θ : P → ℝ), (∀ q, θ q ≠ 0) →
        ∀ (p k : ℕ) (x y : X p k) (t t' : Tensor p),
          Realize θ p k x t → Realize θ p k y t' → ((∀ᵐ q ∂μ, t q = t' q) ↔ x = y)) ∧
      (∀ (p h k : ℕ) (θ : P → ℝ) (ι : X p h →L[ℝ] X p k),
        (∀ x, ∀ᵐ q ∂μ, (ι x).val 0 q = θ q • x.val 0 q) →
          ∀ x, ι (A p h x) = A p k (ι x)) ∧
      let TanMap := Model 4 →L[ℝ] Model 4;
      let AdjMap := ad →L[ℝ] ad;
      (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
        (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
      (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
        (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
      ∀ (hj : CovariantSobolev.SmoothTensor ad j),
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
        (∀ q : P, ‖j q 0‖ = 1) →
        (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) →
        ∃ Anew : ∀ (p k : ℕ), X p k →L[ℝ] X p k,
          (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
            (Anew p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) ∧
          ∀ (p k : ℕ) (b : Core p k) (x : X p k), x.val = jet p k b →
            ∃ z : Core p k, (Anew p k x).val = jet p k z ∧
              ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0) := physical_slot.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
