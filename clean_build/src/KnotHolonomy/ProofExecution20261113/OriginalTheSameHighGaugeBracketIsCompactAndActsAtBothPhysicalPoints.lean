import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalExponentialHasTwoSimultaneousArrowsAtEveryHighInput
import KnotHolonomy.ProofExecution20261113.OriginalAllNativeOneFormsActCompactlyOnTheHigherGaugeSlot

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 82000
set_option maxHeartbeats 180000000
set_option synthInstance.maxHeartbeats 560000

attribute [local instance high] actualBothScalarGaugeBorel158
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.actualBothEndOperatorTopology158
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open private readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameHighGaugeBracketIsCompactAndActsAtBothPhysicalPoints

universe u

private theorem compact_column_with_scalar.{v₁, v₂}
    {U : Type v₁} {A : Type v₂}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (C : (U × ℝ) →L[ℝ] A →L[ℝ] A) (x : A)
    (T : U →L[ℝ] A) (hT : IsCompactOperator T)
    (hzero : ∀ u : U, C (u, 0) x = -T u) :
    IsCompactOperator (fun ξ => C ξ x) := by
  let L : ℝ →L[ℝ] A := (ContinuousLinearMap.id ℝ ℝ).smulRight (C (0, 1) x)
  have hL : IsCompactOperator L := isCompactOperator_of_locallyCompactSpace_rng L
  have hsum : (fun ξ => C ξ x) =
      -(T ∘ ContinuousLinearMap.fst ℝ U ℝ) + (L ∘ ContinuousLinearMap.snd ℝ U ℝ) := by
    funext ξ
    rcases ξ with ⟨u,c⟩
    have he : (u,c) = ((u,0) : U × ℝ) + c • ((0,1) : U × ℝ) := by
      ext <;> simp
    change C (u,c) x = -T u + c • C (0,1) x
    rw [he, map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, hzero]
  rw [hsum]
  exact (hT.comp_clm (ContinuousLinearMap.fst ℝ U ℝ)).neg.add
    (hL.comp_clm (ContinuousLinearMap.snd ℝ U ℝ))

theorem the_same_high_gauge_bracket_is_compact_and_acts_at_both_physical_points :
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
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let X := originalNativeSobolevSubmodule S;
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val, (Set.ext_iff.mp
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Ah := X 1 s;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
          (∀ p : P, ‖j p 0‖ = 1) → ∀ aH : Ah, Phys 1 s aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (s+1) z.1 (x - z.2 • cR) → Phys 1 s a y →
      ∃ b : Tensor 1, Phys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
    ∀ incl : Ah → S.Configuration, Continuous incl →
      (∀ (a : Ah) (t : Tensor 1), Phys 1 s a t → read (incl a) (β+t)) →
      let act := fun (ξ : X 0 (s+1) × ℝ) (a : Ah) => (NormedSpace.exp (H ξ) (a,1)).1;
      (∀ x : Ah, IsCompactOperator (fun ξ => bracket ξ x)) ∧
      ∀ (ξ : X 0 (s+1) × ℝ) (x y : Ah), ∃ u : S.Gauge,
        weakArrow S u (incl x) (incl (act ξ x)) ∧ weakArrow S u (incl y) (incl (act ξ y)) := by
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
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom hM hRegular
    Tensor Core coreJet X enc Phys s Ah β DA j hj hOrb hj0 aH haH
    endMap height domain R χ cR hcR dA bracket H hGrad hBracket hH read incl hi hIncl act
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S
  obtain ⟨⟨Mφ,hφ⟩,hBoth⟩ :=
    OriginalTheSamePhysicalExponentialHasTwoSimultaneousArrowsAtEveryHighInput.the_same_physical_exponential_has_two_simultaneous_arrows_at_every_high_input
      S hGeom hM hRegular X hX β DA j hj hOrb hj0 aH haH hcR dA bracket H
      hGrad hBracket hH incl hi hIncl
  refine ⟨?_,hBoth⟩
  obtain ⟨B,block,hBlock,hCompact,hPhysical⟩ :=
    OriginalAllNativeOneFormsActCompactlyOnTheHigherGaugeSlot.all_native_one_forms_act_compactly_on_the_higher_gauge_slot
      S hGeom (fun a => (hM.1 a).1) (fun a => (hM.1 a).2.2.2)
  have hReg :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  have hWeight := hReg.2.2.1
  let b := ASDDomains.coefficientBasis
  let V := ASDAdjoint.Fiber E
  let jread {p : ℕ} (t : Tensor p) :=
    CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) t
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q b
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = reads p q (T q) := by
    apply PiLp.ext
    intro a
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value]
    rfl
  let Plain := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a
  have hplain (p k : ℕ) (x : X p k) : ∃ t : Tensor p, Plain p k x t := by
    let t := realizingTensor E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x)
    refine ⟨t, ?_⟩
    change jread t =ᵐ[μ] (fun q => (1 : ℝ) • x.val.ofLp 0 q)
    exact ae_of_all _ fun q => (cfc_read t q).trans (readout_pointTensor E J g q p _)
  have hweighted (p k : ℕ) (x : X p k) (t : Tensor p) (ht : Plain p k x t) :
      Phys p k x (fun q => S.weight q • t q) := by
    change jread t =ᵐ[μ] (fun q => (1 : ℝ) • x.val.ofLp 0 q) at ht
    change jread (fun q => S.weight q • t q) =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q)
    filter_upwards [ht] with q hq
    rw [cfc_read, map_smul, ← cfc_read t q, hq, one_smul]
  have htransfer (x : Ah) (t : Tensor 1) (ht : Phys 1 s x t) :
      Plain 1 s (Mφ x) t := by
    change jread t =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at ht
    change jread t =ᵐ[μ] (fun q => (1 : ℝ) • (Mφ x).val.ofLp 0 q)
    filter_upwards [ht,hφ x] with q hq hmq
    rw [one_smul,hq,hmq]
  have hnegative (x y : Ah) (t : Tensor 1)
      (hx : Phys 1 s x (fun q => S.weight q • -(t q)))
      (hy : Plain 1 s y t) : x = -y := by
    change jread (fun q => S.weight q • -(t q)) =ᵐ[μ]
      (fun q => S.weight q • x.val.ofLp 0 q) at hx
    change jread t =ᵐ[μ] (fun q => (1 : ℝ) • y.val.ofLp 0 q) at hy
    have hv : x.val.ofLp 0 = (-y).val.ofLp 0 := by
      change x.val.ofLp 0 = -(y.val.ofLp 0)
      apply Lp.ext
      filter_upwards [hx,hy,Lp.coeFn_neg (y.val.ofLp 0)] with q hxq hyq hn
      change (-(y.val.ofLp 0)) q = -(y.val.ofLp 0 q) at hn
      rw [hn]
      apply smul_right_injective _ (hWeight q).1.ne'
      change S.weight q • x.val.ofLp 0 q = S.weight q • -(y.val.ofLp 0 q)
      rw [← hxq, cfc_read, map_smul, map_neg, ← cfc_read t q, hyq, one_smul]
    have he : enc 1 s x = enc 1 s (-y) :=
      AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 1 s hGeom.volume hv
    exact Subtype.ext (congrArg Subtype.val he)
  have brSwap (q : P) (u v : V q) :
      originalAdjointCommutator (E.Fiber q) u v = -originalAdjointCommutator (E.Fiber q) v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  have hsign (q : P) (u v : V q) :
      originalAdjointCommutator (E.Fiber q) (S.weight q • u) v =
        S.weight q • -originalAdjointCommutator (E.Fiber q) v u := by
    rw [brSwap, smul_neg]
    exact congrArg Neg.neg ((originalAdjointCommutatorFamily (E.Fiber q) v).map_smul (S.weight q) u)
  intro x
  refine compact_column_with_scalar bracket x (B (Mφ x)) (hCompact (Mφ x)) ?_
  intro u
  obtain ⟨v,hv⟩ := hplain 0 (s+1) u
  obtain ⟨a,ha⟩ := hplain 1 s x
  let t : Tensor 1 := fun q => S.weight q • a q
  have ht : Phys 1 s x t := hweighted 1 s x a ha
  let w : Tensor 0 := fun q => S.weight q • v q
  have hw : Phys 0 (s+1) u (w - (0 : ℝ) • cR) := by
    have hw0 : w - (0 : ℝ) • cR = w := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro z
      change w q z - (0 : ℝ) • cR q z = w q z
      exact (congrArg (fun a : V q => w q z - a) (zero_smul ℝ (cR q z))).trans (sub_zero _)
    rw [hw0]
    exact hweighted 0 (s+1) u v hv
  obtain ⟨r,hr,hval⟩ := hBracket (u,0) x w t hw ht
  have he : r = fun q => S.weight q • -(block t v q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro z
    have hz : z = ![z 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have heval : r q z = originalAdjointCommutator (E.Fiber q)
        (S.weight q • v q 0) (t q z) := by
      rw [hz]
      exact hval q (z 0)
    have hjoin : Fin.append z (0 : Fin 0 → Tan q) = z :=
      funext fun i => Fin.append_left z (0 : Fin 0 → Tan q) i
    have hb := hBlock t v q z 0
    rw [hjoin] at hb
    change r q z = S.weight q • -(block t v q z)
    rw [heval,hb,hsign]
  rw [he] at hr
  exact hnegative _ _ (block t v) hr (hPhysical (Mφ x) u t v (htransfer x t ht) hv)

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
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let X := originalNativeSobolevSubmodule S;
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val, (Set.ext_iff.mp
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Ah := X 1 s;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
          (∀ p : P, ‖j p 0‖ = 1) → ∀ aH : Ah, Phys 1 s aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (s+1) z.1 (x - z.2 • cR) → Phys 1 s a y →
      ∃ b : Tensor 1, Phys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
    ∀ incl : Ah → S.Configuration, Continuous incl →
      (∀ (a : Ah) (t : Tensor 1), Phys 1 s a t → read (incl a) (β+t)) →
      let act := fun (ξ : X 0 (s+1) × ℝ) (a : Ah) => (NormedSpace.exp (H ξ) (a,1)).1;
      (∀ x : Ah, IsCompactOperator (fun ξ => bracket ξ x)) ∧
      ∀ (ξ : X 0 (s+1) × ℝ) (x y : Ah), ∃ u : S.Gauge,
        weakArrow S u (incl x) (incl (act ξ x)) ∧ weakArrow S u (incl y) (incl (act ξ y)) := the_same_high_gauge_bracket_is_compact_and_acts_at_both_physical_points.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameHighGaugeBracketIsCompactAndActsAtBothPhysicalPoints
