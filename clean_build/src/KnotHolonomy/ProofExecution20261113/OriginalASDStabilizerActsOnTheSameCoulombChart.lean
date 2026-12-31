import KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDStabilizerActsOnTheSameCoulombChart
universe u

open private first_metric_read_injective continuousGauge_ext_map from KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

private def SameCoulombChartContract : Prop :=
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
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  (let H := S.endGeometry;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    let EM := ASDWeightedGauge.EndModel;
    let EF := ASDWeightedGauge.EndFiber E;
    ∀ a : P,
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EF q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EF a).symmL ℝ q)) ∧
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EF a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EF q).symmL ℝ q))) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    ∀ ζ : Tensor 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : Tan q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ (region false) then Real.smoothTransition (readTime false q-2) else 0;
      let cR : Tensor 0 := fun q => χ q • ζ q;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
      ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
        (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
        let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
          ⟨x.val,by
            change x.val ∈ Native p k
            rw [← hX p k]
            exact x.property⟩;
        let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Sob := fun (p k : ℕ) => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
        let Ah := X 1 s;
        let Xh := WithLp 2 (X 0 (s+1) × ℝ);
        ∀ (q₀ : P) (A : S.Solution) (aRef : Tensor 1),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1)
            (fun _ => 1) A.val aRef →
          CovariantSobolev.SmoothTensor ad aRef →
          ∀ A_smooth : ASDConfiguration.SmoothSU2Connection E,
            A_smooth.val.val = ASDAdjoint.addToConnection E Aref aRef →
          let gm := ASDWeightedGauge.gaugeMap E S.endGeometry S.atlas g μ Aref S.nativeEnd s;
          let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ s
            J S.reference Dref S.nativeEnd (fun _ => 1);
          let Stab := {u : S.Gauge // inter u A.val A.val};
          let origPhys := fun (v : S.Configuration) (T : Tensor 1) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1) v T;
          let SameChart := fun (e : Ah → Sob 1 s) (read : Ah → Tensor 1) (incl : Ah → S.Configuration) =>
            (∀ x, (e x).val = x.val) ∧
            (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s
              S.weight (e x) (read x)) ∧
            (∀ x, origPhys (incl x) (aRef + read x));
          ∃ (one : Stab) (inv : Stab → Stab) (mul : Stab → Stab → Stab)
            (tab : Stab → (Ah ≃L[ℝ] Ah)),
            gm one.val = ASDWeightedGauge.ContinuousGauge.identity E ∧
            (∀ h, gm (inv h).val = ASDWeightedGauge.ContinuousGauge.inverse E (gm h.val)) ∧
            (∀ h k, gm (mul h k).val = ASDWeightedGauge.ContinuousGauge.compose E (gm h.val) (gm k.val)) ∧
            (∀ h, mul one h = h ∧ mul h one = h ∧ mul (inv h) h = one ∧ mul h (inv h) = one) ∧
            (∀ h k l, mul (mul h k) l = mul h (mul k l)) ∧
            tab one = ContinuousLinearEquiv.refl ℝ Ah ∧
            (∀ h, tab (inv h) = (tab h).symm) ∧
            (∀ h k x, tab (mul h k) x = tab h (tab k x)) ∧
            (∀ U : Set Ah, Equivalence (fun x y : U => ∃ h : Stab, tab h x.val = y.val)) ∧
            ∀ (e : Ah → Sob 1 s) (read : Ah → Tensor 1) (incl : Ah → S.Configuration),
              SameChart e read incl →
              (∀ (e' : Ah → Sob 1 s) (read' : Ah → Tensor 1) (incl' : Ah → S.Configuration),
                SameChart e' read' incl' →
                e = e' ∧ (∀ x, ∀ᵐ q ∂μ, read x q = read' x q) ∧ incl = incl') ∧
              (∀ (h : Stab) (x : Ah), ∀ᵐ q ∂μ, ∀ (v : Tan q) (t : E.Fiber q),
                ASDAdjoint.AdjointFiber.toEnd _ (read (tab h x) q ![v]) t =
                  (gm h.val).map q
                    (ASDAdjoint.AdjointFiber.toEnd _ (read x q ![v]) (((gm h.val).map q).symm t))) ∧
              (∀ (h : Stab) (x : Ah), inter h.val (incl x) (incl (tab h x)))

theorem the_original_stabilizer_group_acts_on_the_same_actual_coulomb_chart :
    SameCoulombChartContract := by
  classical
  intro K disk ν omega S G P
    E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off
    hGeom hRegular hPos hTan hAdj hEnd region readTime hOpen hDis hRegion hTime Tensor ζ hζ hζPar χ cR
    Jet Native Core coreJet X hX enc Phys s Sob Ah Xh q₀ A aRef hRef hRefSmooth A_smooth hAsmooth
    gm inter Stab origPhys SameChart
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  letI : MeasurableSpace P := borel P
  have hEnd1 (a : P) := (hEnd a).1
  have hm : 0 < s := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible

  -- Representatives with the same zeroth coefficient agree almost everywhere.
  let coord (T : Tensor 1) :=
    CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1) T
  let zer (k : ℕ) (a : Sob 1 k) :=
    ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 k a
  have readUnique {k : ℕ} {w : P → ℝ} {a : Sob 1 k} {T U : Tensor 1}
      (hT : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k w a T)
      (hU : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k w a U) :
      ∀ᵐ q ∂μ, T q = U q := by
    have h : coord T =ᵐ[μ] coord U := hT.trans hU.symm
    filter_upwards [h] with q hq
    apply first_metric_read_injective g ASDDomains.coefficientBasis q
    simpa only [coord, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hq
  have physUnique {k : ℕ} {w : P → ℝ} (hnz : ∀ q, w q ≠ 0) {a b : Sob 1 k}
      {T U : Tensor 1}
      (hT : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k w a T)
      (hU : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k w b U)
      (hEq : ∀ᵐ q ∂μ, T q = U q) : a = b := by
    apply AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 1 k hGeom.volume
    apply Lp.ext
    change (fun q => zer k a q) =ᵐ[μ] (fun q => zer k b q)
    have hT' : coord T =ᵐ[μ] (fun q => w q • zer k a q) := hT
    have hU' : coord U =ᵐ[μ] (fun q => w q • zer k b q) := hU
    filter_upwards [hT', hU', hEq] with q hqa hqb hq
    have hc : coord T q = coord U q := by
      change CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun _ => 1) T q = CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun _ => 1) U q
      simp only [CovariantWeakSobolev.weightedTensor, hq]
    have hScale : w q • zer k a q = w q • zer k b q :=
      hqa.symm.trans (hc.trans hqb)
    have hCancel := congrArg (fun z => (w q)⁻¹ • z) hScale
    simpa only [smul_smul, inv_mul_cancel₀ (hnz q), one_smul] using hCancel

  -- Restrict the literal positive-jet gauge operations to the stabilizer of A.
  obtain ⟨_, _, _, _, _, _, _, _, hFaith⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations
      S hGeom hTan hEnd1
  obtain ⟨oneG, invG, mulG, jet, hJet, hOne, hInv, hMul, hUnique, hZero, hDerInv, hDerMul, _⟩ :=
    OriginalASDNativeGaugeFirstJetAndOrbit.the_same_original_gauge_has_its_weak_first_leibniz_and_orbit_equivalence
      S hGeom hTan hEnd1
  change Function.Injective gm at hFaith
  change gm oneG = ASDWeightedGauge.ContinuousGauge.identity E at hOne
  change (∀ u, gm (invG u) = ASDWeightedGauge.ContinuousGauge.inverse E (gm u)) at hInv
  change (∀ u v, gm (mulG u v) = ASDWeightedGauge.ContinuousGauge.compose E (gm u) (gm v)) at hMul
  let W := ASDWeightedGauge.WeakJets E s
  let first (h : 0 < s) (T : W) (q : P) (v : Tan q) :=
    ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v))
  let eval (T : Tensor 1) (q : P) (v : Tan q) :=
    ASDAdjoint.AdjointFiber.toEnd _ (T q ![v])
  have word (q : P) (v : Tan q) : ![v] = (fun _ : Fin 1 => v) := by
    funext i
    fin_cases i
    rfl
  have mapOne (q : P) (t : E.Fiber q) : (gm oneG).map q t = t := by
    rw [hOne]
    rfl
  have mapOneSymm (q : P) (t : E.Fiber q) : ((gm oneG).map q).symm t = t := by
    rw [hOne]
    rfl
  have mapInvLeft (u : S.Gauge) (q : P) (t : E.Fiber q) :
      (gm (invG u)).map q ((gm u).map q t) = t := by
    rw [hInv]
    exact ((gm u).map q).symm_apply_apply t
  have mapInvRight (u : S.Gauge) (q : P) (t : E.Fiber q) :
      (gm u).map q ((gm (invG u)).map q t) = t := by
    rw [hInv]
    exact ((gm u).map q).apply_symm_apply t
  have mapMul (u v : S.Gauge) (q : P) (t : E.Fiber q) :
      (gm (mulG u v)).map q t = (gm u).map q ((gm v).map q t) := by
    rw [hMul]
    rfl
  have mapMulSymm (u v : S.Gauge) (q : P) (t : E.Fiber q) :
      ((gm (mulG u v)).map q).symm t = ((gm v).map q).symm (((gm u).map q).symm t) := by
    rw [hMul]
    rfl
  let FixedFirst (u : S.Gauge) : Prop :=
    ∀ᵐ q ∂μ, ∀ (v : Tan q) (t : E.Fiber q),
      first hm (jet u) q v t + eval aRef q v ((gm u).map q t) =
        (gm u).map q (eval aRef q v t)
  have toStab (u : S.Gauge) (hu : FixedFirst u) : inter u A.val A.val := by
    refine ⟨aRef, aRef, jet u, hRef, hRef, hJet u, hm, fun h => ?_⟩
    filter_upwards [hu] with q hq
    intro v t
    change first h (jet u) q v t +
      ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ : Fin 1 => v)) ((gm u).map q t) =
      (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ : Fin 1 => v)) t)
    simpa only [eval, word] using hq v t
  have fixed (u : Stab) : FixedFirst u.val := by
    obtain ⟨aa, bb, T, hA, hB, hT, _, hEq⟩ := u.property
    filter_upwards [hEq hm, hUnique hm u.val T hT, readUnique hA hRef, readUnique hB hRef]
      with q hq hqT ha hb
    intro v t
    have he := hq v t
    change first hm T q v t +
      ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ : Fin 1 => v)) ((gm u.val).map q t) =
      (gm u.val).map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ : Fin 1 => v)) t) at he
    rw [hqT v t, ha, hb] at he
    simpa only [eval, word] using he
  let one : Stab := ⟨oneG, toStab oneG (by
    filter_upwards [hZero hm] with q hq
    intro v t
    rw [show first hm (jet oneG) q v t = 0 from hq v t, mapOne, mapOne, zero_add])⟩
  let inv (u : Stab) : Stab := ⟨invG u.val, toStab _ (by
    filter_upwards [fixed u, hDerInv hm u.val] with q hq hqi
    intro v t
    let V := (gm (invG u.val)).map q
    let U := (gm u.val).map q
    let B := eval aRef q v
    have hu : first hm (jet u.val) q v (V t) + B (U (V t)) = U (B (V t)) := hq v (V t)
    rw [show U (V t) = t from mapInvRight u.val q t] at hu
    have hv := congrArg (fun x => V x) hu
    simp only [map_add, show ∀ x, V (U x) = x from mapInvLeft u.val q] at hv
    change first hm (jet (invG u.val)) q v t + B (V t) = V (B t)
    rw [show first hm (jet (invG u.val)) q v t = -(V (first hm (jet u.val) q v (V t)))
      from hqi v t, ← hv]
    abel)⟩
  let mul (u v : Stab) : Stab := ⟨mulG u.val v.val, toStab _ (by
    filter_upwards [fixed u, fixed v, hDerMul hm u.val v.val] with q hu hv hp
    intro a t
    let U := (gm u.val).map q
    let V := (gm v.val).map q
    let B := eval aRef q a
    change first hm (jet (mulG u.val v.val)) q a t + B ((gm (mulG u.val v.val)).map q t) =
      (gm (mulG u.val v.val)).map q (B t)
    rw [mapMul, mapMul, show first hm (jet (mulG u.val v.val)) q a t =
      first hm (jet u.val) q a (V t) + U (first hm (jet v.val) q a t) from hp a t]
    have h₁ : first hm (jet u.val) q a (V t) + B (U (V t)) = U (B (V t)) := hu a (V t)
    have h₂ : first hm (jet v.val) q a t + B (V t) = V (B t) := hv a t
    change (first hm (jet u.val) q a (V t) + U (first hm (jet v.val) q a t)) +
      B (U (V t)) = U (V (B t))
    rw [show (first hm (jet u.val) q a (V t) + U (first hm (jet v.val) q a t)) + B (U (V t)) =
      U (first hm (jet v.val) q a t) +
        (first hm (jet u.val) q a (V t) + B (U (V t))) by abel, h₁, ← map_add, h₂])⟩

  have stabExt (u v : Stab)
      (h : ∀ (q : P) (t : E.Fiber q), (gm u.val).map q t = (gm v.val).map q t) : u = v := by
    apply Subtype.ext
    apply hFaith
    apply continuousGauge_ext_map
    funext q
    apply ContinuousLinearEquiv.ext
    funext t
    exact h q t
  have laws (u : Stab) :
      mul one u = u ∧ mul u one = u ∧ mul (inv u) u = one ∧ mul u (inv u) = one := by
    refine ⟨stabExt _ _ ?_, stabExt _ _ ?_, stabExt _ _ ?_, stabExt _ _ ?_⟩
    · intro q t
      change (gm (mulG oneG u.val)).map q t = _
      rw [mapMul, mapOne]
    · intro q t
      change (gm (mulG u.val oneG)).map q t = _
      rw [mapMul, mapOne]
    · intro q t
      change (gm (mulG (invG u.val) u.val)).map q t = (gm oneG).map q t
      rw [mapMul, mapInvLeft, mapOne]
    · intro q t
      change (gm (mulG u.val (invG u.val))).map q t = (gm oneG).map q t
      rw [mapMul, mapInvRight, mapOne]
  have assoc (u v w : Stab) : mul (mul u v) w = mul u (mul v w) := by
    apply stabExt
    intro q t
    change (gm (mulG (mulG u.val v.val) w.val)).map q t =
      (gm (mulG u.val (mulG v.val w.val))).map q t
    simp only [mapMul]

  -- Keep AGY86's action and compare the two chart realizations a.e.
  have ch0 :=
    OriginalASDNativeStabilizerActsOnItsWeightedHighChart.the_original_weak_stabilizer_acts_on_the_same_weighted_high_chart
      S hGeom hRegular hPos hTan hAdj hEnd region readTime hOpen hDis hRegion hTime
      ζ hζ hζPar X hX q₀ A aRef hRef hRefSmooth A_smooth hAsmooth
  let chartEnc := Classical.choose ch0
  have ch1 := Classical.choose_spec ch0
  have ch2 := Classical.choose_spec ch1
  let chartRead := Classical.choose ch2
  have ch3 := Classical.choose_spec ch2
  have ch4 := Classical.choose_spec ch3
  have ch5 := Classical.choose_spec ch4
  have ch6 := Classical.choose_spec ch5
  let chartIncl := Classical.choose ch6
  have ch := Classical.choose_spec ch6
  let tab : Stab → (Ah ≃L[ℝ] Ah) := Classical.choose ch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have tabProps := Classical.choose_spec ch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have chart : SameChart (fun x => chartEnc x) chartRead chartIncl :=
    ⟨ch.1, ch.2.2.2.2.2.2.1, ch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have tabRead (u : Stab) (x : Ah) :
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (t : E.Fiber q),
        eval (chartRead (tab u x)) q v t =
          (gm u.val).map q (eval (chartRead x) q v (((gm u.val).map q).symm t)) :=
    tabProps.2.1 u x

  have chartEq (e e' : Ah → Sob 1 s) (r r' : Ah → Tensor 1) (i i' : Ah → S.Configuration)
      (hc : SameChart e r i) (hc' : SameChart e' r' i') :
      e = e' ∧ (∀ x, ∀ᵐ q ∂μ, r x q = r' x q) ∧ i = i' := by
    have he (x : Ah) : e x = e' x := Subtype.ext ((hc.1 x).trans (hc'.1 x).symm)
    have hr (x : Ah) : ∀ᵐ q ∂μ, r x q = r' x q := by
      have hp := hc'.2.1 x
      rw [← he x] at hp
      exact readUnique (hc.2.1 x) hp
    refine ⟨funext he, hr, funext (fun x => ?_)⟩
    apply physUnique (fun _ => one_ne_zero) (hc.2.2 x) (hc'.2.2 x)
    filter_upwards [hr x] with q hq
    exact congrArg (fun z => aRef q + z) hq

  have tabEq {x y : Ah} (h : ∀ᵐ q ∂μ, ∀ (v : Tan q) (t : E.Fiber q),
      eval (chartRead x) q v t = eval (chartRead y) q v t) : x = y := by
    have ht : ∀ᵐ q ∂μ, chartRead x q = chartRead y q := by
      filter_upwards [h] with q hq
      apply ContinuousMultilinearMap.ext
      intro vs
      have hv : ![vs 0] = vs := by
        funext i
        fin_cases i
        rfl
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      simpa only [eval, hv, ASDAdjoint.AdjointFiber.toEnd] using hq (vs 0) t
    have he := physUnique (fun q => ne_of_gt (hPos q).1) (chart.2.1 x) (chart.2.1 y) ht
    exact Subtype.ext ((chart.1 x).symm.trans ((congrArg Subtype.val he).trans (chart.1 y)))
  have tabOne : tab one = ContinuousLinearEquiv.refl ℝ Ah := by
    apply ContinuousLinearEquiv.ext
    funext x
    change tab one x = x
    apply tabEq
    filter_upwards [tabRead one x] with q hq
    intro v t
    have ht := hq v t
    change eval (chartRead (tab one x)) q v t =
      (gm oneG).map q (eval (chartRead x) q v (((gm oneG).map q).symm t)) at ht
    simpa only [mapOne, mapOneSymm] using ht
  have tabMul (u v : Stab) (x : Ah) : tab (mul u v) x = tab u (tab v x) := by
    apply tabEq
    filter_upwards [tabRead (mul u v) x, tabRead u (tab v x), tabRead v x] with q hm' hu hv
    intro a t
    have hl := hm' a t
    change eval (chartRead (tab (mul u v) x)) q a t =
      (gm (mulG u.val v.val)).map q
        (eval (chartRead x) q a (((gm (mulG u.val v.val)).map q).symm t)) at hl
    rw [mapMul, mapMulSymm] at hl
    rw [hu a t, hv a (((gm u.val).map q).symm t)]
    exact hl
  have tabInv (u : Stab) : tab (inv u) = (tab u).symm := by
    apply ContinuousLinearEquiv.ext
    funext x
    have h := tabMul (inv u) u ((tab u).symm x)
    rw [(laws u).2.2.1, tabOne, (tab u).apply_symm_apply] at h
    exact h.symm
  have equiv (U : Set Ah) : Equivalence (fun x y : U => ∃ u : Stab, tab u x.val = y.val) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨one, by rw [tabOne]; rfl⟩
    · intro x y h
      obtain ⟨u, hu⟩ := h
      exact ⟨inv u, by rw [tabInv, ← hu, (tab u).symm_apply_apply]⟩
    · intro x y z hxy hyz
      obtain ⟨u, hu⟩ := hxy
      obtain ⟨v, hv⟩ := hyz
      exact ⟨mul v u, (tabMul v u x.val).trans (by rw [hu, hv])⟩
  refine ⟨one, inv, mul, tab, hOne, (fun u => hInv u.val), (fun u v => hMul u.val v.val),
    laws, assoc, tabOne, tabInv, tabMul, equiv, ?_⟩
  intro e read incl hChart
  obtain ⟨_, hr, hi⟩ := chartEq e (fun x => chartEnc x) read chartRead incl chartIncl hChart chart
  refine ⟨fun e' read' incl' hc' => chartEq e e' read read' incl incl' hChart hc', ?_, ?_⟩
  · intro u x
    filter_upwards [tabRead u x, hr x, hr (tab u x)] with q hq hread htab
    intro v t
    rw [hread, htab]
    exact hq v t
  · intro u x
    rw [hi]
    exact tabProps.2.2 u x

end KnotHolonomy.ProofExecution20261113.OriginalASDStabilizerActsOnTheSameCoulombChart
