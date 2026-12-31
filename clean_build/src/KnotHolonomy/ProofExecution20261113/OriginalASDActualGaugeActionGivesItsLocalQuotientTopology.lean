import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology

universe u v

def expectedType : Prop :=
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
  S.GeometryConditions →
  let H := S.endGeometry;
  let m := S.order;
  let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1);
  ASDWeightedGauge.OriginalActionGoal E H S.atlas g μ m J S.reference Dref S.nativeEnd →
  let X := ↥(AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 1 (m-1));
  let sols := ASDClosedGraph.IsSolution E J S.atlas g μ S.reference Dref m (fun _ => 1);
  let mkQ : S.Solution → S.ModuliCoequalizer := Quot.mk _;
  ∃ (enc : X ≃ₜ S.Configuration) (act : S.Gauge → S.Configuration → S.Configuration)
    (L : S.Gauge → X →L[ℝ] X),
    (∀ x : X, (enc x).val = x.val) ∧
    (∀ (u : S.Gauge) (a b : S.Configuration), inter u a b ↔ act u a = b) ∧
    (∀ (u : S.Gauge) (x : X),
      enc.symm (act u (enc x)) = L u x + enc.symm (act u (enc 0))) ∧
    (∀ u : S.Gauge, Continuous (act u)) ∧
    (ASDWeightedGauge.OrbitEquivalenceGoal E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1) →
     ASDWeightedGauge.ASDInvariantGoal E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1) →
     IsOpenMap mkQ ∧
     ∀ (base : S.Solution) (Ah : Type v) [NormedAddCommGroup Ah] [NormedSpace ℝ Ah]
       (incl : Ah → S.Configuration) (Coulomb : Ah → Prop)
       (U : Set Ah) (ret : Ah → Ah),
       let Stab := {h : S.Gauge // inter h base.val base.val};
       ∀ tab : Stab → Ah → Ah,
       let ActualSol := fun x : Ah => sols (incl x);
       let Slice := {x : Ah // x ∈ U ∧ Coulomb x ∧ ActualSol x};
       let RS := fun a b : Slice => ∃ h : Stab, tab h a.val = b.val;
       Continuous incl → incl 0 = base.val → IsOpen U → (0 : Ah) ∈ U →
       ContinuousOn ret U → MapsTo ret U U →
       (∀ x ∈ U, ActualSol x → Coulomb (ret x) ∧ ActualSol (ret x) ∧
         S.Equivalent (incl x) (incl (ret x)) ∧ (Coulomb x → ret x = x)) →
       (∀ (a : Ah), a ∈ U → ∀ (ha : ActualSol a) (ε : ℝ), 0 < ε →
         ∃ N : Set S.Solution, IsOpen N ∧ (⟨incl a,ha⟩ : S.Solution) ∈ N ∧
           ∀ b ∈ N, ∃ c : Ah, c ∈ U ∧ ‖c-a‖ < ε ∧ ActualSol c ∧ S.Equivalent b.val (incl c)) →
       (∀ a b : Slice, S.Equivalent (incl a.val) (incl b.val) ↔ RS a b) →
       ∃ (Wq : Set S.ModuliCoequalizer), IsOpen Wq ∧ mkQ base ∈ Wq ∧
         ∃ e : ↥Wq ≃ₜ Quot RS,
           ∀ a ∈ U, ∀ ha : ActualSol a,
             ∃ (hw : mkQ (⟨incl a,ha⟩ : S.Solution) ∈ Wq) (b : Slice),
               b.val = ret a ∧ e ⟨mkQ (⟨incl a,ha⟩ : S.Solution),hw⟩ = Quot.mk RS b)

private theorem quotEq {Y : Type*} {r : Y → Y → Prop} (hr : Equivalence r) {a b : Y} :
    Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro hab
    exact hr.eqvGen_iff.mp (Quot.eqvGen_exact hab)
  · exact Quot.sound

private theorem openOriginalQuot {Y : Type*} [TopologicalSpace Y] {r : Y → Y → Prop}
    (hr : Equivalence r)
    (move : ∀ a b, r a b → ∃ f : Y → Y, Continuous f ∧ f a = b ∧ ∀ x, r x (f x)) :
    IsOpenMap (Quot.mk r) := by
  intro U hU
  apply (isQuotientMap_quot_mk.isOpen_preimage).mp
  refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
  rcases ha with ⟨b, hb, hbq⟩
  obtain ⟨f, hf, hfa, hfrel⟩ := move a b (hr.symm ((quotEq hr).mp hbq))
  apply Filter.mem_of_superset ((hU.preimage hf).mem_nhds (show f a ∈ U from hfa ▸ hb))
  intro x hx
  exact ⟨f x, hx, Quot.sound (hr.symm (hfrel x))⟩

private theorem localOriginalQuot {B : Type*} [TopologicalSpace B] (sol : B → Prop)
    (r : B → B → Prop) (hr : Equivalence r)
    (base : {b : B // sol b})
    {Ah : Type*} [NormedAddCommGroup Ah] (incl : Ah → B)
    (Coulomb : Ah → Prop) (U : Set Ah) (ret : Ah → Ah)
    (RS : {a : Ah // a ∈ U ∧ Coulomb a ∧ sol (incl a)} →
      {a : Ah // a ∈ U ∧ Coulomb a ∧ sol (incl a)} → Prop)
    (hOpen : IsOpenMap (Quot.mk (fun a b : {b : B // sol b} => r a.val b.val)))
    (hIncl : Continuous incl) (hBase : incl 0 = base.val) (hU : (0 : Ah) ∈ U)
    (hRet : ContinuousOn ret U) (hMaps : MapsTo ret U U)
    (hFix : ∀ a ∈ U, sol (incl a) → Coulomb (ret a) ∧ sol (incl (ret a)) ∧
      r (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a))
    (hNear : ∀ a ∈ U, ∀ (ha : sol (incl a)) (ε : ℝ), 0 < ε →
      ∃ N : Set {b : B // sol b}, IsOpen N ∧ (⟨incl a, ha⟩ : {b : B // sol b}) ∈ N ∧
        ∀ b ∈ N, ∃ c : Ah, c ∈ U ∧ ‖c - a‖ < ε ∧ sol (incl c) ∧ r b.val (incl c))
    (hOrbit : ∀ a b, r (incl a.val) (incl b.val) ↔ RS a b) :
    let Y := {b : B // sol b}
    let q : Y → Quot (fun a b : Y => r a.val b.val) := Quot.mk _
    ∃ Wq : Set (Quot (fun a b : Y => r a.val b.val)), IsOpen Wq ∧ q base ∈ Wq ∧
      ∃ e : ↥Wq ≃ₜ Quot RS, ∀ a ∈ U, ∀ ha : sol (incl a),
        ∃ (hw : q ⟨incl a, ha⟩ ∈ Wq) (b : {a : Ah // a ∈ U ∧ Coulomb a ∧ sol (incl a)}),
          b.val = ret a ∧ e ⟨q ⟨incl a, ha⟩, hw⟩ = Quot.mk RS b := by
  intro Y q
  let Local := {a : Ah // a ∈ U ∧ sol (incl a)}
  let Slice := {a : Ah // a ∈ U ∧ Coulomb a ∧ sol (incl a)}
  let AsSol : Local → Y := fun a => ⟨incl a.val, a.property.2⟩
  let forget : Slice → Local := fun a => ⟨a.val, a.property.1, a.property.2.2⟩
  let Bq := Set.range (q ∘ AsSol)
  have he : Equivalence (fun a b : Y => r a.val b.val) :=
    ⟨fun a => hr.refl a.val, fun h => hr.symm h, fun h₁ h₂ => hr.trans h₁ h₂⟩
  have hq : ∀ {a b : Y}, q a = q b ↔ r a.val b.val := fun {_ _} => quotEq he
  have hBq : IsOpen Bq := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y ⟨a, rfl⟩
    obtain ⟨N, hNo, haN, hN⟩ := hNear a.val a.property.1 a.property.2 1 one_pos
    apply Filter.mem_of_superset ((hOpen _ hNo).mem_nhds
      (show q (AsSol a) ∈ q '' N from ⟨AsSol a, haN, rfl⟩))
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, _, hsc, hec⟩ := hN b hb
    exact ⟨⟨c, hc, hsc⟩, (hq.mpr hec).symm⟩
  have hBaseSol : sol (incl 0) := hBase.symm ▸ base.property
  have hBaseMem : q base ∈ Bq :=
    ⟨⟨0, hU, hBaseSol⟩, congrArg q (Subtype.ext hBase)⟩
  let recover : Local → Slice := fun a =>
    ⟨ret a.val, hMaps a.property.1, (hFix a.val a.property.1 a.property.2).1,
      (hFix a.val a.property.1 a.property.2).2.1⟩
  have hRecover : Continuous recover := by
    apply Continuous.subtype_mk
    exact hRet.comp_continuous continuous_subtype_val (fun a => a.property.1)
  let oneSlice : Slice → ↥Bq := fun a =>
    ⟨q (AsSol (forget a)), ⟨forget a, rfl⟩⟩
  have hQCont : Continuous q := isQuotientMap_quot_mk.continuous
  have hOne : Continuous oneSlice :=
    (hQCont.comp ((hIncl.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  have hWell : ∀ a b : Slice, RS a b → oneSlice a = oneSlice b := by
    intro a b hab
    exact Subtype.ext (hq.mpr ((hOrbit a b).mpr hab))
  let F : Quot RS → ↥Bq := Quot.lift oneSlice hWell
  have hF : Continuous F :=
    isQuotientMap_quot_mk.continuous_iff.mpr hOne
  have hReturn (a : Local) : q (AsSol a) = (oneSlice (recover a)).val :=
    hq.mpr (hFix a.val a.property.1 a.property.2).2.2.1
  have hInj : Injective F := by
    intro a b
    induction a using Quot.inductionOn with
    | _ a =>
      induction b using Quot.inductionOn with
      | _ b =>
        intro hab
        exact Quot.sound ((hOrbit a b).mp (hq.mp (congrArg Subtype.val hab)))
  have hSurj : Surjective F := by
    rintro ⟨y, ⟨a, rfl⟩⟩
    exact ⟨Quot.mk RS (recover a), Subtype.ext (hReturn a).symm⟩
  have hOF : IsOpenMap F := by
    intro V hV
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y ⟨b, hb, rfl⟩
    induction b using Quot.inductionOn with
    | _ b =>
      let O : Set Local := (fun c => Quot.mk RS (recover c)) ⁻¹' V
      have hO : IsOpen O := hV.preimage (isQuotientMap_quot_mk.continuous.comp hRecover)
      have hFixb : recover (forget b) = b :=
        Subtype.ext ((hFix b.val b.property.1 b.property.2.2).2.2.2 b.property.2.1)
      have hbO : forget b ∈ O := by
        change Quot.mk RS (recover (forget b)) ∈ V
        rw [hFixb]
        exact hb
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hbO)
      obtain ⟨N, hNo, hNb, hN⟩ := hNear b.val b.property.1 b.property.2.2 ε hε
      have hL : IsOpen (Subtype.val ⁻¹' (q '' N) : Set ↥Bq) :=
        (hOpen _ hNo).preimage continuous_subtype_val
      apply Filter.mem_of_superset (hL.mem_nhds
        (show F (Quot.mk RS b) ∈ (Subtype.val ⁻¹' (q '' N) : Set ↥Bq) from
          ⟨AsSol (forget b), hNb, rfl⟩))
      intro z hz
      obtain ⟨d, hd, hdq⟩ := hz
      obtain ⟨c, hc, hcd, hcs, hEq⟩ := hN d hd
      let a : Local := ⟨c, hc, hcs⟩
      have ha : a ∈ O := hBall (show a ∈ Metric.ball (forget b) ε from by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        exact hcd)
      refine ⟨Quot.mk RS (recover a), ha, Subtype.ext ?_⟩
      exact (hReturn a).symm.trans ((hq.mpr hEq).symm.trans hdq)
  let ef : Quot RS ≃ₜ ↥Bq :=
    (Equiv.ofBijective F ⟨hInj, hSurj⟩).toHomeomorphOfContinuousOpen hF hOF
  refine ⟨Bq, hBq, hBaseMem, ef.symm, ?_⟩
  intro a ha hsa
  let x : Local := ⟨a, ha, hsa⟩
  refine ⟨⟨x, rfl⟩, recover x, rfl, ?_⟩
  apply ef.injective
  exact (ef.apply_symm_apply _).trans (Subtype.ext (hReturn x))

private theorem linearFromSeparateFiberLimits {P X V : Type*} [MeasurableSpace P]
    (μ : Measure P) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (r : X →L[ℝ] Lp V p μ)
    (f : X → X)
    (hAdd : ∀ x y, f (x + y) = f x + f y)
    (hSMul : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (hGraph : ∀ (w : ℕ → X) (x y : X),
      (∀ᵐ q ∂μ, Tendsto (fun n => r (w n) q) atTop (𝓝 (r x q))) →
      (∀ᵐ q ∂μ, Tendsto (fun n => r (f (w n)) q) atTop (𝓝 (r y q))) →
      y = f x) :
    ∃ L : X →L[ℝ] X, ∀ x, L x = f x := by
  let fl : X →ₗ[ℝ] X := ⟨⟨f, hAdd⟩, hSMul⟩
  have hf : Continuous fl := by
    apply fl.continuous_of_seq_closed_graph
    intro w x y hw hy
    have hx := (r.continuous.tendsto x).comp hw
    have hy' := (r.continuous.tendsto y).comp hy
    obtain ⟨ns, hns, hnx⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
    obtain ⟨ms, hms, hmy⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hy'.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
    exact hGraph (w ∘ ns ∘ ms) x y
      (hnx.mono fun _ hq => hq.comp hms.tendsto_atTop) hmy
  exact ⟨⟨fl, hf⟩, fun _ => rfl⟩

private theorem affineFromFiberTests {P X V : Type*} [MeasurableSpace P]
    (μ : Measure P) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (r : X →L[ℝ] Lp V p μ) (hr : Injective r)
    {I F : P → Type*} [∀ q, NormedAddCommGroup (F q)] [∀ q, NormedSpace ℝ (F q)]
    (Uin Uout : ∀ q, I q → V →L[ℝ] F q)
    (hSep : ∀ q, ∀ z w : V, (∀ t, Uout q t z = Uout q t w) → z = w)
    (a : X → X) (deriv : ∀ q, I q → F q)
    (hAct : ∀ x, ∀ᵐ q ∂μ, ∀ t,
      deriv q t + Uout q t (r (a x) q) = Uin q t (r x q)) :
    ∃ L : X →L[ℝ] X, ∀ x, a x = L x + a 0 := by
  let f : X → X := fun x => a x - a 0
  have rSub (x y : X) : ⇑(r (x - y)) =ᵐ[μ] ⇑(r x) - ⇑(r y) := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have rAdd (x y : X) : ⇑(r (x + y)) =ᵐ[μ] ⇑(r x) + ⇑(r y) := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  have rSmul (c : ℝ) (x : X) : ⇑(r (c • x)) =ᵐ[μ] c • ⇑(r x) := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  have rZero : ⇑(r 0) =ᵐ[μ] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero V p μ
  have hf (x : X) : ∀ᵐ q ∂μ, ∀ t, Uout q t (r (f x) q) = Uin q t (r x q) := by
    filter_upwards [hAct x, hAct 0, rSub (a x) (a 0), rZero] with q hq hx0 hsub hz
    intro t
    change r (f x) q = r (a x) q - r (a 0) q at hsub
    change r 0 q = 0 at hz
    calc
      _ = Uout q t (r (a x) q) - Uout q t (r (a 0) q) := by rw [hsub, map_sub]
      _ = (deriv q t + Uout q t (r (a x) q)) -
          (deriv q t + Uout q t (r (a 0) q)) := by abel
      _ = _ := by rw [hq t, hx0 t, hz, map_zero, sub_zero]
  have hAdd (x y : X) : f (x + y) = f x + f y := by
    apply hr
    apply Lp.ext
    filter_upwards [hf (x + y), hf x, hf y, rAdd x y, rAdd (f x) (f y)]
      with q hxy hx hy hin hout
    apply hSep q
    intro t
    change r (x + y) q = r x q + r y q at hin
    change r (f x + f y) q = r (f x) q + r (f y) q at hout
    rw [hxy t, hin, hout, map_add, map_add, hx t, hy t]
  have hSMul (c : ℝ) (x : X) : f (c • x) = c • f x := by
    apply hr
    apply Lp.ext
    filter_upwards [hf (c • x), hf x, rSmul c x, rSmul c (f x)] with q hcx hx hin hout
    apply hSep q
    intro t
    change r (c • x) q = c • r x q at hin
    change r (c • f x) q = c • r (f x) q at hout
    rw [hcx t, hin, hout, map_smul, map_smul, hx t]
  obtain ⟨L, hL⟩ := linearFromSeparateFiberLimits μ r f hAdd hSMul (by
    intro w x y hx hy
    apply hr
    apply Lp.ext
    filter_upwards [hx, hy, hf x, ae_all_iff.mpr (fun n => hf (w n))]
      with q hxq hyq hfxq hwq
    apply hSep q
    intro t
    have hIn := ((Uin q t).continuous.tendsto (r x q)).comp hxq
    have hOut := ((Uout q t).continuous.tendsto (r y q)).comp hyq
    rw [hfxq t]
    apply tendsto_nhds_unique hOut
    exact hIn.congr (fun n => (hwq n t).symm))
  refine ⟨L, fun x => ?_⟩
  rw [hL]
  exact (sub_add_cancel (a x) (a 0)).symm

open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private first_metric_read_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

set_option linter.style.haveILetI false in
set_option synthInstance.maxHeartbeats 1400000 in
set_option maxHeartbeats 9000000 in
theorem the_same_original_weak_gauge_action_is_affine_and_gives_its_local_quotient :
    expectedType.{u,v} := by
  classical
  intro K disk ν omega S G P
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
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hGeo H m inter hAction X sols mkQ
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeo.order_admissible
  let M := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 1 (m - 1)
  have hCarrier := AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 1 (m - 1)
  let enc : X ≃ₜ S.Configuration := Homeomorph.setCongr hCarrier
  have hClosed : IsClosed (M : Set (ASDDomains.JetSpace μ 1 (m - 1))) := by
    rw [hCarrier]
    exact isClosed_closure
  letI : CompleteSpace X := completeSpace_coe_iff_isComplete.mpr hClosed.isComplete
  let r := (PiLp.proj (𝕜 := ℝ) (p := 2)
    _ (0 : Fin ((m - 1) + 1))).comp M.subtypeL
  have hRead (x : X) : r x = ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 (m - 1) (enc x) := rfl
  have hr : Injective r := by
    intro x y hxy
    apply enc.injective
    apply AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 1 (m-1) hGeo.volume
    exact (hRead x).symm.trans (hxy.trans (hRead y))
  let act : S.Gauge → S.Configuration → S.Configuration := fun u a =>
    Classical.choose (hAction hGeo.order_admissible u a)
  have hAct (u : S.Gauge) (a b : S.Configuration) : inter u a b ↔ act u a = b := by
    obtain ⟨he, hu⟩ := Classical.choose_spec (hAction hGeo.order_admissible u a)
    exact ⟨fun h => (hu b h).symm, fun h => h ▸ he⟩

  choose jet hJet hStored hPhys using
    OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
      S hGeo 1 (m - 1)
  let invRead := fun q : P => pointTensorOfReadout E J g q 1
  let orig (a : S.Configuration) : ASDAdjoint.CovariantTensor E 1 :=
    fun q => (jet a).val 0 q
  have hOrig (a : S.Configuration) (q : P) :
      orig a q = invRead q ((ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 (m - 1) a) q) := by
    have he := hJet a 0 q
    change (jet a).val 0 q = invRead q ((a.val.ofLp 0) q)
    rw [← he]
    change (jet a).val 0 q = pointTensorOfReadout E J g q 1
      (CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun _ => 1) ((jet a).val 0) q)
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using
      (pointTensor_readout E J g q 1 ((jet a).val 0 q)).symm
  have hRepresentative (a : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1)
      (hT : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
        (fun _ => 1) a T) :
      ∀ᵐ q ∂μ, T q = orig a q := by
    have hh := hPhys a (fun _ => 1)
    filter_upwards [hT, hh] with q hq hq'
    apply first_metric_read_injective g ASDDomains.coefficientBasis q
    have he := hq.trans hq'.symm
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul,
      Pi.smul_apply, one_smul, orig] using he
  let W := ASDWeightedGauge.WeakJets E m
  let Realizes (u : S.Gauge) (T : W) :=
    ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T
  have hExistD (u : S.Gauge) : ∃ T : W, Realizes u T := by
    obtain ⟨_, _, T, _, _, hT, _, _⟩ :=
      (hAct u (enc 0) (act u (enc 0))).mpr rfl
    exact ⟨T, hT⟩
  choose first hFirst using hExistD
  let i : Fin m := ⟨0, hm⟩
  have hFirstUnique (u : S.Gauge) (T : W) (hT : Realizes u T) :
      ∀ᵐ q ∂μ, T i.succ q = first u i.succ q := by
    have h₁ := hT.2.2 i
    have h₂ := (hFirst u).2.2 i
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    have eq : CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) (p := 1) g ASDWeightedGauge.endCoefficientBasis
        (fun _ => 1) (T i.succ) q =
      CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) (p := 1) g ASDWeightedGauge.endCoefficientBasis
        (fun _ => 1) (first u i.succ) q := hq₁.trans hq₂.symm
    apply first_metric_read_injective g ASDWeightedGauge.endCoefficientBasis q
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using eq

  have hAffine (u : S.Gauge) :
      ∃ L : X →L[ℝ] X, ∀ x : X,
        enc.symm (act u (enc x)) = L x + enc.symm (act u (enc 0)) := by
    let a : X → X := fun x => enc.symm (act u (enc x))
    let V := EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension)
    let I (q : P) := TangentSpace (𝓡 4) q × E.Fiber q
    let evalIn (q : P) (t : I q) : V →L[ℝ] E.Fiber q :=
      LinearMap.toContinuousLinearMap
      { toFun := fun z => u.val.1.map q
          (ASDAdjoint.AdjointFiber.toEnd _ (invRead q z (fun _ => t.1)) t.2)
        map_add' := by
          intro x y
          simp only [map_add, add_apply]
          change u.val.1.map q
              (ASDAdjoint.AdjointFiber.toEnd _ (invRead q x (fun _ => t.1)) t.2 +
                ASDAdjoint.AdjointFiber.toEnd _ (invRead q y (fun _ => t.1)) t.2) = _
          exact map_add _ _ _
        map_smul' := by
          intro c x
          simp only [map_smul, smul_apply]
          change u.val.1.map q ((algebraMap ℝ ℂ) c •
              ASDAdjoint.AdjointFiber.toEnd _ (invRead q x (fun _ => t.1)) t.2) = _
          rw [map_smul]
          exact IsScalarTower.algebraMap_smul ℂ c _ }
    let evalOut (q : P) (t : I q) : V →L[ℝ] E.Fiber q :=
      LinearMap.toContinuousLinearMap
      { toFun := fun z =>
          ASDAdjoint.AdjointFiber.toEnd _ (invRead q z (fun _ => t.1)) (u.val.1.map q t.2)
        map_add' := by
          intro x y
          simp only [map_add, add_apply]
          rfl
        map_smul' := by
          intro c x
          simp only [map_smul, smul_apply]
          change (algebraMap ℝ ℂ) c • ASDAdjoint.AdjointFiber.toEnd _
            (invRead q x (fun _ => t.1)) (u.val.1.map q t.2) = _
          exact IsScalarTower.algebraMap_smul ℂ c _ }
    have hSep (q : P) (z w : V) (he : ∀ t, evalOut q t z = evalOut q t w) : z = w := by
      apply (invRead q).injective
      apply ContinuousMultilinearMap.ext
      intro v
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      obtain ⟨s', rfl⟩ := (u.val.1.map q).surjective s
      have hv : v = fun _ : Fin 1 => v 0 := by
        funext j
        exact congrArg v (Subsingleton.elim j 0)
      rw [hv]
      exact he (v 0, s')
    let d (q : P) (t : I q) : E.Fiber q :=
      ASDAdjoint.FrobeniusEnd.toEnd _ (first u i.succ q (fun _ => t.1)) t.2
    have hEq (x : X) : ∀ᵐ q ∂μ, ∀ t,
        d q t + evalOut q t (r (a x) q) = evalIn q t (r x q) := by
      obtain ⟨A, B, T, hA, hB, hT, _, hEq⟩ := (hAct u (enc x) (act u (enc x))).mpr rfl
      filter_upwards [hEq hm, hRepresentative (enc x) A hA,
        hRepresentative (act u (enc x)) B hB, hFirstUnique u T hT]
        with q hq hAq hBq hTq
      rintro ⟨t, s⟩
      have hb : enc (a x) = act u (enc x) := enc.apply_symm_apply _
      have hIn : invRead q (r x q) = orig (enc x) q := by
        rw [hRead, ← hOrig]
      have hOut : invRead q (r (a x) q) = orig (act u (enc x)) q := by
        rw [hRead, hb, ← hOrig]
      change d q (t,s) + ASDAdjoint.AdjointFiber.toEnd _
          (invRead q (r (a x) q) (fun _ => t)) (u.val.1.map q s) =
        u.val.1.map q (ASDAdjoint.AdjointFiber.toEnd _ (invRead q (r x q) (fun _ => t)) s)
      rw [hIn, hOut]
      have he := hq t s
      change ASDAdjoint.FrobeniusEnd.toEnd _ (T i.succ q (fun _ => t)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (B q (fun _ => t)) (u.val.1.map q s) =
        u.val.1.map q (ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t)) s) at he
      rw [hTq, hAq, hBq] at he
      exact he
    exact affineFromFiberTests μ r hr evalIn evalOut hSep a d hEq
  choose L hL using hAffine

  have hCont (u : S.Gauge) : Continuous (act u) := by
    have hDecomp : act u = enc ∘ (fun x : X => L u x + enc.symm (act u (enc 0))) ∘ enc.symm := by
      funext a
      change act u a = enc (L u (enc.symm a) + enc.symm (act u (enc 0)))
      rw [← hL, enc.apply_symm_apply, enc.apply_symm_apply]
    rw [hDecomp]
    exact enc.continuous.comp (((L u).continuous.add continuous_const).comp enc.symm.continuous)
  refine ⟨enc, act, L, fun _ => rfl, hAct, hL, hCont, ?_⟩
  intro horbit hinvar
  have he : Equivalence S.Equivalent := horbit
  have hs : Equivalence (fun a b : S.Solution => S.Equivalent a.val b.val) :=
    ⟨fun a => he.refl a.val, fun h => he.symm h, fun h₁ h₂ => he.trans h₁ h₂⟩
  have hOpen : IsOpenMap mkQ := openOriginalQuot hs (by
    intro a b hab
    obtain ⟨u, hu⟩ := hab
    have hh (c : S.Solution) : S.Equivalent c.val (act u c.val) :=
      ⟨u, (hAct u c.val (act u c.val)).mpr rfl⟩
    let f : S.Solution → S.Solution := fun c =>
      ⟨act u c.val, (hinvar _ _ (hh c)).mp c.property⟩
    exact ⟨f, ((hCont u).comp continuous_subtype_val).subtype_mk _,
      Subtype.ext ((hAct u a.val b.val).mp hu), hh⟩)
  refine ⟨hOpen, ?_⟩
  intro base Ah _ _ incl Coulomb U ret Stab tab ActualSol Slice RS
    hIncl hBase _ hU hRet hMaps hFix hNear hSlice
  exact localOriginalQuot sols S.Equivalent he base incl Coulomb U ret RS hOpen
    hIncl hBase hU hRet hMaps hFix hNear hSlice

end KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
