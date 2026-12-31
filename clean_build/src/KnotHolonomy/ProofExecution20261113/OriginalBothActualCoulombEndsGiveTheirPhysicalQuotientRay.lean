import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalReducerWeightTwoSuppliesItsActualQuotientRay
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness

noncomputable section
open Set Filter TopologicalSpace Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualBothRayBorel165
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombEndsGiveTheirPhysicalQuotientRay
universe u v

local instance (priority := high) actualBothRayTopology165
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] :
    IsTopologicalRing ((A × ℝ) →L[ℝ] (A × ℝ)) := inferInstance

open private exponentialIntertwinesContinuousEvaluation from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

open private squareKeepsRadius from KnotHolonomy.ProofExecution20261113.OriginalReducerWeightTwoSuppliesItsActualQuotientRay

private theorem undoPhysicalExponential
    {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (H : Z →L[ℝ] ((A × ℝ) →L[ℝ] (A × ℝ)))
    (hH : ∀ z p, (H z p).2 = 0) (z : Z) (a : A) :
    let action := fun (t : Z) (b : A) => (NormedSpace.exp (H t) (b,1)).1
    Continuous (action (-z)) ∧ action (-z) (action z a) = a := by
  intro action
  have hE : (ContinuousLinearMap.snd ℝ A ℝ).comp (H z) =
      (0 : ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ A ℝ) := by
    apply ContinuousLinearMap.ext
    exact hH z
  have hlast : (NormedSpace.exp (H z) (a,1)).2 = 1 := by
    have h := exponentialIntertwinesContinuousEvaluation
      (ContinuousLinearMap.snd ℝ A ℝ) (H z) (0 : ℝ →L[ℝ] ℝ) hE (a,1)
    rw [NormedSpace.exp_zero] at h
    exact h
  have hpair : (action z a,(1 : ℝ)) = NormedSpace.exp (H z) (a,1) :=
    Prod.ext rfl hlast.symm
  have input : Continuous (fun b : A => (b,(1 : ℝ))) := continuous_id.prodMk continuous_const
  refine ⟨((NormedSpace.exp (H (-z))).continuous.comp input).fst, ?_⟩
  change (NormedSpace.exp (H (-z)) (action z a,1)).1 = a
  rw [hpair,map_neg]
  have hmul : NormedSpace.exp (-(H z)) * NormedSpace.exp (H z) = 1 := by
    letI : NormedAlgebra ℚ ((A × ℝ) →L[ℝ] (A × ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (H z)).neg_left,
      neg_add_cancel,NormedSpace.exp_zero]
  exact congrArg (fun D : (A × ℝ) →L[ℝ] (A × ℝ) => (D (a,1)).1) hmul

private theorem openFromOneSubsequence {B : Type*} [TopologicalSpace B]
    [FirstCountableTopology B] (X : Set B) (b : B) (Good : B → Prop)
    (hit : ∀ y : ℕ → B, (∀ i, y i ∈ X) → Tendsto y atTop (𝓝 b) → ∃ i, Good (y i)) :
    ∃ N : Set B, IsOpen N ∧ b ∈ N ∧ ∀ c ∈ X, c ∈ N → Good c := by
  classical
  let Bad := {c : B | c ∈ X ∧ ¬Good c}
  refine ⟨(closure Bad)ᶜ,isClosed_closure.isOpen_compl,?_,?_⟩
  · intro hb
    obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hb
    obtain ⟨i,hi⟩ := hit y (fun n => (hy n).1) ht
    exact (hy i).2 hi
  · intro c hc hn
    by_contra h
    exact hn (subset_closure (show c ∈ Bad from ⟨hc,h⟩))

private theorem oneDiskNearEveryActualPoint
    {B A : Type*} [TopologicalSpace B] [FirstCountableTopology B]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (X : Set B) (base : ↥X) (E : B → B → Prop) (he : Equivalence E)
    (hc : IsClosed {p : B × B | E p.1 p.2})
    (hsat : ∀ a ∈ X, ∀ b, E a b → b ∈ X)
    (move : ∀ a b, E a b → ∃ f : B → B, Continuous f ∧ f a = b ∧ ∀ c, E c (f c))
    (incl : A → B) (hi : Continuous incl) (hbase : incl 0 = base.val)
    (Ua : Set A) (ho : IsOpen Ua) (hz : (0 : A) ∈ Ua)
    (ret : A → A) (hr : ContinuousOn ret Ua) (hr0 : ret 0 = 0)
    (hrE : ∀ a, E (incl a) (incl (ret a)))
    (back : ∀ a, ∃ f : A → A, Continuous f ∧ f (ret a) = a ∧ ∀ b, E (incl b) (incl (f b)))
    (lift : ∀ y : ℕ → ↥X, Tendsto y atTop (𝓝 base) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ℕ → A, Tendsto a atTop (𝓝 0) ∧
        ∀ n, E (y (φ n)).val (incl (a n)))
    (ε : NNReal) (hε : 0 < ε)
    (κ : A →L[ℝ] ℂ) (ξ : ℂ → A)
    (hξ : ContinuousOn ξ {z | ‖z‖₊ < ε}) (hξ0 : ξ 0 = 0)
    (recov : ∀ a ∈ Ua, incl a ∈ X → ξ (κ (ret a)) = ret a)
    (turn : ∀ (w : ℂ), ‖w‖ = 1 → ∀ z : ℂ, ‖z‖₊ < ε →
      E (incl (ξ z)) (incl (ξ (w^2 * z))))
    (matchAt : ∀ a ∈ Ua, incl a ∈ X → ∀ z : ℂ, ‖z‖₊ < ε →
      E (incl (ξ z)) (incl (ret a)) → ∃ w : ℂ, ‖w‖ = 1 ∧ ξ (w^2 * z) = ret a) :
    ∃ ε' : NNReal, 0 < ε' ∧ ε' < ε ∧
      let U' := {a : A | a ∈ Ua ∧ ‖κ (ret a)‖₊ < ε'}
      IsOpen U' ∧ (0 : A) ∈ U' ∧
      ∀ a ∈ U', ∀ (ha : incl a ∈ X) (d : ℝ), 0 < d →
        ∃ N : Set ↥X, IsOpen N ∧ (⟨incl a,ha⟩ : ↥X) ∈ N ∧
          ∀ b ∈ N, ∃ c : A, c ∈ U' ∧ ‖c-a‖ < d ∧ incl c ∈ X ∧ E b.val (incl c) := by
  classical
  let W := fun r : NNReal => {a : A | a ∈ Ua ∧ ‖κ (ret a)‖₊ < r}
  have hw (r) : IsOpen (W r) := by
    have hf : ContinuousOn (fun a => ‖κ (ret a)‖₊) Ua :=
      (κ.continuous.comp_continuousOn hr).nnnorm
    exact hf.isOpen_inter_preimage ho (show IsOpen (Iio r) from isOpen_Iio)
  have hw0 (r : NNReal) (h : 0 < r) : 0 ∈ W r :=
    ⟨hz, by rwa [hr0,map_zero,nnnorm_zero]⟩
  obtain ⟨r,hrp,hre⟩ := exists_between hε
  let K := Metric.closedBall (0 : ℂ) (r : ℝ)
  have hk (z : ℂ) : z ∈ K ↔ ‖z‖₊ ≤ r := by
    change z ∈ Metric.closedBall (0 : ℂ) (r : ℝ) ↔ ‖z‖₊ ≤ r
    rw [Metric.mem_closedBall,dist_zero_right]
    rfl
  let Good := fun b => ∃ z ∈ K, E b (incl (ξ z))
  have hit (y : ℕ → B) (hy : ∀ i, y i ∈ X) (ht : Tendsto y atTop (𝓝 (incl 0))) :
      ∃ i, Good (y i) := by
    let ys : ℕ → ↥X := fun n => ⟨y n,hy n⟩
    have ht' : Tendsto ys atTop (𝓝 base) := by
      rw [hbase] at ht
      exact tendsto_subtype_rng.mpr ht
    obtain ⟨φ,_,a,ha,hya⟩ := lift ys ht'
    obtain ⟨n,hn⟩ := (ha.eventually ((hw r).mem_nhds (hw0 r hrp))).exists
    have hey : E (y (φ n)) (incl (a n)) := hya n
    have hax : incl (a n) ∈ X := hsat _ (hy _) _ hey
    refine ⟨φ n,κ (ret (a n)),(hk _).mpr hn.2.le,?_⟩
    rw [recov _ hn.1 hax]
    exact he.trans hey (hrE _)
  obtain ⟨N,hNo,hN0,hN⟩ := openFromOneSubsequence X (incl 0) Good hit
  let D := {z : ℂ | ‖z‖₊ < ε}
  have hd : IsOpen D := (show IsOpen (Iio ε) from isOpen_Iio).preimage (show Continuous (fun z : ℂ => ‖z‖₊) from continuous_id.nnnorm)
  have hD0 : (0 : ℂ) ∈ D := by change ‖(0 : ℂ)‖₊ < ε; rwa [nnnorm_zero]
  have ht0 : ContinuousAt (fun z => incl (ξ z)) 0 :=
    hi.continuousAt.comp (hξ.continuousAt (hd.mem_nhds hD0))
  have hNξ : (fun z => incl (ξ z)) ⁻¹' N ∈ 𝓝 (0 : ℂ) :=
    ht0 (hNo.mem_nhds (show incl (ξ 0) ∈ N by rwa [hξ0]))
  obtain ⟨t,ht,htb⟩ := Metric.mem_nhds_iff.mp hNξ
  let ε' : NNReal := min (⟨t,ht.le⟩ : NNReal) r
  have he0 : 0 < ε' := lt_min (show (0 : NNReal) < ⟨t,ht.le⟩ from ht) hrp
  have he1 : ε' < ε := lt_of_le_of_lt (min_le_right _ _) hre
  refine ⟨ε',he0,he1,?_⟩
  intro U'
  refine ⟨hw ε',hw0 _ he0,?_⟩
  intro a ha haX d hd0
  have har : incl (ret a) ∈ N := by
    have ht1 : ‖κ (ret a)‖₊ < (⟨t,ht.le⟩ : NNReal) :=
      lt_of_lt_of_le ha.2 (min_le_left _ _)
    have ht2 : κ (ret a) ∈ Metric.ball 0 t := by
      rw [Metric.mem_ball,dist_zero_right]
      exact ht1
    have hh : incl (ξ (κ (ret a))) ∈ N := htb ht2
    rwa [recov a ha.1 haX] at hh
  obtain ⟨f,hf,hfa,hfE⟩ := move _ _ (hrE a)
  obtain ⟨g,hg,hga,hgE⟩ := back a
  let close := fun b => ∃ c : A, c ∈ U' ∧ ‖c-a‖ < d ∧ incl c ∈ X ∧ E b (incl c)
  have approachable (y : ℕ → B) (hy : ∀ i, y i ∈ X)
      (ht : Tendsto y atTop (𝓝 (incl a))) :
      ∃ i, (f (y i) ∈ N → close (y i)) := by
    by_cases hall : ∀ n, f (y n) ∈ N
    · have reps (n : ℕ) : ∃ z ∈ K, E (y n) (incl (ξ z)) := by
        obtain ⟨z,hz,hez⟩ := hN _ (hsat _ (hy n) _ (hfE _)) (hall n)
        exact ⟨z,hz,he.trans (hfE _) hez⟩
      choose z hz hE using reps
      obtain ⟨l,hl,φ,hφ,htz⟩ :=
        (isCompact_closedBall (0 : ℂ) (r : ℝ)).tendsto_subseq (x := z) hz
      have hle : ‖l‖₊ < ε := lt_of_le_of_lt ((hk _).mp hl) hre
      have hlξ : Tendsto (fun i => incl (ξ (z (φ i)))) atTop (𝓝 (incl (ξ l))) :=
        (hi.tendsto _).comp ((hξ.continuousAt (hd.mem_nhds hle)).tendsto.comp htz)
      have hreval : E (incl a) (incl (ξ l)) :=
        hc.mem_of_tendsto ((ht.comp hφ.tendsto_atTop).prodMk_nhds hlξ)
          (Eventually.of_forall fun n => hE (φ n))
      obtain ⟨w,hw1,hw2⟩ := matchAt a ha.1 haX l hle (he.trans (he.symm hreval) (hrE _))
      have hwl : ‖w^2 * l‖₊ < ε := by
        rw [squareKeepsRadius hw1]; exact hle
      have hwz : Tendsto (fun n => w^2 * z (φ n)) atTop (𝓝 (w^2*l)) :=
        tendsto_const_nhds.mul htz
      have hct : Tendsto (fun n => g (ξ (w^2 * z (φ n)))) atTop (𝓝 a) := by
        have h' := (hg.tendsto (ξ (w^2*l))).comp
          ((hξ.continuousAt (hd.mem_nhds hwl)).tendsto.comp hwz)
        rw [hw2,hga] at h'
        exact h'
      have hclose : U' ∩ Metric.ball a d ∈ 𝓝 a :=
        inter_mem ((hw ε').mem_nhds ha) (Metric.ball_mem_nhds _ hd0)
      obtain ⟨n,hc0,hc1⟩ := (hct.eventually hclose).exists
      have hn : E (y (φ n)) (incl (g (ξ (w^2 * z (φ n))))) :=
        he.trans (hE (φ n)) (he.trans (turn w hw1 (z (φ n)) (lt_of_le_of_lt ((hk _).mp (hz (φ n))) hre)) (hgE _))
      refine ⟨φ n,fun _ => ⟨_,hc0,?_,hsat _ (hy _) _ hn,hn⟩⟩
      simpa only [Metric.mem_ball,dist_eq_norm] using hc1
    · obtain ⟨i,hi⟩ := not_forall.mp hall
      exact ⟨i,fun h => False.elim (hi h)⟩
  obtain ⟨M,hMo,hMa,hM⟩ :=
    openFromOneSubsequence X (incl a) (fun b => f b ∈ N → close b) approachable
  refine ⟨Subtype.val ⁻¹' (M ∩ f ⁻¹' N), (hMo.inter (hNo.preimage hf)).preimage continuous_subtype_val,
    ⟨hMa,?_⟩,fun b hb => hM _ b.property hb.1 hb.2⟩
  change f (incl a) ∈ N
  rwa [hfa]

private theorem physicalRayOnTheSameSmallerDisk
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (adm : ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd)
    (he : Equivalence S.Equivalent) (hc : IsClosed (relation S))
    (X : Set S.Configuration) (hsat : ∀ a ∈ X, ∀ b, S.Equivalent a b → b ∈ X)
    (base : ↥X) {Ah : Type v} [NormedAddCommGroup Ah] [NormedSpace ℝ Ah]
    (incl : Ah → S.Configuration) (Coulomb : Ah → Prop) (Ua : Set Ah) (ret : Ah → Ah)
    (hi : Continuous incl) (hbase : incl 0 = base.val) (ho : IsOpen Ua) (hz : (0 : Ah) ∈ Ua)
    (hr : ContinuousOn ret Ua) (hm : MapsTo ret Ua Ua)
    (hr0 : ret 0 = 0)
    (hf : ∀ a ∈ Ua, Coulomb (ret a) ∧ (Coulomb a → ret a = a) ∧ ret (ret a) = ret a)
    (hrE : ∀ a, S.Equivalent (incl a) (incl (ret a)))
    (back : ∀ a, ∃ f : Ah → Ah, Continuous f ∧ f (ret a) = a ∧ ∀ b, S.Equivalent (incl b) (incl (f b))) :
    let R := fun a b : ↥X => S.Equivalent a.val b.val
    let q : ↥X → Quot R := Quot.mk R
    let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.order S.reference S.nativeEnd
    (∀ y : ℕ → ↥X, Tendsto y atTop (𝓝 base) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ℕ → Ah, Tendsto a atTop (𝓝 0) ∧
        ∀ n, S.Equivalent (y (φ n)).val (incl (a n))) →
    let Slice := {a : Ah // a ∈ Ua ∧ Coulomb a ∧ incl a ∈ X}
    ∀ (ε : NNReal), 0 < ε →
    let D := {z : ℂ | ‖z‖₊ < ε}
    ∀ (κ : Ah →L[ℝ] ℂ) (ξ : ℂ → Ah) (ρ : ℂ → Ah → Ah) (δ : ℂ → S.Gauge),
    ContinuousOn ξ D → ξ 0 = 0 →
    ∀ (hξ : ∀ k ∈ D, ξ k ∈ Ua ∧ Coulomb (ξ k) ∧ incl (ξ k) ∈ X),
    (∀ k ∈ D, κ (ξ k) = k) →
    (∀ a : Slice, κ a.val ∈ D ∧ ξ (κ a.val) = a.val) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ a : Slice, inter (δ w) (incl a.val) (incl (ρ w a.val))) →
    (∀ (a b : Slice) (g : S.Gauge), inter g (incl a.val) (incl b.val) →
      ∃ w : ℂ, ‖w‖ = 1 ∧ g = δ w ∧ ρ w a.val = b.val) →
    (∀ w : ℂ, ‖w‖ = 1 → (central (δ w) ↔ w = 1 ∨ w = -1)) →
    ∃ ε' : NNReal, 0 < ε' ∧ ε' < ε ∧
      let U' := {a : Ah | a ∈ Ua ∧ ‖κ (ret a)‖₊ < ε'}
      let Slice' := {a : Ah // a ∈ U' ∧ Coulomb a ∧ incl a ∈ X}
      let point : Slice' → ↥X := fun a => ⟨incl a.val,a.property.2.2⟩
      IsOpen U' ∧ (0 : Ah) ∈ U' ∧ ContinuousOn ret U' ∧ MapsTo ret U' U' ∧
      (∀ a ∈ U', incl a ∈ X → Coulomb (ret a) ∧ incl (ret a) ∈ X ∧
        S.Equivalent (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a)) ∧
      (∀ a ∈ U', ∀ (ha : incl a ∈ X) (d : ℝ), 0 < d →
        ∃ N : Set ↥X, IsOpen N ∧ (⟨incl a,ha⟩ : ↥X) ∈ N ∧
          ∀ b ∈ N, ∃ c : Ah, c ∈ U' ∧ ‖c-a‖ < d ∧ incl c ∈ X ∧ S.Equivalent b.val (incl c)) ∧
      ∃ r : OpenPartialHomeomorph (Quot R) NNReal,
        q base ∈ r.source ∧ r (q base) = 0 ∧ r.target = Iio ε' ∧
        r.source = Set.range (q ∘ point) ∧
        (∀ a : Slice', r (q (point a)) = ‖κ a.val‖₊) ∧
        (∀ t : NNReal, t < ε' → ∃ a : Slice',
          a.val = ξ ((t : ℝ) : ℂ) ∧ r.symm t = q (point a)) ∧
        (∀ a b : Slice', q (point a) = q (point b) ↔ ‖κ a.val‖₊ = ‖κ b.val‖₊) ∧
        (∀ a : Slice', S.Reducible (incl a.val) ↔ q (point a) = q base) ∧
        (∀ (a : Slice') (w : ℂ), ‖w‖ = 1 → κ a.val ≠ 0 →
          (inter (δ w) (incl a.val) (incl a.val) ↔ w = 1 ∨ w = -1)) ∧
        (∀ y : ℕ → ↥X, Tendsto (q ∘ y) atTop (nhds (q base)) ↔
          (∀ᶠ n in atTop, q (y n) ∈ r.source) ∧
          Tendsto (r ∘ q ∘ y) atTop (nhds 0)) := by
  classical
  intro R q inter central hsub Slice ε hε D κ ξ ρ δ hξc hξ0 hξ hk hrec hρ hint hfull hcen
  obtain ⟨_,act,_,_,hAct,_,hCont,_⟩ :=
    @OriginalASDActualGaugeActionGivesItsLocalQuotientTopology.the_same_original_weak_gauge_action_is_affine_and_gives_its_local_quotient.{u,0}
      K disk ν omega S hGeom adm
  have move (a b : S.Configuration) (h : S.Equivalent a b) :
      ∃ f : S.Configuration → S.Configuration, Continuous f ∧ f a = b ∧
        ∀ c, S.Equivalent c (f c) := by
    obtain ⟨g,hg⟩ := h
    exact ⟨act g,hCont g,(hAct g a b).mp hg,fun c => ⟨g,(hAct g c _).mpr rfl⟩⟩
  have recover (a : Ah) (ha : a ∈ Ua) (hx : incl a ∈ X) :
      (ret a ∈ Ua ∧ Coulomb (ret a) ∧ incl (ret a) ∈ X) :=
    ⟨hm ha,(hf a ha).1,hsat _ hx _ (hrE a)⟩
  have hrecover (a : Ah) (ha : a ∈ Ua) (hx : incl a ∈ X) : ξ (κ (ret a)) = ret a :=
    (hrec ⟨ret a,recover a ha hx⟩).2
  have turn (w : ℂ) (hw : ‖w‖ = 1) (z : ℂ) (hz : z ∈ D) :
      S.Equivalent (incl (ξ z)) (incl (ξ (w^2 * z))) := by
    rw [← hρ w hw z hz]
    exact ⟨δ w,hint w hw ⟨ξ z,hξ z hz⟩⟩
  have hit (a : Ah) (ha : a ∈ Ua) (hx : incl a ∈ X) (z : ℂ) (hz : z ∈ D)
      (h : S.Equivalent (incl (ξ z)) (incl (ret a))) :
      ∃ w : ℂ, ‖w‖ = 1 ∧ ξ (w^2 * z) = ret a := by
    obtain ⟨g,hg⟩ := h
    obtain ⟨w,hw,_,heq⟩ := hfull ⟨ξ z,hξ z hz⟩ ⟨ret a,recover a ha hx⟩ g hg
    exact ⟨w,hw,(hρ w hw z hz).symm.trans heq⟩
  obtain ⟨ε',he0,he1,hnew⟩ := oneDiskNearEveryActualPoint X base S.Equivalent he hc hsat
    move incl hi hbase Ua ho hz ret hr hr0 hrE back hsub ε hε κ ξ hξc hξ0 hrecover turn hit
  refine ⟨ε',he0,he1,?_⟩
  intro U' Slice' point
  have sub : U' ⊆ Ua := fun _ h => h.1
  have hmaps : MapsTo ret U' U' := by
    intro a ha
    refine ⟨hm ha.1,?_⟩
    rw [(hf a ha.1).2.2]
    exact ha.2
  have fix (a : Ah) (ha : a ∈ U') (hx : incl a ∈ X) :
      Coulomb (ret a) ∧ incl (ret a) ∈ X ∧ S.Equivalent (incl a) (incl (ret a)) ∧
        (Coulomb a → ret a = a) :=
    ⟨(hf a ha.1).1,hsat _ hx _ (hrE a),hrE a,(hf a ha.1).2.1⟩
  let D' := {z : ℂ | ‖z‖₊ < ε'}
  have hds : D' ⊆ D := fun _ hz => lt_trans hz he1
  have hξ' (z : ℂ) (hz : z ∈ D') : ξ z ∈ U' ∧ Coulomb (ξ z) ∧ incl (ξ z) ∈ X := by
    have h := hξ z (hds hz)
    refine ⟨⟨h.1,?_⟩,h.2⟩
    rw [(hf (ξ z) h.1).2.1 h.2.1,hk z (hds hz)]
    exact hz
  let old : Slice' → Slice := fun a => ⟨a.val,a.property.1.1,a.property.2⟩
  have hrec' (a : Slice') : κ a.val ∈ D' ∧ ξ (κ a.val) = a.val := by
    have hp := a.property.1.2
    rw [(hf _ a.property.1.1).2.1 a.property.2.1] at hp
    exact ⟨hp,(hrec (old a)).2⟩
  refine ⟨hnew.1,hnew.2.1,hr.mono sub,hmaps,fix,hnew.2.2,?_⟩
  exact OriginalReducerWeightTwoSuppliesItsActualQuotientRay.the_same_original_weight_two_disk_supplies_its_full_gauge_quotient_ray
    S hGeom adm he X hsat base Ah incl Coulomb U' ret hi hbase hnew.2.1
    (hr.mono sub) hmaps fix hnew.2.2 ε' he0 κ ξ ρ δ (hξc.mono hds) hξ0 hξ'
    (fun k hk' => hk k (hds hk')) hrec' (fun w hw k hk' => hρ w hw k (hds hk'))
    (fun w hw a => hint w hw (old a)) (fun a b => hfull (old a) (old b)) hcen

theorem the_same_actual_reducer_has_its_two_end_weighted_ray_from_one_base_lift :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  let CoreAll := fun n => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 n;
  let jetAll := fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 n;
  ∀ (Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n))
    (hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n),
  let Xs := Xall 0;
  let X := Xs 2;
  let Y := Xs 0;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,by
      change a.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order
      rw [← hXall 1 S.order]
      exact a.property⟩;
  let Phys := fun (a : Ah) (t : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc a) t;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let cR : Tensor 0 := fun p => χ true p • j p;
  let firstA := fun (p : ℕ) (v : Tensor p) (hv : SmoothTensor ad v) =>
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q;
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  S.OriginalDomainGaugeAdmissionOutput ∧ IsClosed (relation S) ∧
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
    (∀ (a : Ah) (t : Tensor 1), Phys a t → read (incl a) (β+t)) ∧
  ∃ (loY : V →L[ℝ] Y) (yJ : Y) (Lk : U →L[ℝ] V) (dplus : V),
    (∀ f : V, zeroY (loY f) = f.val.ofLp 0) ∧ Function.Injective loY ∧
    (∀ᵐ q : P ∂μ, zeroY yJ q = φ q • coef j q) ∧ yJ ≠ 0 ∧
    (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
      ∀ᵐ q : P ∂μ, (Lk x).val.ofLp 0 q = (φ q)⁻¹ • coef (Δ (fun p => φ p • u.val.val p)) q) ∧
    (∀ᵐ q : P ∂μ, dplus.val.ofLp 0 q = (φ q)⁻¹ • coef (Δ cR) q) ∧
    let Λ : V →L[ℝ] ℝ := (innerSL ℝ yJ).comp loY;
    (∃ fJ : V, fJ.val = jetAll h c₀ ∧ loY fJ = yJ ∧ 0 < Λ fJ) ∧
    ∃ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      (∀ z : U × ℝ, (Ehigh z).val = Lk z.1 + z.2 • dplus) ∧
      (∃ hc : SmoothTensor ad cR, Phys (dA (0,1)) (firstA 0 cR hc)) ∧
      (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
        ∀ c : ℝ, let v := (fun p => φ p • u.val.val p) + c • cR;
          ∀ hv : SmoothTensor ad v, Phys (dA (x,c)) (firstA 0 v hv)) ∧
      (∀ (a : Ah) (T' : Tensor 1) (hT : SmoothTensor ad T'),
        Phys a T' →
        (fun q : P => (gauge a).val.val.ofLp 0 q) =ᵐ[μ]
          weightedJet ad g Dref.val b (fun _ => 1)
            (fun q => (φ q)⁻¹ • originalScalarMetricTrace E g (firstA 1 T' hT) q) 0) ∧
      gauge.comp dA = Ehigh.toContinuousLinearMap ∧
      ∃ bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
          ⟨z.1.val,by
            change z.1.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k
            rw [← hXall 0 k]
            exact z.1.property⟩;
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) ∧
      ∃ H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)),
        (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) ∧
        let act := fun p : Ah × (U × ℝ) => (NormedSpace.exp (H p.2) (p.1,1)).1;
        (∀ (a : Ah) (ξ : U × ℝ), S.Equivalent (incl a) (incl (act (a,ξ)))) ∧
        ∃ (Ua : Set Ah) (Vξ : Set (U × ℝ)) (σ : Ah → (U × ℝ)),
          let ret := fun a => act (a,σ a);
          IsOpen Ua ∧ IsOpen Vξ ∧ 0 ∈ Ua ∧ 0 ∈ Vξ ∧ σ 0 = 0 ∧
          MapsTo σ Ua Vξ ∧ ContDiffOn ℝ ∞ σ Ua ∧
          HasFDerivAt σ (Ehigh.symm.toContinuousLinearMap.comp gauge) 0 ∧
          (∀ a ∈ Ua, ∀ ξ ∈ Vξ, gauge (act (a,ξ)) = 0 ↔ ξ = σ a) ∧
          ContDiffOn ℝ ∞ ret Ua ∧ ContinuousOn ret Ua ∧ MapsTo ret Ua Ua ∧
          (∀ a ∈ Ua, gauge (ret a) = 0 ∧ (ret a = a ↔ gauge a = 0) ∧ ret (ret a) = ret a) ∧
          HasFDerivAt ret (ContinuousLinearMap.id ℝ Ah -
            dA.comp (Ehigh.symm.toContinuousLinearMap.comp gauge)) 0 ∧
          ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas S.metricData.metric
            S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd ∧
          Equivalence S.Equivalent ∧
          ∀ (Zset : Set S.Configuration), (∀ a ∈ Zset, ∀ b, S.Equivalent a b → b ∈ Zset) →
            ∀ base : ↥Zset, read base.val β →
              let Coulomb := fun a : Ah => gauge a = 0;
              Continuous incl ∧ incl 0 = base.val ∧ (0 : Ah) ∈ Ua ∧
              ContinuousOn ret Ua ∧ MapsTo ret Ua Ua ∧
              (∀ a ∈ Ua, incl a ∈ Zset → Coulomb (ret a) ∧ incl (ret a) ∈ Zset ∧
                S.Equivalent (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a)) ∧
              let RX := fun a b : ↥Zset => S.Equivalent a.val b.val
              let qx : ↥Zset → Quot RX := Quot.mk RX
              let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
                S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)
              let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas S.metricData.metric
                S.measure S.order S.reference S.nativeEnd
              (∀ y : ℕ → ↥Zset, Tendsto y atTop (𝓝 base) →
                ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ℕ → Ah, Tendsto a atTop (𝓝 0) ∧
                  ∀ n, S.Equivalent (y (φ n)).val (incl (a n))) →
              let Slice := {a : Ah // a ∈ Ua ∧ Coulomb a ∧ incl a ∈ Zset}
              ∀ (ε : NNReal), 0 < ε →
              let D := {z : ℂ | ‖z‖₊ < ε}
              ∀ (κ : Ah →L[ℝ] ℂ) (ξ : ℂ → Ah) (ρ : ℂ → Ah → Ah) (δ : ℂ → S.Gauge),
              ContinuousOn ξ D → ξ 0 = 0 →
              ∀ (hξ : ∀ k ∈ D, ξ k ∈ Ua ∧ Coulomb (ξ k) ∧ incl (ξ k) ∈ Zset),
              (∀ k ∈ D, κ (ξ k) = k) →
              (∀ a : Slice, κ a.val ∈ D ∧ ξ (κ a.val) = a.val) →
              (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) →
              (∀ w : ℂ, ‖w‖ = 1 → ∀ a : Slice, inter (δ w) (incl a.val) (incl (ρ w a.val))) →
              (∀ (a b : Slice) (g : S.Gauge), inter g (incl a.val) (incl b.val) →
                ∃ w : ℂ, ‖w‖ = 1 ∧ g = δ w ∧ ρ w a.val = b.val) →
              (∀ w : ℂ, ‖w‖ = 1 → (central (δ w) ↔ w = 1 ∨ w = -1)) →
              ∃ ε' : NNReal, 0 < ε' ∧ ε' < ε ∧
                let U' := {a : Ah | a ∈ Ua ∧ ‖κ (ret a)‖₊ < ε'}
                let Slice' := {a : Ah // a ∈ U' ∧ Coulomb a ∧ incl a ∈ Zset}
                let point : Slice' → ↥Zset := fun a => ⟨incl a.val,a.property.2.2⟩
                IsOpen U' ∧ (0 : Ah) ∈ U' ∧ ContinuousOn ret U' ∧ MapsTo ret U' U' ∧
                (∀ a ∈ U', incl a ∈ Zset → Coulomb (ret a) ∧ incl (ret a) ∈ Zset ∧
                  S.Equivalent (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a)) ∧
                (∀ a ∈ U', ∀ (ha : incl a ∈ Zset) (d : ℝ), 0 < d →
                  ∃ N : Set ↥Zset, IsOpen N ∧ (⟨incl a,ha⟩ : ↥Zset) ∈ N ∧
                    ∀ b ∈ N, ∃ c : Ah, c ∈ U' ∧ ‖c-a‖ < d ∧ incl c ∈ Zset ∧ S.Equivalent b.val (incl c)) ∧
                ∃ r : OpenPartialHomeomorph (Quot RX) NNReal,
                  qx base ∈ r.source ∧ r (qx base) = 0 ∧ r.target = Iio ε' ∧
                  r.source = Set.range (qx ∘ point) ∧
                  (∀ a : Slice', r (qx (point a)) = ‖κ a.val‖₊) ∧
                  (∀ t : NNReal, t < ε' → ∃ a : Slice',
                    a.val = ξ ((t : ℝ) : ℂ) ∧ r.symm t = qx (point a)) ∧
                  (∀ a b : Slice', qx (point a) = qx (point b) ↔ ‖κ a.val‖₊ = ‖κ b.val‖₊) ∧
                  (∀ a : Slice', S.Reducible (incl a.val) ↔ qx (point a) = qx base) ∧
                  (∀ (a : Slice') (w : ℂ), ‖w‖ = 1 → κ a.val ≠ 0 →
                    (inter (δ w) (incl a.val) (incl a.val) ↔ w = 1 ∨ w = -1)) ∧
                  (∀ y : ℕ → ↥Zset, Tendsto (qx ∘ y) atTop (nhds (qx base)) ↔
                    (∀ᶠ n in atTop, qx (y n) ∈ r.source) ∧
                    Tendsto (r ∘ qx ∘ y) atTop (nhds 0)) := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.the_same_two_reducible_ends_lift_every_high_exponential_to_its_original_gauge_arrow
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C hCP
  refine Exists.elim hCP ?_
  intro M hBoth
  refine ⟨C,M,hBoth.1,hBoth.2.1,?_⟩
  intro S hs hgap hsmall G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hMeas μ Z
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight k h CoreAll jetAll Xall hXall
    Xs X Y Ah Tensor enc Phys zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ c₀ hc₀ L hL cR firstA U V read
  have hAll := hBoth.2.2 S hs hgap hsmall hS hMeas hWeight Xall hXall β DA aH hAWeighted
    j hj hOrb hj0 hCom c₀ hc₀ L hL
  refine ⟨hAll.1,hAll.2.1,?_⟩
  refine Exists.elim hAll.2.2 ?_
  intro incl hi
  refine ⟨incl,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,?_⟩
  have hh := hi.2.2.2.2
  refine Exists.elim hh ?_
  intro loY h0
  refine Exists.elim h0 ?_
  intro yJ h1
  refine Exists.elim h1 ?_
  intro Lk h2
  refine Exists.elim h2 ?_
  intro dplus h3
  refine ⟨loY,yJ,Lk,dplus,h3.1,h3.2.1,h3.2.2.1,h3.2.2.2.1,
    h3.2.2.2.2.1,h3.2.2.2.2.2.1,?_⟩
  intro Λ
  have h4 := h3.2.2.2.2.2.2
  refine ⟨h4.1,?_⟩
  refine Exists.elim h4.2 ?_
  intro Ehigh h5
  refine Exists.elim h5 ?_
  intro dA h6
  refine Exists.elim h6 ?_
  intro gauge hp
  have hcomp := hp.2.2.2.2.1
  refine ⟨Ehigh,dA,gauge,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hcomp,?_⟩
  refine Exists.elim hp.2.2.2.2.2 ?_
  intro bracket hbkt
  refine Exists.elim hbkt.2 ?_
  intro H hH
  refine ⟨bracket,hbkt.1,H,hH.1,?_⟩
  intro act
  have hGraph : ∀ (a : Ah) (ξ : U × ℝ), S.Equivalent (incl a) (incl (act (a,ξ))) := hH.2.1
  refine ⟨hGraph,?_⟩
  refine Exists.elim hH.2.2 ?_
  intro Ua hUa
  refine Exists.elim hUa ?_
  intro Vξ hVξ
  refine Exists.elim hVξ ?_
  intro σ hσ
  refine ⟨Ua,Vξ,σ,?_⟩
  intro ret
  have hσa := hσ.2.2.2.2.2
  have hr := hσa.2.2.2.2
  refine ⟨hσ.1,hσ.2.1,hσ.2.2.1,hσ.2.2.2.1,hσ.2.2.2.2.1,
    hσa.1,hσa.2.1,hσa.2.2.1,hσa.2.2.2.1,
    hr.1,hr.1.continuousOn,hr.2.1,hr.2.2.1,hr.2.2.2,hAll.1.gauge_action,hAll.1.original_orbits,?_⟩
  intro Zset hsat base hBase Coulomb
  have he : incl 0 = base.val := by
    apply AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 1 (S.order-1) hS.volume
    change (incl 0).val.ofLp 0 = base.val.val.ofLp 0
    apply Lp.ext
    have h₀ := hi.2.2.1
    let r := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) β
    change r =ᵐ[μ] (fun q => (1 : ℝ) • (incl 0).val.ofLp 0 q) at h₀
    change r =ᵐ[μ] (fun q => (1 : ℝ) • base.val.val.ofLp 0 q) at hBase
    filter_upwards [h₀,hBase] with q hq hq'
    simp only [one_smul] at hq hq'
    exact hq.symm.trans hq'
  have hf (a : Ah) (ha : a ∈ Ua) (hZ : incl a ∈ Zset) :
      Coulomb (ret a) ∧ incl (ret a) ∈ Zset ∧
        S.Equivalent (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a) := by
    have hEq : S.Equivalent (incl a) (incl (ret a)) := hGraph a (σ a)
    have f := hr.2.2.1 a ha
    exact ⟨f.1,hsat _ hZ _ hEq,hEq,f.2.1.mpr⟩
  refine ⟨hi.1,he,hσ.2.2.1,hr.1.continuousOn,hr.2.1,hf,?_⟩
  have hclosed : IsClosed (Xall 1 S.order : Set (ASDDomains.JetSpace μ 1 S.order)) := by
    rw [hXall]
    exact isClosed_closure
  letI : CompleteSpace Ah := hclosed.completeSpace_coe
  have back (a : Ah) : ∃ f : Ah → Ah, Continuous f ∧ f (ret a) = a ∧
      ∀ b, S.Equivalent (incl b) (incl (f b)) := by
    have hlast (z : U × ℝ) (p : Ah × ℝ) : (H z p).2 = 0 := by rw [hH.1]
    have hundo := undoPhysicalExponential H hlast (σ a) a
    exact ⟨fun b => act (b,-σ a),hundo.1,hundo.2,fun b => hGraph b (-σ a)⟩
  have hr0 : ret 0 = 0 := (hr.2.2.1 0 hσ.2.2.1).2.1.mpr (map_zero gauge)
  exact physicalRayOnTheSameSmallerDisk S hS hAll.1.gauge_action hAll.1.original_orbits
    hAll.2.1 Zset hsat base incl Coulomb Ua ret hi.1 he hσ.1 hσ.2.2.1 hr.1.continuousOn hr.2.1 hr0
    (fun a ha => ⟨(hr.2.2.1 a ha).1,(hr.2.2.1 a ha).2.1.mpr,(hr.2.2.1 a ha).2.2⟩)
    (fun a => hGraph a (σ a)) back

end KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombEndsGiveTheirPhysicalQuotientRay
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombEndsGiveTheirPhysicalQuotientRay.actualBothRayTopology165
