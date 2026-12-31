import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothBaseOrbitControlsEveryHighReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDCoreRecodingCarriesItsOriginalNonlinearGraph
import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private weighted_jets_zero_on_open from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward
open private ambient_compact_smooth_lift_has_all_actual_finite_jets from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency.types false

open OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair
open private actualZeroCore actualZeroCore_jet from
  KnotHolonomy.ProofExecution20261113.OriginalASDCoreRecodingCarriesItsOriginalNonlinearGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling

universe u

private theorem the_actual_high_chart_contains_every_compact_ambient_smooth_form_and_its_zero :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let _ad := ASDAdjoint.AdjointModel
    let _b := ASDDomains.coefficientBasis
    let s := S.order
    let W := ASDAdjoint.CovariantTensor E 1
    let φ := S.weight
    0 < ν → S.GeometryConditions → Measured S →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (Y : Submodule ℝ (ASDDomains.JetSpace μ 1 (s-1)))
      (hX : (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s)
      (_hY : (Y : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 (s-1)),
    let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
      ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s φ
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
    ∀ (β : W) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      (incl : X → S.Configuration) (ι : X →L[ℝ] Y),
      phys aH β →
      (∀ (x : X) (v : W), phys (enc x) v → read (incl x) (β+v)) →
      (∀ x : X, ∀ᵐ q ∂μ, (ι x).val.ofLp 0 q = φ q • x.val.ofLp 0 q) →
      ∃ a : X, a.val = aH.val ∧ (incl (-a)).val = 0 ∧
        (∀ x : X, (incl x).val = (ι (a+x)).val) ∧
        (∀ x y : X, dist (incl x) (incl y) = dist (ι x) (ι y)) ∧
        (∀ f : ℕ → X, CauchySeq (incl ∘ f) ↔ CauchySeq (ι ∘ f)) ∧
        ∀ (z : ConnCore S) (Q : Set M), IsCompact Q →
          (∀ q : P, q.val ∉ Q → z.val.val q = 0) →
          ∃ t : X, incl t = connCorePoint S z := by
  classical
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g Aref Dref μ ad b s W φ hν hGeom hM hReg X Y hX hY enc phys read β aH incl ι hβ hi hι
  let a : X := ⟨aH.val,by
    change aH.val ∈ (X : Set (ASDDomains.JetSpace μ 1 s))
    rw [hX]
    exact aH.property⟩
  have hR (v : W) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) v q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          (p := 1) ad g q b (v q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value,one_mul]
  have hjet0 (T : W) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q =
        CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q := by
    rw [hR]
    apply PiLp.ext
    intro i
    let dirs (l : Fin 1) := CovariantSobolev.metricFrame g q (i.1 l)
    have hDir : (fun l => FiberBundle.extend (Model 4) (dirs l) q) = dirs :=
      funext fun l => FiberBundle.extend_apply_self _ _
    simp only [CovariantSobolev.weightedJet,CovariantSobolev.jetAt,one_mul,
      CFCMetricReadout.originalTensorReadout_full_value]
    change CovariantSobolev.metricFiberCoefficient ad b q
        (T q (fun l => FiberBundle.extend (Model 4) (dirs l) q)) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (T q dirs) i.2
    rw [hDir]
  let t : X → W := fun x q => pointTensorOfReadout E J g q 1 (φ q • x.val.ofLp 0 q)
  have hreal (x : X) : phys (enc x) (t x) := by
    exact Eventually.of_forall fun q =>
      (hR (t x) q).trans (readout_pointTensor E J g q 1 (φ q • x.val.ofLp 0 q))
  have hinj := AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 1 (s-1)
    hGeom.volume
  let low : Y → S.Configuration := fun y => ⟨y.val,by rw [← hY]; exact y.property⟩
  have hrow (x : X) : (incl x).val = (ι (a+x)).val := by
    have hz : (incl x).val.ofLp 0 = (ι (a+x)).val.ofLp 0 := by
      apply Lp.ext
      filter_upwards [hi x (t x) (hreal x), hβ, hreal x, hι (a+x),
        Lp.coeFn_add (a.val.ofLp 0) (x.val.ofLp 0)] with q h1 h2 h3 h4 h5
      have hc : (a+x).val.ofLp 0 q = a.val.ofLp 0 q + x.val.ofLp 0 q := h5
      rw [h4,hc,smul_add]
      change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (β+t x) q =
        (1 : ℝ) • (incl x).val.ofLp 0 q at h1
      rw [one_smul] at h1
      have hadd : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (β+t x) q =
          CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) β q +
          CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (t x) q := by
        rw [hR,hR,hR,Pi.add_apply,map_add]
      exact h1.symm.trans (hadd.trans (congrArg₂ (· + ·) h2 h3))
    have he : incl x = low (ι (a+x)) := @hinj (incl x) (low (ι (a+x))) hz
    exact congrArg Subtype.val he
  have hdist (x y : X) : dist (incl x) (incl y) = dist (ι x) (ι y) := by
    change dist (incl x).val (incl y).val = dist (ι x).val (ι y).val
    rw [hrow,hrow,map_add,map_add,Submodule.coe_add,Submodule.coe_add,dist_add_left]
  refine ⟨a,rfl,?_,hrow,hdist,?_,?_⟩
  · simp only [hrow,add_neg_cancel,map_zero,Submodule.coe_zero]
  · intro f
    rw [Metric.cauchySeq_iff,Metric.cauchySeq_iff]
    simp only [Function.comp_apply,hdist]
  intro z Q hQ hsupport
  have hw : S.EndWeightConditions (fun _ => True) :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg).1
  have hp (q : P) : φ q ≠ 0 := (hw.1.2.1 q).1.ne'
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) := hw.1.1.inv₀ hp
  have ho := (same_regular_weight_and_reciprocal_are_original_orbifold_scalars S
    (fun _ => True) hReg).2
  let T : W := fun q => (φ q)⁻¹ • z.val.val q
  have hT : CovariantSobolev.SmoothTensor ad T :=
    original_smooth_scalar_mul_tensor E J _ hs 1 _ z.val.property.1
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T :=
    original_orbifold_scalar_mul_tensor E S.atlas _ ho 1 _ z.property
  let O : Set P := (Subtype.val ⁻¹' Q)ᶜ
  have hO : IsOpen O := (hQ.isClosed.preimage continuous_subtype_val).isOpen_compl
  have hsup (q : P) (hq : q ∈ O) : T q = 0 := by
    change (φ q)⁻¹ • z.val.val q = 0
    rw [hsupport q hq]
    exact smul_zero (A := ContinuousMultilinearMap ℝ
      (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)) (φ q)⁻¹
  let jet := fun i : Fin (s+1) => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T i.val
  have hFin (i : Fin (s+1)) : MemLp (jet i) 2 μ := by
    apply ambient_compact_smooth_lift_has_all_actual_finite_jets S hν hGeom 1 i.val T Q hQ hT hOrb
    · let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i.val
      let _ : MeasurableSpace F := borel F
      let _ : BorelSpace F := ⟨rfl⟩
      have hread : @Measurable P F (borel P) (borel F) (jet i) :=
        OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
          S (fun q => (hM.1 q).1) (fun q => (hM.1 q).2.2.2) 1 T hT (fun _ => 1) measurable_const i.val
      exact hread.aestronglyMeasurable
    · exact fun q hq => weighted_jets_zero_on_open g Dref.val b T hO hsup i.val q hq
  let c : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 s := ⟨⟨T,hT,hFin⟩,hOrb⟩
  let Jt := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 s
  let x : X := ⟨Jt c,by
    change Jt c ∈ (X : Set (ASDDomains.JetSpace μ 1 s))
    rw [hX]
    exact subset_closure (mem_range_self c)⟩
  have hphysical : phys (enc x) z.val.val := by
    filter_upwards [(hFin (0 : Fin (s+1))).coeFn_toLp] with q hq
    have hq' : x.val.ofLp 0 q = jet 0 q := hq
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) z.val.val q =
      φ q • x.val.ofLp 0 q
    rw [hq']
    change _ = φ q • CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q
    rw [hjet0 T q,hR,hR]
    change _ = φ q • CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 1) ad g q b ((φ q)⁻¹ • z.val.val q)
    rw [map_smul,smul_inv_smul₀ (hp q)]
  have hlow : low (ι x) = connCorePoint S z := by
    apply hinj
    change (ι x).val.ofLp 0 = (connRead S z).ofLp 0
    apply Lp.ext
    filter_upwards [hι x,hphysical,(z.val.property.2 (0 : Fin ((s-1)+1))).coeFn_toLp]
      with q hz hz' hzr
    refine hz.trans (hz'.symm.trans ?_)
    rw [← hjet0 z.val.val q]
    exact hzr.symm
  refine ⟨x-a,Subtype.ext ?_⟩
  rw [hrow,add_comm a (x-a),sub_add_cancel]
  exact congrArg Subtype.val hlow

section

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

private def CompactDisplacement (b : ConnCore S) : Prop :=
  ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
    ∀ q : ASDGeometry.Complement S.completion, q.val ∉ Q → b.val.val q = 0

private def CompactDerivative (k : ArrowCore S) : Prop :=
  let G := S.completion
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let P := ASDGeometry.Complement G
  let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E k.val)
  let DX := EndHigherCovariantJets.endFirstTensor E H S.metricData.metric S.nativeEnd.val X k.property.2.1
  ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
    ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ s : E.Fiber q,
      ASDAdjoint.FrobeniusEnd.toEnd _ (DX q (fun _ => v)) s = 0

/-- The ε-test concerns only smooth links at displacement zero. In particular
it neither asks for convergence of gauge graph values, nor tests any high jet. -/
private def SmoothReferenceCut : Prop :=
  ∀ (z : ConnCore S), z.val.val = 0 →
    ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
      ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
        coreArrow S l z c ∧ CompactDisplacement S c ∧ dist (connRead S b) (connRead S c) < ε

private theorem the_same_zero_link_has_compact_output_iff_its_derivative_has_compact_support
    (z : ConnCore S) (hz : z.val.val = 0) (k : ArrowCore S) (b : ConnCore S)
    (h : coreArrow S k z b) :
    CompactDisplacement S b ↔ CompactDerivative S k := by
  let G := S.completion
  let E := S.bundle
  let H := S.endGeometry
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let P := ASDGeometry.Complement G
  let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E k.val)
  let DX := EndHigherCovariantJets.endFirstTensor E H S.metricData.metric S.nativeEnd.val X k.property.2.1
  have eq (q : P) (v : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
      ASDAdjoint.FrobeniusEnd.toEnd _ (DX q (fun _ => v)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (b.val.val q (fun _ => v)) (k.val.map q s) = 0 := by
    refine (h q v s).trans ?_
    rw [hz]
    change k.val.map q ((0 : E.Fiber q →L[ℂ] E.Fiber q) s) = 0
    exact map_zero _
  constructor
  · rintro ⟨Q,hQ,hs⟩
    refine ⟨Q,hQ,fun q hq v s => ?_⟩
    have hh := eq q v s
    rw [hs q hq] at hh
    change _ + (0 : E.Fiber q →L[ℂ] E.Fiber q) (k.val.map q s) = 0 at hh
    simpa only [_root_.zero_apply,add_zero] using hh
  · rintro ⟨Q,hQ,hs⟩
    refine ⟨Q,hQ,fun q hq => ?_⟩
    apply ContinuousMultilinearMap.ext
    intro v
    have ev : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    change b.val.val q v = 0
    rw [ev]
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ (b.val.val q (fun _ => v 0)) =
      (0 : E.Fiber q →L[ℂ] E.Fiber q)
    apply ContinuousLinearMap.ext
    intro t
    obtain ⟨s,rfl⟩ := (k.val.map q).surjective t
    have hh := eq q (v 0) s
    rw [hs q hq,zero_add] at hh
    exact hh

private theorem one_smooth_reference_test_gives_the_exact_high_relabelling_of_any_low_cauchy_return.{v}
    (hG : S.GeometryConditions) (hM : Measured S) (hcut : SmoothReferenceCut S)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (incl : X → S.Configuration) (U : S.Gauge → X ≃L[ℝ] X)
    (hstep : ∀ u x y, weakArrow S u (incl x) (incl y) →
      ∀ t, weakArrow S u (incl (x+t)) (incl (y+U u t)))
    (o : X) (ho : (incl o).val = 0)
    (hcompact : ∀ b : ConnCore S, CompactDisplacement S b → ∃ t, incl t = connCorePoint S b) :
    (∀ x y, S.Equivalent (incl x) y →
      y ∈ closure {z | ∃ t, S.Equivalent (incl x) (incl t) ∧ incl t = z}) ∧
    ∀ (x : ℕ → X) (y : ℕ → S.Configuration),
      (∀ n, S.Equivalent (incl (x n)) (y n)) → CauchySeq y →
      ∃ s : ℕ → X, (∀ n, S.Equivalent (incl (x n)) (incl (s n))) ∧
        (∀ n, dist (y n) (incl (s n)) < 1 / ((n:ℝ)+1)) ∧ CauchySeq (incl ∘ s) := by
  classical
  obtain ⟨act,_ha,_hc,hcore,hAnchor⟩ :=
    OriginalOneSmoothBaseOrbitControlsEveryHighReturn.continuous_action_and_one_base_orbit.{u,v} S hG hM
  obtain ⟨hp,hr⟩ :=
    hAnchor X incl U hstep o
  have hDom :=
    (the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair S hG hM).1
  let z : ConnCore S := actualZeroCore S 1 (S.order-1)
  have hz : incl o = connCorePoint S z :=
    Subtype.ext (ho.trans (actualZeroCore_jet S 1 (S.order-1)).symm)
  have hd (k : ArrowCore S) : act (arrowCorePoint S k) (incl o) ∈
      closure {x | ∃ t, S.Equivalent (incl o) (incl t) ∧ incl t = x} := by
    obtain ⟨b,hb,hkb⟩ := hcore k z
    rw [hz,hkb]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨l,c,hl,hc',hd⟩ := hcut z rfl k b hb ε hε
    obtain ⟨t,ht⟩ := hcompact c hc'
    refine ⟨connCorePoint S c,⟨t,?_,ht⟩,hd⟩
    rw [ht]
    refine ⟨arrowCorePoint S l,jointLimit_intertwines S hG hDom _ _ _ ?_⟩
    exact ⟨fun _ => l,fun _ => z,fun _ => c,fun _ => hl,
      tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩
  exact ⟨hp.mp hd,hr hd⟩

end

theorem one_smooth_reference_cut_gives_actual_cauchy_relabelling :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let s := S.order
    let W := ASDAdjoint.CovariantTensor E 1
    let φ := S.weight
    0 < ν → S.GeometryConditions → Measured S →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (Y : Submodule ℝ (ASDDomains.JetSpace μ 1 (s-1)))
      (hX : (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s)
      (_hY : (Y : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 (s-1)),
    let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
      ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s φ
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
    ∀ (β : W) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      (incl : X → S.Configuration) (ι : X →L[ℝ] Y),
      phys aH β →
      (∀ (x : X) (v : W), phys (enc x) v → read (incl x) (β+v)) →
      (∀ x : X, ∀ᵐ q ∂μ, (ι x).val.ofLp 0 q = φ q • x.val.ofLp 0 q) →
    ∀ U : S.Gauge → X ≃L[ℝ] X,
    (∀ u x y, weakArrow S u (incl x) (incl y) →
      ∀ t, weakArrow S u (incl (x+t)) (incl (y+U u t))) →
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε) →
    ∃ a : X, a.val = aH.val ∧ (incl (-a)).val = 0 ∧
      (∀ x : X, (incl x).val = (ι (a+x)).val) ∧
      (∀ x y, S.Equivalent (incl x) y →
        y ∈ closure {z | ∃ t, S.Equivalent (incl x) (incl t) ∧ incl t = z}) ∧
      ∀ (x : ℕ → X) (y : ℕ → S.Configuration),
        (∀ n, S.Equivalent (incl (x n)) (y n)) → CauchySeq y →
        ∃ t : ℕ → X, (∀ n, S.Equivalent (incl (x n)) (incl (t n))) ∧
          (∀ n, dist (y n) (incl (t n)) < 1 / ((n:ℝ)+1)) ∧
          CauchySeq (incl ∘ t) ∧ CauchySeq (ι ∘ t) := by
  classical
  intro K disk ν omega S G P E J g Aref Dref μ s W φ hν hG hM hReg
    X Y hX hY enc phys read β aH incl ι hβ hi hι U hstep H compactDerivative hcut
  obtain ⟨a,ha,ho,hrow,_,hcauchy,hcompact⟩ :=
    the_actual_high_chart_contains_every_compact_ambient_smooth_form_and_its_zero
      S hν hG hM hReg X Y hX hY β aH incl ι hβ hi hι
  have htest : SmoothReferenceCut S := by
    intro z hz k b hb ε hε
    obtain ⟨l,c,hl,hD,hd⟩ := hcut z hz k b hb ε hε
    exact ⟨l,c,hl,
      (the_same_zero_link_has_compact_output_iff_its_derivative_has_compact_support
        S z hz l c hl).mpr hD,hd⟩
  obtain ⟨hclosure,hseq⟩ :=
    one_smooth_reference_test_gives_the_exact_high_relabelling_of_any_low_cauchy_return
      S hG hM htest X incl U hstep (-a) ho (by
        rintro b ⟨Q,hQ,hs⟩
        exact hcompact b Q hQ hs)
  refine ⟨a,ha,ho,hrow,hclosure,?_⟩
  intro x y he hy
  obtain ⟨t,ht,hd,hc⟩ := hseq x y he hy
  exact ⟨t,ht,hd,hc,(hcauchy t).mp hc⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let s := S.order
    let W := ASDAdjoint.CovariantTensor E 1
    let φ := S.weight
    0 < ν → S.GeometryConditions → Measured S →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (Y : Submodule ℝ (ASDDomains.JetSpace μ 1 (s-1)))
      (hX : (X : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s)
      (_hY : (Y : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 (s-1)),
    let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
      ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s φ
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
    ∀ (β : W) (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      (incl : X → S.Configuration) (ι : X →L[ℝ] Y),
      phys aH β →
      (∀ (x : X) (v : W), phys (enc x) v → read (incl x) (β+v)) →
      (∀ x : X, ∀ᵐ q ∂μ, (ι x).val.ofLp 0 q = φ q • x.val.ofLp 0 q) →
    ∀ U : S.Gauge → X ≃L[ℝ] X,
    (∀ u x y, weakArrow S u (incl x) (incl y) →
      ∀ t, weakArrow S u (incl (x+t)) (incl (y+U u t))) →
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε) →
    ∃ a : X, a.val = aH.val ∧ (incl (-a)).val = 0 ∧
      (∀ x : X, (incl x).val = (ι (a+x)).val) ∧
      (∀ x y, S.Equivalent (incl x) y →
        y ∈ closure {z | ∃ t, S.Equivalent (incl x) (incl t) ∧ incl t = z}) ∧
      ∀ (x : ℕ → X) (y : ℕ → S.Configuration),
        (∀ n, S.Equivalent (incl (x n)) (y n)) → CauchySeq y →
        ∃ t : ℕ → X, (∀ n, S.Equivalent (incl (x n)) (incl (t n))) ∧
          (∀ n, dist (y n) (incl (t n)) < 1 / ((n:ℝ)+1)) ∧
          CauchySeq (incl ∘ t) ∧ CauchySeq (ι ∘ t) := one_smooth_reference_cut_gives_actual_cauchy_relabelling.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling
