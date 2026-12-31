import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000




namespace KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
universe u

open scoped MeasureTheory
open KnotHolonomy.Dots.Development.GaugeGeometry
set_option linter.style.haveILetI false
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

private theorem dense_core_into {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C X : Submodule ℝ V) (hX : (X : Set V) = closure (C : Set V))
    (inc : C →L[ℝ] X) (hinc : ∀ a, (inc a).val = a.val) : DenseRange inc := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have hImg : Subtype.val '' Set.range inc = (C : Set V) := by
      ext z
      constructor
      · rintro ⟨_,⟨a,rfl⟩,rfl⟩
        rw [hinc]
        exact a.property
      · intro hz
        exact ⟨inc ⟨z,hz⟩,⟨⟨z,hz⟩,rfl⟩,hinc ⟨z,hz⟩⟩
  rw [hImg, ← hX]
  exact x.property

private theorem extend_core_point_read
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (C X : Submodule ℝ V) (hX : (X : Set V) = closure (C : Set V))
    (inc : C →L[ℝ] X) (hinc : ∀ a, (inc a).val = a.val)
    (L : C →ₗ[ℝ] F) (M : ℝ) (hM : 0 ≤ M) (hL : ∀ a, ‖L a‖ ≤ M * ‖a‖) :
    ∃ W : X →L[ℝ] F, (∀ a, W (inc a) = L a) ∧ ‖W‖ ≤ M := by
  let Lc := L.mkContinuous M hL
  have hi : Isometry inc := by
    intro a b
    change edist ((inc a).val) ((inc b).val) = edist a.val b.val
    rw [hinc, hinc]
  have hd := dense_core_into C X hX inc hinc
  refine ⟨Lc.extend inc, fun a => Lc.extend_eq hd hi.isUniformInducing a, ?_⟩
  have hN : ∀ a, ‖a‖ ≤ 1 * ‖inc a‖ := by
    intro a
    change ‖a.val‖ ≤ 1 * ‖(inc a).val‖
    rw [hinc,one_mul]
  exact (Lc.opNorm_extend_le (N := 1) hd hN).trans (by
    rw [NNReal.coe_one,one_mul]
    exact Lc.opNorm_le_bound hM hL)

private theorem actual_core_read_raw
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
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
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let r := ASDDomains.coefficientDimension
    let b := ASDDomains.coefficientBasis
    ∀ (q₀ : P) (p k : ℕ), 4 ≤ k →
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ p k)),
      (X : Set (ASDDomains.JetSpace μ p k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ A D p k →
    ∃ (ev : P → X →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p))
      (M : ℝ), (∀ q, ‖ev q‖ ≤ M) ∧
      (∀ (a : ASDDomains.OrbifoldCore E J S.atlas g μ A D p k) (x : X),
        x.val = ASDDomains.jetMap E J S.atlas g μ A D p k a →
        ∀ q, ev q x =
          CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b
            (a.val.val q)) ∧
      ∀ (x : X), (fun q => ev q x) =ᵐ[μ] fun q => x.val.ofLp 0 q := by
  dsimp only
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
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  intro q₀ p k hk X hX
  classical
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D p k
  let Jt := ASDDomains.jetMap E J S.atlas g μ A D p k
  let C := AdjointCoreSubspace.coreJetSubmodule E J S.atlas g μ A D p k
  let Z := EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)
  have hC : (C : Set (ASDDomains.JetSpace μ p k)) = Set.range Jt :=
    AdjointCoreSubspace.coreJetSubmodule_carrier E J S.atlas g μ A D p k
  have hClosure : (X : Set (ASDDomains.JetSpace μ p k)) = closure (C : Set _) := by
    rw [hX,hC]
    rfl
  have hsub : C ≤ X := fun a ha => by
    change a ∈ (X : Set _)
    rw [hClosure]
    exact subset_closure ha
  let inc : C →L[ℝ] X := (Submodule.inclusion hsub).mkContinuous 1
    (fun a => by change ‖a.val‖ ≤ 1 * ‖a.val‖; rw [one_mul])
  let cv (a : C) : Core := Classical.choose (show ∃ v : Core, Jt v = a.val by
    have ha : a.val ∈ (C : Set _) := a.property
    rw [hC] at ha
    exact ha)
  have hcv (a : C) : Jt (cv a) = a.val := Classical.choose_spec
    (show ∃ v : Core, Jt v = a.val by
      have ha : a.val ∈ (C : Set _) := a.property
      rw [hC] at ha
      exact ha)
  obtain ⟨M,hM,hBound⟩ := same_original_raw_has_global_uniform_original_core_H4_bound S hGeom
    q₀ p k hk
  let R (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := p) ad g q b
  have hB (v : Core) (q : P) : ‖R q (v.val.val q)‖ ≤ M.toReal * ‖Jt v‖ := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) (hBound v q)
    simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul]
      using hh
  have hSame (q : P) (a c : Core) (h : Jt a = Jt c) :
      R q (a.val.val q) = R q (c.val.val q) := by
    let nc := core_smul E J S.atlas g μ A D p k (-1) c
    let diff := core_add E J S.atlas g μ A D p k a nc
    have h0 : Jt diff = 0 := by
      calc
        Jt diff = Jt a + Jt nc := jetMap_add E J S.atlas g μ A D p k a nc
        _ = 0 := by
          rw [show Jt nc = (-1 : ℝ) • Jt c from
            jetMap_smul E J S.atlas g μ A D p k (-1) c, h, neg_one_smul, add_neg_cancel]
    have hn := hB diff q
    rw [h0,norm_zero,mul_zero] at hn
    have hz := norm_le_zero_iff.mp hn
    change R q (a.val.val q + (-1 : ℝ) • c.val.val q) = 0 at hz
    rw [map_add,map_smul,neg_one_smul,← sub_eq_add_neg] at hz
    exact sub_eq_zero.mp hz
  let L (q : P) : C →ₗ[ℝ] Z :=
    { toFun := fun a => R q ((cv a).val.val q)
      map_add' := fun a c => by
        let v := core_add E J S.atlas g μ A D p k (cv a) (cv c)
        have hv : Jt (cv (a+c)) = Jt v := by
          rw [hcv, show Jt v = Jt (cv a) + Jt (cv c) from
            jetMap_add E J S.atlas g μ A D p k (cv a) (cv c), hcv, hcv]
          rfl
        exact (hSame q _ v hv).trans (map_add (R q) _ _)
      map_smul' := fun t a => by
        let v := core_smul E J S.atlas g μ A D p k t (cv a)
        have hv : Jt (cv (t • a)) = Jt v := by
          rw [hcv, show Jt v = t • Jt (cv a) from
            jetMap_smul E J S.atlas g μ A D p k t (cv a), hcv]
          rfl
        exact (hSame q _ v hv).trans (map_smul (R q) _ _) }
  have hExt (q : P) : ∃ W : X →L[ℝ] Z,
      (∀ a, W (inc a) = L q a) ∧ ‖W‖ ≤ M.toReal :=
    extend_core_point_read C X hClosure inc (fun _ => rfl) (L q) M.toReal
      ENNReal.toReal_nonneg (fun a => by
        change ‖R q ((cv a).val.val q)‖ ≤ M.toReal * ‖a.val‖
        rw [← hcv a]
        exact hB (cv a) q)
  choose ev hEv hNorm using hExt
  have hCore (a : Core) (x : X) (hxa : x.val = Jt a) (q : P) :
      ev q x = R q (a.val.val q) := by
    let a' : C := ⟨Jt a, by
      change Jt a ∈ (C : Set _)
      rw [hC]
      exact ⟨a,rfl⟩⟩
    have hix : inc a' = x := Subtype.ext hxa.symm
    rw [← hix,hEv]
    exact hSame q _ a (hcv a')
  refine ⟨ev,M.toReal,hNorm,hCore,?_⟩
  intro x
  have hx : x.val ∈ closure (Set.range Jt) := by
    rw [← hC, ← hClosure]
    exact x.property
  obtain ⟨v,hv⟩ := mem_closure_iff_seq_limit.mp hx
  choose a ha using hv.1
  let xn (n : ℕ) : X := ⟨v n, by
    change v n ∈ (X : Set _)
    rw [hClosure,hC]
    exact subset_closure (hv.1 n)⟩
  have ht : Tendsto xn atTop (𝓝 x) := Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr hv.2
  let proj : X →L[ℝ] Lp Z 2 μ := (PiLp.proj (𝕜 := ℝ) 2 _ 0).comp X.subtypeL
  have hlp : Tendsto (fun n => proj (xn n)) atTop (𝓝 (proj x)) :=
    (proj.continuous.tendsto x).comp ht
  obtain ⟨ns,hns,hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hlp).exists_seq_tendsto_ae
  have hr (n : ℕ) : ∀ᵐ q ∂μ, proj (xn n) q = ev q (xn n) := by
    have raw := ((a n).val.property.2 (0 : Fin (k+1))).coeFn_toLp
    filter_upwards [raw] with q hq
    rw [hCore (a n) (xn n) (ha n).symm]
    change (v n).ofLp 0 q = _
    rw [← ha n]
    change ((a n).val.property.2 (0 : Fin (k+1))).toLp _ q = _
    rw [hq]
    apply PiLp.ext
    intro i
    let dirs (j : Fin p) := CovariantSobolev.metricFrame g q (i.1 j)
    have hDir : (fun j => FiberBundle.extend (Model 4) (dirs j) q) = dirs :=
      funext fun j => FiberBundle.extend_apply_self _ _
    simp only [CovariantSobolev.weightedJet,CovariantSobolev.jetAt,
      one_mul,R,CFCMetricReadout.originalTensorReadout_full_value]
    change CovariantSobolev.metricFiberCoefficient ad b q
      ((a n).val.val q (fun j => FiberBundle.extend (Model 4) (dirs j) q)) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q ((a n).val.val q dirs) i.2
    rw [hDir]
  filter_upwards [hpt,ae_all_iff.mpr hr] with q hlim hread
  have he : Tendsto (fun n => ev q (xn (ns n))) atTop (𝓝 (ev q x)) :=
    ((ev q).continuous.tendsto x).comp (ht.comp hns.tendsto_atTop)
  have hl : Tendsto (fun n => ev q (xn (ns n))) atTop (𝓝 (proj x q)) := by
    convert hlim using 1
    funext n
    exact (hread (ns n)).symm
  exact tendsto_nhds_unique he hl

private theorem smooth_scalar_totalSpace
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDAdjoint.CovariantTensor E 0,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      Continuous (fun q => (⟨q, a q 0⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a ha
  apply continuousOn_univ.mp
  exact (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J a ha Set.univ isOpen_univ
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)).continuousOn.congr
    (fun q _ => congrArg (fun v => (⟨q, a q v⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (Subsingleton.elim _ _))

private theorem continuous_section_add
    {P F : Type*} {V : P → Type*} [TopologicalSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {a b : ∀ q, V q}
    (ha : Continuous (fun q => (⟨q,a q⟩ : TotalSpace F V)))
    (hb : Continuous (fun q => (⟨q,b q⟩ : TotalSpace F V))) :
    Continuous (fun q => (⟨q,a q+b q⟩ : TotalSpace F V)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply (FiberBundle.continuousAt_section F q).2
  let e := trivializationAt F V q
  have hq := mem_baseSet_trivializationAt F V q
  have h1 := (FiberBundle.continuousAt_section F q).1 ha.continuousAt
  have h2 := (FiberBundle.continuousAt_section F q).1 hb.continuousAt
  apply (h1.add h2).congr
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e (⟨p,a p⟩ : TotalSpace F V)).2 + (e (⟨p,b p⟩ : TotalSpace F V)).2 =
    (e (⟨p,a p+b p⟩ : TotalSpace F V)).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hp, map_add]

private theorem continuous_section_smul
    {P F : Type*} {V : P → Type*} [TopologicalSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {a : ∀ q, V q} {c : P → ℝ}
    (ha : Continuous (fun q => (⟨q,a q⟩ : TotalSpace F V))) (hc : Continuous c) :
    Continuous (fun q => (⟨q,c q • a q⟩ : TotalSpace F V)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply (FiberBundle.continuousAt_section F q).2
  let e := trivializationAt F V q
  have hq := mem_baseSet_trivializationAt F V q
  have h1 := (FiberBundle.continuousAt_section F q).1 ha.continuousAt
  apply (hc.continuousAt.smul h1).congr
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change c p • (e (⟨p,a p⟩ : TotalSpace F V)).2 =
    (e (⟨p,c p • a p⟩ : TotalSpace F V)).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hp, map_smul]

private theorem physical_scalar_fiber_read_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (q : P) (T : ASDAdjoint.CovariantTensor S.bundle 0),
      ‖T q 0‖ ≤ ‖originalCFCCoefficientSlot ASDDomains.coefficientDimension 0 (0 : Fin 0 → Fin 4)‖ *
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)‖ := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro q T
  let C := originalCFCCoefficientSlot ASDDomains.coefficientDimension 0
    (0 : Fin 0 → Fin 4)
  let CF := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 0)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
  have hR : C (R (T q)) = CF (T q 0) := by
    apply PiLp.ext
    intro i
    simp only [C,CF,R,originalCFCCoefficientSlot,CFCMetricReadout.originalTensorReadout_full_value]
    exact congrArg (fun a => CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis q (T q a) i) (Subsingleton.elim _ _)
  rw [← CF.norm_map (T q 0), ← hR]
  exact C.le_opNorm _

private theorem physical_scalar_uniform_extension
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let F := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber E
    ∀ (an : ℕ → ASDAdjoint.CovariantTensor E 0) (a : ASDAdjoint.CovariantTensor E 0),
      (∀ n, Continuous (fun q => (⟨q,an n q 0⟩ : TotalSpace F V))) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : P, ‖an n q 0 - a q 0‖ < ε) →
      Continuous (fun q => (⟨q,a q 0⟩ : TotalSpace F V)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  intro an a hCont hLim
  apply continuous_iff_continuousAt.mpr
  intro q
  apply (FiberBundle.continuousAt_section F q).2
  let e := trivializationAt F V q
  have hq := mem_baseSet_trivializationAt F V q
  let f (n : ℕ) (p : P) := (e (⟨p,an n p 0⟩ : TotalSpace F V)).2
  let g (p : P) := (e (⟨p,a p 0⟩ : TotalSpace F V)).2
  have hfn (n : ℕ) : ContinuousOn (f n) e.baseSet :=
    (e.continuousOn.comp (hCont n).continuousOn (fun p hp => e.mem_source.mpr hp)).snd
  have hUnif : TendstoUniformlyOn f g atTop e.baseSet := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hLim ε hε] with n hn p hp
    rw [dist_comm,dist_eq_norm]
    change ‖(e (⟨p,an n p 0⟩ : TotalSpace F V)).2 -
      (e (⟨p,a p 0⟩ : TotalSpace F V)).2‖ < ε
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hp, ← map_sub,
      ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hp]
    exact (AdjointUnitaryFrame.trivialization_norm E J q p hp _).trans_lt (hn p)
  exact (hUnif.continuousOn (Eventually.of_forall hfn).frequently q hq).continuousAt
    (e.open_baseSet.mem_nhds hq)

private theorem continuous_scalar_ae_unique
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let F := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber E
    ∀ (a b : ASDAdjoint.CovariantTensor E 0),
      (∀ᵐ q ∂S.measure, a q = b q) →
      Continuous (fun q => (⟨q,a q 0⟩ : TotalSpace F V)) →
      Continuous (fun q => (⟨q,b q 0⟩ : TotalSpace F V)) → a = b := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  intro a b hab ha hb
  letI : Measure.IsOpenPosMeasure S.measure :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv]
  let e := trivializationAt F V q
  have hq := mem_baseSet_trivializationAt F V q
  let f (p : P) := (e (⟨p,a p 0⟩ : TotalSpace F V)).2
  let g (p : P) := (e (⟨p,b p 0⟩ : TotalSpace F V)).2
  have hfa : ContinuousOn f e.baseSet :=
    (e.continuousOn.comp ha.continuousOn (fun _ hp => e.mem_source.mpr hp)).snd
  have hgb : ContinuousOn g e.baseSet :=
    (e.continuousOn.comp hb.continuousOn (fun _ hp => e.mem_source.mpr hp)).snd
  have hAE : f =ᵐ[S.measure.restrict e.baseSet] g := ae_restrict_of_ae (by
    filter_upwards [hab] with p hp
    change (e (⟨p,a p 0⟩ : TotalSpace F V)).2 = (e (⟨p,b p 0⟩ : TotalSpace F V)).2
    rw [hp])
  have hEq := Measure.eqOn_open_of_ae_eq hAE e.open_baseSet hfa hgb hq
  change (e (⟨q,a q 0⟩ : TotalSpace F V)).2 = (e (⟨q,b q 0⟩ : TotalSpace F V)).2 at hEq
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq,
    ← e.continuousLinearMapAt_apply_of_mem ℝ hq,
    ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hq] at hEq
  exact (e.continuousLinearEquivAt ℝ q hq).injective hEq

open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open PhysicalTangent

private theorem originalTensorReadout_bijective :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), Function.Bijective (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p
  classical
  let Bf : Module.Basis (Fin ASDDomains.coefficientDimension) ℝ (ASDAdjoint.Fiber E q) :=
    ASDDomains.coefficientBasis.map
      (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q).symm.toLinearEquiv
  letI : FiniteDimensional ℝ (ASDAdjoint.Fiber E q) := Bf.finiteDimensional_of_finite
  let B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (originalMetricONB g q).toBasis.map (toNative g q)
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) := B.finiteDimensional_of_finite
  have hB (i : Fin 4) : B i = CovariantSobolev.metricFrame g q i := by
    simp [B, originalMetricONB_full_value]
  let f := originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  have hdim : Module.finrank ℝ (ASDAdjoint.Fiber E q) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) := by
    rw [Module.finrank_eq_card_basis Bf,
      Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin ASDDomains.coefficientDimension) ℝ).toBasis]
  have hsurj : Function.Surjective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hdim).mp
    exact f.injective
  constructor
  · intro T S h
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin p => B)
    intro a
    apply f.injective
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) => z (a, i)) h
    simpa [f, originalFiberIsometry, originalTensorReadout_full_value, hB] using hi
  · intro z
    let v : (Fin p → Fin 4) → ASDAdjoint.Fiber E q := fun a =>
      Classical.choose (hsurj (WithLp.toLp 2 (fun i => z (a, i))))
    have hv (a : Fin p → Fin 4) : f (v a) = WithLp.toLp 2 (fun i => z (a, i)) :=
      Classical.choose_spec (hsurj (WithLp.toLp 2 (fun i => z (a, i))))
    let c : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ := fun i =>
      LinearMap.toContinuousLinearMap (B.coord i)
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) :=
      ∑ a : Fin p → Fin 4, (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (v a)).compContinuousLinearMap (fun j => c (a j))
    have hcoord (i j : Fin 4) : c i (B j) = if j = i then 1 else 0 := by
      simp [c, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
    have hT (b : Fin p → Fin 4) : T (fun j => B (b j)) = v b := by
      simp only [T, sum_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiRing_apply, hcoord]
      calc
        _ = (∏ j : Fin p, if b j = b j then (1 : ℝ) else 0) • v b := by
          apply Finset.sum_eq_single b
          · intro a _ hab
            have hn : ∃ j, b j ≠ a j := by
              by_contra h
              apply hab
              funext j
              push Not at h
              exact (h j).symm
            obtain ⟨j, hj⟩ := hn
            have hz : (∏ j : Fin p, if b j = a j then (1 : ℝ) else 0) = 0 := by
              apply Finset.prod_eq_zero (Finset.mem_univ j)
              simp [hj]
            simp [hz]
          · simp
        _ = v b := by simp
    refine ⟨T, ?_⟩
    ext x
    rcases x with ⟨a, i⟩
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) => w i) (hv a)
    simpa [f, originalFiberIsometry, originalTensorReadout_full_value, ← hB, hT] using hi


private def pointTensorOfReadout :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) ≃ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p
  exact (LinearEquiv.ofBijective (originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) (originalTensorReadout_bijective E J g q p)).symm


private theorem readout_pointTensor :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), ∀ (z : EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p)), (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) (pointTensorOfReadout E J g q p z) = z := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p z
  exact (LinearEquiv.ofBijective _ (originalTensorReadout_bijective E J g q p)).apply_symm_apply z


private theorem pointTensor_readout :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), ∀ (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)), pointTensorOfReadout E J g q p ((CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) T) = T := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p T
  exact (LinearEquiv.ofBijective _ (originalTensorReadout_bijective E J g q p)).symm_apply_apply T


def realizingTensor :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (phi : ASDGeometry.Complement G → ℝ), ASDDomains.Sobolev E J atlas g μ Aref Dref degree k → CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k phi v q
  exact pointTensorOfReadout E J g q degree (phi q • (ASDDomains.zeroJet E J atlas g μ Aref Dref degree k v) q)

open private OrderedSplit OrderedSplit.left OrderedSplit.right pack pack_zero splits
  leftDirections rightDirections parts from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private noDirections scalarWord list_split_sum directionMap pack_directionMap
  derivativeDirections originalDirections pack_eta split_rank
  insertLpSlot insertLpSlot_same mask assembled_read lp_read_list_coord from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

private theorem weight_native_oneform
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let r := ASDDomains.coefficientDimension
    let b := ASDDomains.coefficientBasis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Tensor := ASDAdjoint.CovariantTensor E
    let Core (k : ℕ) := ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k
    let Jt (k : ℕ) := ASDDomains.jetMap E J S.atlas g μ A D 1 k
    ∀ (k l : ℕ), l ≤ k →
      (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
      (∀ a : P, @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
        (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
      ∀ (region : Bool → Set P),
        (∀ e, IsOpen (region e)) →
        (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
          (fun e : Bool => e = false) →
        ∃ W : ASDDomains.JetSpace μ 1 k →L[ℝ] ASDDomains.JetSpace μ 1 l,
          (∀ a : Core k, ∃ v : Core l, W (Jt k a) = Jt l v ∧
            v.val.val = fun q => S.weight q • a.val.val q) ∧
          ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 k)),
            (X : Set (ASDDomains.JetSpace μ 1 k)) = ASDDomains.SobolevJetSet E J S.atlas g μ A D 1 k →
            ∀ x : X, (fun q => (W x.val).ofLp 0 q) =ᵐ[μ]
              fun q => S.weight q • x.val.ofLp 0 q := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let g := S.metricData.metric
  let A := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Tensor := ASDAdjoint.CovariantTensor E
  let Smooth {p : ℕ} (T : Tensor p) := CovariantSobolev.SmoothTensor ad T
  let Core (k : ℕ) := ASDDomains.OrbifoldCore E J S.atlas g μ A Dref 1 k
  let Jt (k : ℕ) := ASDDomains.jetMap E J S.atlas g μ A Dref 1 k
  let Jet {p : ℕ} (T : Tensor p) (j : ℕ) (q : P) := CovariantSobolev.jetAt ad g Dref.val T j q
  let Z (j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) 1 j
  let I (j : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := r) 1 j
  let read (T : Tensor 1) (j : ℕ) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j
  let r0 (T : Tensor 1) (q : P) := originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b (T q)
  intro k l hkl hPos hTan region hOpen hRegion hRegular
  classical
  obtain ⟨_, _, _, hLift⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hRegular
  have hOrb : ASDDomains.OrbifoldScalar E S.atlas S.weight := by
    intro s
    obtain ⟨w,hw,hRead,hDeck,_⟩ := hLift s
    exact ⟨w,hw,hRead,hDeck⟩
  obtain ⟨hw, _, hMeasured⟩ :=
    OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hTan (fun e => e = false) hRegular region hOpen hRegion
  have hJetZero {p : ℕ} (T : Tensor p) (q : P) (v : Fin p → Tan q) :
      Jet T 0 q v = T q v := by
    change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
    exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have weighted_product_1 (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
      (T : Tensor 1) (hT : Smooth T) (j : ℕ) (q : P)
      (d : Fin j → Tan q) (v : Fin 1 → Tan q) :
      Jet (fun x => a x • T x) j q (pack 1 j d v) =
        ((splits j).map (fun z =>
          originalRealScalarJet g a ha (OrderedSplit.left z) q
            (scalarWord (leftDirections z d)) •
          Jet T (OrderedSplit.right z) q
            (pack 1 (OrderedSplit.right z) (rightDirections z d) v))).sum := by
    let Ta := originalRealScalarTensor a
    let hTa := original_real_scalar_tensor_smooth a ha
    let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let realEval (q : P) (m : ℕ) := CovariantSobolev.jetAt ℝ g Dr Ta m q
    have realJetEq (m : ℕ) (v : Fin (CovariantSobolev.tensorRank 0 m) → Tan q) :
        realEval q m v = originalRealScalarJet g a ha m q v :=
      (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr Ta hTa
        original_real_trivial_covariant_derivative_smooth_on m q) v).symm
    obtain ⟨C, _, _, hC⟩ :=
      OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
        S hGeom 0 1 Ta T hTa hT
    have append_empty (q : P) (v : Fin 1 → Tan q) :
        Fin.append (noDirections : Fin 0 → Tan q) v = v := by
      funext i
      fin_cases i
      rfl
    have hCval : C = fun q => a q • T q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have hh := hC q 0 noDirections noDirections v
      change Jet C 0 q (pack 1 0 noDirections (Fin.append noDirections v)) =
        (realEval q 0 (pack 0 0 noDirections noDirections)) • Jet T 0 q (pack 1 0 noDirections v) + 0 at hh
      simp only [add_zero, append_empty, pack_zero, hJetZero] at hh
      change C q v = (Ta q noDirections) • T q v at hh
      exact hh
    have hh := hC q j d noDirections v
    change Jet C j q (pack 1 j d (Fin.append noDirections v)) =
      ((parts (List.ofFn d)).map (fun ab =>
        (realEval q ab.1.length (pack 0 ab.1.length ab.1.get noDirections)) •
          Jet T ab.2.length q (pack 1 ab.2.length ab.2.get v))).sum at hh
    rw [hCval] at hh
    simp only [append_empty] at hh
    refine hh.trans ((list_split_sum d (fun n m da du =>
      realEval q n (scalarWord da) • Jet T m q (pack 1 m du v))).trans ?_)
    simp only [realJetEq]
  let Frame (q : P) {n : ℕ} (d : Fin n → Fin 4) :=
    directionMap (CovariantSobolev.metricFrame g q) d
  let source {j : ℕ} (a : I j) (o : OrderedSplit j) : I (OrderedSplit.right o) :=
    (pack 1 (OrderedSplit.right o) (rightDirections o (derivativeDirections 1 j a.1))
      (originalDirections 1 j a.1), a.2)
  let coeff {j : ℕ} (a : I j) (o : OrderedSplit j) (q : P) :=
    originalRealScalarJet g S.weight hw (OrderedSplit.left o) q
      (Frame q (scalarWord (leftDirections o (derivativeDirections 1 j a.1))))
  let CF (q : P) := originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
  have read_entry (T : Tensor 1) (j : ℕ) (q : P) (a : I j) :
      read T j q a = CF q (Jet T j q (Frame q a.1)) a.2 := by
    simp only [read,CovariantSobolev.weightedJet,PiLp.toLp_apply,one_mul,CF]
    rfl
  have product_coeff (T : Tensor 1) (hT : Smooth T) (j : ℕ) (q : P) (a : I j) :
      read (fun x => S.weight x • T x) j q a =
        ((splits j).map fun o => coeff a o q * read T (OrderedSplit.right o) q (source a o)).sum := by
    let d := derivativeDirections 1 j a.1
    let v := originalDirections 1 j a.1
    let Proj : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := PiLp.proj 2 _ a.2
    have hFrame : Frame q a.1 = pack 1 j (Frame q d) (Frame q v) :=
      (congrArg (Frame q) (pack_eta 1 j a.1)).symm.trans
        (pack_directionMap (CovariantSobolev.metricFrame g q) 1 j d v)
    rw [read_entry]
    change Proj (CF q (Jet (fun x => S.weight x • T x) j q (Frame q a.1))) = _
    rw [hFrame, weighted_product_1 S.weight hw T hT, map_list_sum, map_list_sum]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro o _
    have hLeft : Frame q (scalarWord (leftDirections o d)) =
        scalarWord (leftDirections o (Frame q d)) := by
      calc
        _ = pack 0 (OrderedSplit.left o) (Frame q (leftDirections o d))
            (Frame q (noDirections : Fin 0 → Fin 4)) :=
          pack_directionMap (CovariantSobolev.metricFrame g q) 0 _ _ _
        _ = _ := congrArg (pack 0 (OrderedSplit.left o) (leftDirections o (Frame q d)))
          (Subsingleton.elim _ _)
    have hRight : Frame q (source a o).1 =
        pack 1 (OrderedSplit.right o) (rightDirections o (Frame q d)) (Frame q v) :=
      pack_directionMap (CovariantSobolev.metricFrame g q) 1 (OrderedSplit.right o) _ _
    rw [read_entry]
    change Proj (CF q (_ • Jet T (OrderedSplit.right o) q _)) =
      coeff a o q * Proj (CF q (Jet T (OrderedSplit.right o) q (Frame q (source a o).1)))
    rw [map_smul,map_smul,smul_eq_mul,hRight]
    have hh : coeff a o q = originalRealScalarJet g S.weight hw (OrderedSplit.left o) q
        (scalarWord (leftDirections o (Frame q d))) :=
      congrArg (originalRealScalarJet g S.weight hw (OrderedSplit.left o) q) hLeft
    rw [hh]
  let High := ASDDomains.JetSpace μ 1 k
  let sourceOrder (j : Fin (l+1)) (o : OrderedSplit j.val) : Fin (k+1) :=
    ⟨OrderedSplit.right o, Nat.lt_succ_of_le (calc
      OrderedSplit.right o ≤ OrderedSplit.left o + OrderedSplit.right o := Nat.le_add_left _ _
      _ = j.val := split_rank o
      _ ≤ l := Nat.le_of_lt_succ j.isLt
      _ ≤ k := hkl)⟩
  have term (j : Fin (l+1)) (a : I j.val) (o : OrderedSplit j.val) :
      ∃ M : High →L[ℝ] Lp (Z j.val) 2 μ, ∀ x : High,
        (fun q => M x q a) =ᵐ[μ]
          fun q => coeff a o q * (x.ofLp (sourceOrder j o) q) (source a o) := by
    let n := OrderedSplit.left o
    let m := OrderedSplit.right o
    let d := scalarWord (leftDirections o (derivativeDirections 1 j.val a.1))
    obtain ⟨C, hC, hBound⟩ := hMeasured n
    have hMeas : Measurable (coeff a o) := by
      have hh := hw.continuous.measurable.mul (hBound d).1
      convert hh using 1
      funext q
      change _ = S.weight q * ((S.weight q)⁻¹ * _)
      rw [← mul_assoc,mul_inv_cancel₀ (hPos q).1.ne',one_mul]
      rfl
    have hB (q : P) : ‖coeff a o q‖ ≤ C := by
      have hb := ((hBound d).2.2.1 q).1
      have h := mul_le_of_le_one_left (norm_nonneg ((S.weight q)⁻¹ * coeff a o q)) (hPos q).2
      change ‖(S.weight q)⁻¹ * coeff a o q‖ ≤ C at hb
      have hc : S.weight q * ((S.weight q)⁻¹ * coeff a o q) = coeff a o q := by
        rw [← mul_assoc,mul_inv_cancel₀ (hPos q).1.ne',one_mul]
      have hq : S.weight q * ‖(S.weight q)⁻¹ * coeff a o q‖ = ‖coeff a o q‖ := by
        calc
          _ = ‖S.weight q * ((S.weight q)⁻¹ * coeff a o q)‖ := by
            rw [norm_mul (S.weight q) ((S.weight q)⁻¹ * coeff a o q),
              Real.norm_of_nonneg (hPos q).1.le]
          _ = _ := congrArg norm hc
      exact hq ▸ h.trans hb
    obtain ⟨M, _, hM⟩ := bounded_real_scalar_L2_multiplier μ (F := Z j.val)
      (coeff a o) hMeas C hC.le hB
    let pos := sourceOrder j o
    let sel : Z m →L[ℝ] Z j.val :=
      (insertLpSlot (F := fun _ : I j.val => ℝ) a).comp (PiLp.proj 2 _ (source a o))
    let input : High →L[ℝ] Lp (Z j.val) 2 μ := (sel.compLpL 2 μ).comp (PiLp.proj 2 _ pos)
    refine ⟨M.comp input, fun x => ?_⟩
    filter_upwards [hM (input x),sel.coeFn_compLpL (x.ofLp pos)] with q hq hsel
    change M (input x) q a = _
    rw [hq, PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hins : (sel (x.ofLp pos q)).ofLp a = (x.ofLp pos q) (source a o) := by
      exact insertLpSlot_same (F := fun _ : I j.val => ℝ) a
        ((x.ofLp pos q) (source a o))
    exact (congrArg (fun z : Z j.val => z a) hsel).trans hins
  choose M hM using term
  let entries (j : Fin (l+1)) (a : I j.val) : High →L[ℝ] Lp (Z j.val) 2 μ :=
    ((splits j.val).map (M j a)).sum
  let slot (j : Fin (l+1)) : High →L[ℝ] Lp (Z j.val) 2 μ :=
    ∑ a : I j.val, ((mask a).compLpL 2 μ).comp (entries j a)
  let Low := ASDDomains.JetSpace μ 1 l
  let W : High →L[ℝ] Low :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin (l+1) => Lp (Z j.val) 2 μ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi slot)
  have hReadCore (a : Core k) (j : Fin (l+1)) :
      (fun q => (W (Jt k a)).ofLp j q) =ᵐ[μ]
        read (fun q => S.weight q • a.val.val q) j.val := by
    have hCoe : ∀ i : Fin (k+1), (fun q => (Jt k a).ofLp i q) =ᵐ[μ] read a.val.val i.val :=
      fun i => (a.val.property.2 i).coeFn_toLp
    have hEntry (i : I j.val) :
        (fun q => entries j i (Jt k a) q i) =ᵐ[μ]
          fun q => read (fun q => S.weight q • a.val.val q) j.val q i := by
      let x := Jt k a
      let f (o : OrderedSplit j.val) (q : P) : Z j.val :=
        WithLp.toLp 2 (fun _ => coeff i o q * read a.val.val (OrderedSplit.right o) q (source i o))
      have hTerm (o : OrderedSplit j.val) :
          (fun q => M j i o x q i) =ᵐ[μ] fun q => f o q i := by
        filter_upwards [hM j i o x,ae_all_iff.mpr hCoe] with q hq hall
        rw [hq,hall]
      have hSum := lp_read_list_coord (splits j.val) (fun o => M j i o x) i
        (fun o q => f o q i) (fun o _ => hTerm o)
      filter_upwards [hSum] with q hq
      rw [show entries j i x = ((splits j.val).map (fun o => M j i o x)).sum by
        change ((splits j.val).map (M j i)).sum x = _
        exact map_list_sum (ContinuousLinearMap.apply ℝ _ x) _ |>.trans (congrArg List.sum List.map_map)]
      exact hq.trans (product_coeff a.val.val a.val.property.1 j.val q i).symm
    change (fun q => slot j (Jt k a) q) =ᵐ[μ] _
    have hSum : slot j (Jt k a) =
        ∑ i : I j.val, (mask i).compLpL 2 μ (entries j i (Jt k a)) := by
      simp only [slot,sum_apply]
      exact Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hSum]
    exact assembled_read (fun i => entries j i (Jt k a)) _ hEntry
  have hCore (a : Core k) : ∃ v : Core l, W (Jt k a) = Jt l v ∧
      v.val.val = fun q => S.weight q • a.val.val q := by
    let v : Tensor 1 := fun q => S.weight q • a.val.val q
    have hMem (j : Fin (l+1)) : MemLp (read v j.val) 2 μ :=
      (Lp.memLp ((W (Jt k a)).ofLp j)).ae_eq (hReadCore a j)
    let c : Core l := ⟨⟨v,original_smooth_scalar_mul_tensor E J _ hw 1 _ a.val.property.1,hMem⟩,
      original_orbifold_scalar_mul_tensor E S.atlas _ hOrb 1 _ a.property⟩
    refine ⟨c, ?_, rfl⟩
    apply WithLp.ofLp_injective 2
    funext j
    apply Lp.ext
    exact (hReadCore a j).trans (hMem j).coeFn_toLp.symm
  refine ⟨W,hCore,?_⟩
  intro X hX x
  obtain ⟨mul, _, hMul⟩ := bounded_real_scalar_L2_multiplier μ (F := Z 0)
    S.weight hw.continuous.measurable 1 zero_le_one
    (fun q => by rw [Real.norm_of_nonneg (hPos q).1.le]; exact (hPos q).2)
  let hi : High →L[ℝ] Lp (Z 0) 2 μ := PiLp.proj 2 _ 0
  let lo : Low →L[ℝ] Lp (Z 0) 2 μ := PiLp.proj 2 _ 0
  have heq (a : Core k) : lo (W (Jt k a)) = mul (hi (Jt k a)) := by
    apply Lp.ext
    filter_upwards [hReadCore a 0,hMul (hi (Jt k a)),
      (a.val.property.2 (0 : Fin (k+1))).coeFn_toLp] with q hq hm ha
    change (W (Jt k a)).ofLp 0 q = mul (hi (Jt k a)) q
    rw [hq,hm,show hi (Jt k a) q = read a.val.val 0 q from ha]
    have hRead0 (T : Tensor 1) : read T 0 q = r0 T q := by
      apply PiLp.ext
      intro i
      simp only [read,r0,CovariantSobolev.weightedJet,CovariantSobolev.jetAt,
        CovariantSobolev.iteratedCovariantJet,one_mul,originalTensorReadout_full_value]
      congr 2
      funext v
      exact FiberBundle.extend_apply_self _ _
    change read (fun q => S.weight q • a.val.val q) 0 q =
      S.weight q • read a.val.val 0 q
    rw [hRead0,hRead0]
    change originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b
      (S.weight q • a.val.val q) = _
    rw [map_smul]
  have hClosed : IsClosed {z : High | lo (W z) = mul (hi z)} :=
    isClosed_eq (lo.continuous.comp W.continuous) (mul.continuous.comp hi.continuous)
  have hx : x.val ∈ closure (range (Jt k)) := by
    have h : x.val ∈ (X : Set High) := x.property
    rw [hX] at h
    exact h
  have hTo : x.val ∈ {z : High | lo (W z) = mul (hi z)} :=
    closure_minimal (by rintro z ⟨a, rfl⟩; exact heq a) hClosed hx
  change lo (W x.val) = mul (hi x.val) at hTo
  change (fun q => lo (W x.val) q) =ᵐ[μ] _
  rw [hTo]
  exact hMul (hi x.val)

theorem the_actual_high_native_chart_recovers_the_same_physical_reads_and_original_configuration :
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
          ∃ (encAh : Ah ≃ₜ Sob 1 s) (encXh : Xh → Sob 0 (s+1))
            (readAh : Ah → Tensor 1) (readDh : Xh → Tensor 0)
            (cartan : Xh →L[ℝ] ℝ) (Wphi : Ah →L[ℝ] X 1 (s-1))
            (incl : Ah → S.Configuration),
            (∀ x, (encAh x).val = x.val) ∧
            Continuous encXh ∧ (∀ d, (encXh d).val = (WithLp.ofLp d).1.val) ∧
            (∀ d, cartan d = (WithLp.ofLp d).2) ∧
            CovariantSobolev.SmoothTensor ad cR ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR ∧
            (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s
              S.weight (encAh x) (readAh x)) ∧
            (∀ d, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (s+1)
              S.weight (encXh d) (readDh d - cartan d • cR)) ∧
            (∀ d : Xh, Continuous (fun q : P =>
              (⟨q,readDh d q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))) ∧
            (∀ x y : Ah, ∀ t : ℝ, readAh (x+t•y) = readAh x+t•readAh y) ∧
            (∀ d e : Xh, ∀ t : ℝ, readDh (d+t•e) = readDh d+t•readDh e) ∧
            (∀ (a : Core 1 s) (x : Ah), x.val = coreJet 1 s a →
              readAh x = (fun q : P => S.weight q • a.val.val q) ∧
              ∃ v : Core 1 (s-1), (Wphi x).val = coreJet 1 (s-1) v ∧
                v.val.val = readAh x) ∧
            (∀ (a : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) a →
              ∀ c : ℝ, readDh (WithLp.toLp 2 (x,c)) =
                (fun q : P => S.weight q • a.val.val q) + c • cR) ∧
            Continuous incl ∧ Function.Injective incl ∧ incl 0 = A.val ∧
            (∀ x, (incl x).val = A.val.val + (Wphi x).val) ∧
            (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1)
              (fun _ => 1) (incl x) (aRef+readAh x)) ∧
            ∀ (d : Xh) (xlo : X 0 2) (T : Tensor 0),
              xlo.val.ofLp 0 = (WithLp.ofLp d).1.val.ofLp 0 → Phys 0 2 xlo T →
              (∀ᵐ q ∂μ, (readDh d - cartan d • cR) q = T q) ∧
              (Continuous (fun q : P => (⟨q,T q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) →
                readDh d - cartan d • cR = T) := by
  classical
  intro K disk ν omega S
  dsimp only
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
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let Tensor := ASDAdjoint.CovariantTensor E
  let s := S.order
  let Jet := fun p k => ASDDomains.JetSpace μ p k
  let Native := fun p k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let Sob := fun p k => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k
  let Core := fun p k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k
  let Jt := fun p k => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k
  intro hGeom hRegular hPos hTan hAdj region readTime hOpen hDis hRegion hTime ζ hζ hζPar X hX
  let Ah := X 1 s
  let Xh := WithLp 2 (X 0 (s+1) × ℝ)
  let enc (p k : ℕ) : X p k ≃ₜ Sob p k := Homeomorph.setCongr (hX p k)
  let R (p : ℕ) (q : P) :=
    originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ad g q b
  let physical (p k : ℕ) (w : P → ℝ) (x : Sob p k) (T : Tensor p) :=
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k w x T
  let χ (q : P) := if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0
  let cR : Tensor 0 := fun q => χ q • ζ q
  intro q₀ A aRef hRef
  have hs : 4 ≤ s := hGeom.order_admissible
  obtain ⟨ev1,M1,hN1,hC1,hL1⟩ := actual_core_read_raw S hGeom q₀ 1 s hs (X 1 s) (hX 1 s)
  obtain ⟨ev0,M0,hN0,hC0,hL0⟩ := actual_core_read_raw S hGeom q₀ 0 (s+1)
    (by omega) (X 0 (s+1)) (hX 0 (s+1))
  obtain ⟨_, hw, _⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hRegular
  obtain ⟨hcR, hcRO, _⟩ :=
    OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport.the_same_incoming_cartan_and_normalized_reference_shell_are_orbifold_smooth_with_exact_higher_support
      S hGeom hRegular region readTime hOpen hDis hRegion hTime ζ hζ hζPar
  let pr := (WithLp.prodContinuousLinearEquiv 2 ℝ (X 0 (s+1)) ℝ).toContinuousLinearMap
  let first : Xh →L[ℝ] X 0 (s+1) := (ContinuousLinearMap.fst ℝ (X 0 (s+1)) ℝ).comp pr
  let cartan : Xh →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (X 0 (s+1)) ℝ).comp pr
  let encXh : Xh → Sob 0 (s+1) := fun d => enc 0 (s+1) (first d)
  let sectionRead (p k : ℕ) (ev : P → X p k →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p))
      (x : X p k) : Tensor p :=
    fun q => pointTensorOfReadout E J g q p (S.weight q • ev q x)
  let readAh : Ah → Tensor 1 := sectionRead 1 s ev1
  let rd : X 0 (s+1) → Tensor 0 := sectionRead 0 (s+1) ev0
  let readDh : Xh → Tensor 0 := fun d => rd (first d) + cartan d • cR
  have hRval (p : ℕ) (T : Tensor p) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q = R p q (T q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor, R, originalTensorReadout_full_value, one_mul]
  have hRead (p k : ℕ) (ev : P → X p k →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p))
      (x : X p k) (h : (fun q => ev q x) =ᵐ[μ] fun q => x.val.ofLp 0 q) :
      physical p k S.weight (enc p k x) (sectionRead p k ev x) := by
    change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1)
      (sectionRead p k ev x) q) =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q)
    filter_upwards [h] with q hq
    rw [hRval]
    change R p q (pointTensorOfReadout E J g q p (S.weight q • ev q x)) = _
    rw [show R p q _ = S.weight q • ev q x from
      readout_pointTensor E J g q p _,hq]
  have hCore (p k : ℕ) (ev : P → X p k →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p))
      (a : Core p k) (x : X p k) (h : ∀ q, ev q x = R p q (a.val.val q)) :
      sectionRead p k ev x = fun q => S.weight q • a.val.val q := by
    funext q
    change pointTensorOfReadout E J g q p (S.weight q • ev q x) = _
    rw [h q, map_smul]
    exact congrArg (S.weight q • ·) (pointTensor_readout E J g q p (a.val.val q))
  have hLinear (p k : ℕ) (ev : P → X p k →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p))
      (x y : X p k) (t : ℝ) :
      sectionRead p k ev (x+t • y) =
        sectionRead p k ev x + t • sectionRead p k ev y := by
    funext q
    let I := pointTensorOfReadout E J g q p
    change I (S.weight q • ev q (x+t • y)) =
      I (S.weight q • ev q x) + t • I (S.weight q • ev q y)
    simp only [map_add,map_smul,smul_add,smul_comm (S.weight q) t]
  have hReal1 (x : Ah) : physical 1 s S.weight (enc 1 s x) (readAh x) :=
    hRead 1 s ev1 x (hL1 x)
  have hReal0 (x : X 0 (s+1)) : physical 0 (s+1) S.weight (enc 0 (s+1) x) (rd x) :=
    hRead 0 (s+1) ev0 x (hL0 x)
  have hrd (d : Xh) : readDh d - cartan d • cR = rd (first d) := by
    dsimp only [readDh]
    exact add_sub_cancel_right _ _
  have hContinuity (x : X 0 (s+1)) :
      Continuous (fun q => (⟨q,rd x q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) := by
    have hx : x.val ∈ closure (range (Jt 0 (s+1))) := by
      have h : x.val ∈ (X 0 (s+1) : Set _) := x.property
      rw [hX] at h
      exact h
    obtain ⟨v,hv⟩ := mem_closure_iff_seq_limit.mp hx
    choose a ha using hv.1
    let xn (n : ℕ) : X 0 (s+1) := ⟨v n, by
      change v n ∈ (X 0 (s+1) : Set _)
      rw [hX]
      exact subset_closure (hv.1 n)⟩
    have ht : Tendsto xn atTop (𝓝 x) :=
      Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr hv.2
    have hcn (n : ℕ) : rd (xn n) = fun q => S.weight q • (a n).val.val q :=
      hCore 0 (s+1) ev0 (a n) (xn n) (hC0 (a n) (xn n) (ha n).symm)
    apply physical_scalar_uniform_extension S (fun n => rd (xn n)) (rd x)
    · intro n
      rw [hcn n]
      exact continuous_section_smul (F := ad)
        (smooth_scalar_totalSpace E J (a n).val.val (a n).val.property.1) hw.continuous
    · let C := ‖originalCFCCoefficientSlot r 0 (0 : Fin 0 → Fin 4)‖
      have ht0 : Tendsto (fun n => (C*M0)*‖xn n-x‖) atTop (𝓝 0) := by
        simpa only [sub_self,norm_zero,mul_zero] using
          tendsto_const_nhds.mul ((ht.sub tendsto_const_nhds).norm : Tendsto
            (fun n => ‖xn n-x‖) atTop (𝓝 ‖x-x‖))
      intro ε hε
      filter_upwards [(tendsto_order.1 ht0).2 ε hε] with n hn q
      apply lt_of_le_of_lt _ hn
      let T : Tensor 0 := rd (xn n) - rd x
      have hR : R 0 q (T q) = S.weight q • ev0 q (xn n-x) := by
        change R 0 q (rd (xn n) q - rd x q) = _
        rw [map_sub,map_sub,smul_sub]
        exact congrArg₂ (· - ·)
          (readout_pointTensor E J g q 0 _) (readout_pointTensor E J g q 0 _)
      change ‖T q 0‖ ≤ _
      calc
        _ ≤ C * ‖R 0 q (T q)‖ := physical_scalar_fiber_read_norm S q T
        _ ≤ C * (M0 * ‖xn n-x‖) := by
          rw [hR,norm_smul,Real.norm_of_nonneg (hPos q).1.le]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (mul_le_of_le_one_left (norm_nonneg _) (hPos q).2).trans
            (((ev0 q).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hN0 q) (norm_nonneg _)))
        _ = _ := by ring
  let l := s-1
  obtain ⟨W,hWCore,hWZero⟩ := weight_native_oneform S hGeom s l (by omega)
    hPos hTan region hOpen hRegion hRegular
  have hWRange (x : Ah) : W x.val ∈ X 1 l := by
    change W x.val ∈ (X 1 l : Set (Jet 1 l))
    rw [hX]
    change x.val ∈ W ⁻¹' closure (range (Jt 1 l))
    have hx : x.val ∈ closure (range (Jt 1 s)) := by
      have h : x.val ∈ (X 1 s : Set _) := x.property
      rw [hX] at h
      exact h
    apply closure_minimal _ (isClosed_closure.preimage W.continuous) hx
    rintro _ ⟨a,rfl⟩
    obtain ⟨v,hv,_⟩ := hWCore a
    change W (Jt 1 s a) ∈ closure (range (Jt 1 l))
    have hv' : W (Jt 1 s a) = Jt 1 l v := hv
    rw [hv']
    exact subset_closure (mem_range_self v)
  let Wphi : Ah →L[ℝ] X 1 l := ((W.comp (X 1 s).subtypeL)).codRestrict _ hWRange
  let incl : Ah → S.Configuration := fun x => enc 1 l ((enc 1 l).symm A.val + Wphi x)
  have hInclVal (x : Ah) : (incl x).val = A.val.val + (Wphi x).val := rfl
  have hRealW (x : Ah) : physical 1 l (fun _ => 1) (enc 1 l (Wphi x)) (readAh x) := by
    have hr := hReal1 x
    have hz := hWZero (X 1 s) (hX 1 s) x
    change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (readAh x) q)
      =ᵐ[μ] (fun q => (1 : ℝ) • (W x.val).ofLp 0 q)
    simpa only [one_smul] using hr.trans hz.symm
  refine ⟨enc 1 s,encXh,readAh,readDh,cartan,Wphi,incl,
    fun x => rfl,(enc 0 (s+1)).continuous.comp first.continuous,fun d => rfl,fun d => rfl,
    hcR,hcRO,hReal1,?_,?_,hLinear 1 s ev1,?_,?_,?_,?_,?_,?_,hInclVal,?_,?_⟩
  · intro d
    rw [hrd]
    exact hReal0 (first d)
  · intro d
    exact continuous_section_add (F := ad) (hContinuity (first d))
      (continuous_section_smul (F := ad) (smooth_scalar_totalSpace E J cR hcR) continuous_const)
  · intro d e t
    simp only [readDh,map_add,map_smul,hLinear 0 (s+1) ev0,rd]
    let a := sectionRead 0 (s+1) ev0 (first d)
    let b := sectionRead 0 (s+1) ev0 (first e)
    have hSum : (cartan d + t * cartan e) • cR =
        cartan d • cR + (t * cartan e) • cR :=
      add_smul (cartan d) (t * cartan e) cR
    have hProd : t • (b + cartan e • cR) = t • b + (t * cartan e) • cR :=
      (smul_add t b (cartan e • cR)).trans
        (congrArg (fun u : Tensor 0 => t • b + u) (mul_smul t (cartan e) cR).symm)
    change a + t • b + (cartan d + t * cartan e) • cR =
      a + cartan d • cR + t • (b + cartan e • cR)
    rw [hSum,hProd]
    abel
  · intro a x hx
    have hr := hCore 1 s ev1 a x (hC1 a x hx)
    refine ⟨hr,?_⟩
    obtain ⟨v,hv,hv'⟩ := hWCore a
    exact ⟨v, (congrArg W hx).trans hv,hv'.trans hr.symm⟩
  · intro a x hx c
    change rd x + c • cR = _
    rw [show rd x = _ from hCore 0 (s+1) ev0 a x (hC0 a x hx)]
  · exact (enc 1 l).continuous.comp (continuous_const.add Wphi.continuous)
  · intro x y h
    have hWxy : W x.val = W y.val := add_left_cancel (congrArg Subtype.val h)
    have ha := hWZero (X 1 s) (hX 1 s) x
    have hb := hWZero (X 1 s) (hX 1 s) y
    have hv : x.val.ofLp 0 = y.val.ofLp 0 := by
      apply Lp.ext
      filter_upwards [ha,hb] with q hqa hqb
      have h0 : S.weight q • x.val.ofLp 0 q = S.weight q • y.val.ofLp 0 q :=
        hqa.symm.trans (by simpa only [hWxy] using hqb)
      exact smul_right_injective _ (hPos q).1.ne' h0
    have he := AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 1 s hGeom.volume
    exact (enc 1 s).injective (he hv)
  · dsimp only [incl]
    rw [map_zero,add_zero,(enc 1 l).apply_symm_apply]
  · intro x
    have hwx := hRealW x
    have hAdd := Lp.coeFn_add (A.val.val.ofLp 0) ((Wphi x).val.ofLp 0)
    have hr : physical 1 l (fun _ => 1) A.val aRef := hRef
    change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (aRef+readAh x) q)
      =ᵐ[μ] (fun q => (1 : ℝ) • (incl x).val.ofLp 0 q)
    filter_upwards [hr,hwx,hAdd] with q hA hXq hadd
    rw [hRval,Pi.add_apply,map_add,← hRval,← hRval]
    change _ = (1 : ℝ) • (incl x).val.ofLp 0 q
    rw [hA,hXq,hInclVal]
    change (1 : ℝ) • (A.val.val.ofLp 0) q + (1 : ℝ) • ((Wphi x).val.ofLp 0) q =
      (1 : ℝ) • (A.val.val.ofLp 0 + (Wphi x).val.ofLp 0) q
    simpa only [one_smul,Pi.add_apply] using hadd.symm
  · intro d xlo T hEq hT
    let x := first d
    have hhi := hReal0 x
    have hlo : physical 0 2 S.weight (enc 0 2 xlo) T := hT
    have hAE : ∀ᵐ q ∂μ, rd x q = T q := by
      filter_upwards [hhi,hlo] with q hhi hlo
      change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (rd x) q =
        S.weight q • x.val.ofLp 0 q at hhi
      change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q =
        S.weight q • xlo.val.ofLp 0 q at hlo
      rw [hRval] at hhi hlo
      have hEq' : xlo.val.ofLp 0 = x.val.ofLp 0 := hEq
      rw [hEq'] at hlo
      exact (originalTensorReadout_bijective E J g q 0).1 (hhi.trans hlo.symm)
    rw [hrd]
    exact ⟨hAE,fun hTcont => continuous_scalar_ae_unique S hGeom (rd x) T
      hAE (hContinuity x) hTcont⟩


end KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
