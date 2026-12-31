import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps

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
open OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps
open private selectCFCSlot selectCFCSlot_apply nativeBracketHasFixedCFCValue from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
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
namespace KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket

universe u

private abbrev Z (p n : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p n
private abbrev V := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)

private def bracketSlot (p n : ℕ) : V →L[ℝ] Z p n →L[ℝ] Z p n :=
  let d := ASDDomains.coefficientDimension
  let b := originalModelCFCCommutator d ASDDomains.coefficientBasis
  let F (j : V) : Z p n →ₗ[ℝ] Z p n :=
    { toFun := fun x => WithLp.toLp 2 fun i =>
        b (selectCFCSlot d p n i.1 x) j i.2
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        change b (selectCFCSlot d p n i.1 (x+y)) j i.2 =
          b (selectCFCSlot d p n i.1 x) j i.2 + b (selectCFCSlot d p n i.1 y) j i.2
        simp only [map_add, add_apply]
        rfl
      map_smul' := by
        intro r x
        apply PiLp.ext
        intro i
        change b (selectCFCSlot d p n i.1 (r • x)) j i.2 =
          r • (b (selectCFCSlot d p n i.1 x) j i.2)
        simp only [map_smul, smul_apply]
        rfl }
  let A : V →ₗ[ℝ] Z p n →L[ℝ] Z p n :=
    { toFun := fun j => (F j).toContinuousLinearMap
      map_add' := by
        intro j k
        apply ContinuousLinearMap.ext
        intro x
        apply PiLp.ext
        intro i
        change b (selectCFCSlot d p n i.1 x) (j+k) i.2 =
          b (selectCFCSlot d p n i.1 x) j i.2 + b (selectCFCSlot d p n i.1 x) k i.2
        simp only [map_add]
        rfl
      map_smul' := by
        intro r j
        apply ContinuousLinearMap.ext
        intro x
        apply PiLp.ext
        intro i
        change b (selectCFCSlot d p n i.1 x) (r • j) i.2 =
          r • (b (selectCFCSlot d p n i.1 x) j i.2)
        simp only [map_smul]
        rfl }
  A.toContinuousLinearMap

private theorem bracketSlot_apply (p n : ℕ) (j : V) (x : Z p n)
    (i : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) p n) :
    bracketSlot p n j x i =
      originalModelCFCCommutator ASDDomains.coefficientDimension ASDDomains.coefficientBasis
        (selectCFCSlot ASDDomains.coefficientDimension p n i.1 x) j i.2 := rfl

private theorem measured_axis
    {P : Type u} [MeasurableSpace P] (μ : Measure P) (a : P → V) (ha : MemLp a ∞ μ) :
    ∀ p k : ℕ,
      ∃ L : (CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ p k) →L[ℝ] (CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ p k),
        ∀ x (i : Fin (k+1)), ∀ᵐ q ∂μ, L x i q = bracketSlot p i.val (a q) (x i q) := by
  intro p k
  let _ : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let op (i : Fin (k+1)) := (bracketSlot p i.val).holderL μ ∞ 2 2 (ha.toLp a)
  let L : (CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ p k) →L[ℝ] (CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ p k) :=
    sameFiniteNativeJetMap op
  refine ⟨L,?_⟩
  intro x i
  filter_upwards [(bracketSlot p i.val).coeFn_holder (r := 2) (ha.toLp a) (x i),
    ha.coeFn_toLp] with q hq hq'
  change (bracketSlot p i.val).holder 2 (ha.toLp a) (x i) q = _
  rw [hq,hq']

theorem all_native_slots :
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
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (j : Tensor 0) (hj : CovariantSobolev.SmoothTensor ad j),
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) →
    ∃ A : ∀ (p k : ℕ), X p k →L[ℝ] X p k,
      (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
        (A p k x).val i q =
          WithLp.toLp 2 (fun l : CovariantSobolev.JetIndex (n := 4)
              (r := ASDDomains.coefficientDimension) p i.val =>
            originalModelCFCCommutator ASDDomains.coefficientDimension ASDDomains.coefficientBasis
              (selectCFCSlot ASDDomains.coefficientDimension p i.val l.1 (x.val i q))
              (CF q (j q 0)) l.2)) ∧
      ∀ (p k : ℕ) (b : Core p k) (x : X p k), x.val = jet p k b →
        ∃ z : Core p k, (A p k x).val = jet p k z ∧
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor First
    Br CF TanMap AdjMap hTan hAdj j hj ho hu hD
  let d := ASDDomains.coefficientDimension
  let basis := ASDDomains.coefficientBasis
  let frame (q : P) := CovariantSobolev.metricFrame g q
  let W {p : ℕ} (x : Tensor p) (n : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) x n
  let covJet {p : ℕ} (x : Tensor p) (n : ℕ) :=
    CovariantSobolev.jetAt ad g Dref.val x n
  have jetZero {p : ℕ} (x : Tensor p) (q : P) (v : Fin p → Tan q) :
      covJet x 0 q v = x q v := by
    change x q (fun i => FiberBundle.extend (Model 4) (v i) q) = x q v
    exact congrArg (x q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have readSlot {p : ℕ} (x : Tensor p) (n : ℕ) (q : P)
      (α : Fin (CovariantSobolev.tensorRank p n) → Fin 4) :
      selectCFCSlot d p n α (W x n q) = CF q (covJet x n q (fun i => frame q (α i))) := by
    apply PiLp.ext
    intro k
    simp only [selectCFCSlot_apply, W, CovariantSobolev.weightedJet, one_mul]
    rfl
  let a := fun q : P => CF q (j q 0)
  have ha : MemLp a ∞ μ := by
    letI : MeasurableSpace (Z 0 0) := borel _
    letI : BorelSpace (Z 0 0) := ⟨rfl⟩
    have hW : Measurable (W j 0) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 j hj (fun _ => 1) measurable_const 0
    let projZero := selectCFCSlot d 0 0 (0 : Fin 0 → Fin 4)
    have hab : a = projZero ∘ W j 0 := by
      funext q
      change CF q (j q 0) = selectCFCSlot _ _ _ _ _
      rw [readSlot,jetZero]
      exact congrArg (fun v => CF q (j q v)) (Subsingleton.elim _ _)
    refine memLp_top_of_bound ?_ 1 ?_
    · rw [hab]
      exact projZero.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable
    · exact ae_of_all μ fun q => by
        change ‖CF q (j q 0)‖ ≤ 1
        rw [(CF q).norm_map,hu]
  let tower {p : ℕ} (x : Tensor p) (hx : CovariantSobolev.SmoothTensor ad x)
      (n : ℕ) : Tensor (CovariantSobolev.tensorRank p n) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref x hx n
  have tower_smooth {p : ℕ} (x : Tensor p) (hx : CovariantSobolev.SmoothTensor ad x)
      (n : ℕ) : CovariantSobolev.SmoothTensor ad (tower x hx n) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref x hx n
  have tower_succ {p : ℕ} (x : Tensor p) (hx : CovariantSobolev.SmoothTensor ad x)
      (n : ℕ) : tower x hx (n+1) =
        First (CovariantSobolev.tensorRank p n) (tower x hx n) (tower_smooth x hx n) :=
    AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref x hx n
  have tower_read {p : ℕ} (x : Tensor p) (hx : CovariantSobolev.SmoothTensor ad x)
      (n : ℕ) (q : P) (v : Fin (CovariantSobolev.tensorRank p n) → Tan q) :
      tower x hx n q v = covJet x n q v :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref x hx n q) v
  have zero_br (q : P) (y : ASDAdjoint.Fiber E q) : Br q 0 y = 0 := by
    have hswap (a b : ASDAdjoint.Fiber E q) : Br q a b = -Br q b a := by
      apply Subtype.ext
      change (ASDAdjoint.AdjointFiber.toEnd _ a).comp (ASDAdjoint.AdjointFiber.toEnd _ b) -
        (ASDAdjoint.AdjointFiber.toEnd _ b).comp (ASDAdjoint.AdjointFiber.toEnd _ a) = -(_ - _)
      rw [neg_sub]
    have hz : Br q y 0 = 0 := map_zero (originalAdjointCommutatorLinear (E.Fiber q) y)
    rw [hswap,hz,neg_zero]
  have hJets {p : ℕ} (x z : Tensor p) (hx : CovariantSobolev.SmoothTensor ad x)
      (hz : CovariantSobolev.SmoothTensor ad z)
      (hb : ∀ (q : P) (v : Fin p → Tan q), z q v = Br q (x q v) (j q 0))
      (n : ℕ) (q : P) : W z n q = bracketSlot p n (a q) (W x n q) := by
    have hv : ∀ m : ℕ, ∀ (y : P) (v : Fin (CovariantSobolev.tensorRank p m) → Tan y),
        tower z hz m y v = Br y (tower x hx m y v) (j y 0) := by
      intro m
      induction m with
      | zero =>
        intro y v
        rw [tower_read,tower_read,jetZero,jetZero]
        exact hb y v
      | succ m ih =>
        obtain ⟨t,ht,_,hbt,hdt⟩ := first_right_product S hGeom
          (CovariantSobolev.tensorRank p m) (tower x hx m) j (tower_smooth x hx m) hj
        have he : t = tower z hz m := by
          funext y
          apply ContinuousMultilinearMap.ext
          intro v
          exact (hbt y v).trans (ih y v).symm
        subst t
        intro y v
        rw [tower_succ,tower_succ]
        change Fin (CovariantSobolev.tensorRank p m + 1) → Tan y at v
        have h := hdt y (v 0) (Fin.tail v)
        change First _ (tower z hz m) _ y (Fin.cons (v 0) (Fin.tail v)) =
          Br y (First _ _ _ y (Fin.cons (v 0) (Fin.tail v))) (j y 0) -
          Br y (First 0 j hj y (Fin.cons (v 0) (0 : Fin 0 → Tan y))) _ at h
        rw [Fin.cons_self_tail,hD,zero_br,sub_zero] at h
        exact h
    apply PiLp.ext
    intro i
    have he := hv n q (fun k => frame q (i.1 k))
    rw [tower_read,tower_read] at he
    have hslot : selectCFCSlot d p n i.1 (W z n q) =
        originalModelCFCCommutator d basis (selectCFCSlot d p n i.1 (W x n q)) (a q) := by
      rw [readSlot,readSlot,he]
      exact nativeBracketHasFixedCFCValue E J d basis q _ _
    rw [bracketSlot_apply]
    exact congrArg (fun e : V => e i.2) hslot
  have pick (p k : ℕ) :
      ∃ A : X p k →L[ℝ] X p k,
        (∀ (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
          (A x).val i q = bracketSlot p i.val (a q) (x.val i q)) ∧
        ∀ (b : Core p k) (x : X p k), x.val = jet p k b →
          ∃ z : Core p k, (A x).val = jet p k z ∧
            ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0) := by
    obtain ⟨L,hL⟩ := measured_axis μ a ha p k
    have read (b : Core p k) (i : Fin (k+1)) :
        (fun q => jet p k b i q) =ᵐ[μ] W b.val.val i.val :=
      (b.val.property.2 i).coeFn_toLp
    have maps (b : Core p k) : ∃ z : Core p k, L (jet p k b) = jet p k z ∧
        ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0) := by
      obtain ⟨y,hy,hyo,hby,_⟩ := first_right_product S hGeom p b.val.val j b.val.property.1 hj
      have hout (i : Fin (k+1)) :
          (fun q => L (jet p k b) i q) =ᵐ[μ] W y i.val := by
        filter_upwards [hL (jet p k b) i,read b i] with q hq hr
        exact hq.trans ((congrArg (bracketSlot p i.val (a q)) hr).trans
          (hJets _ _ b.val.property.1 hy hby i.val q).symm)
      have hi (i : Fin (k+1)) : MemLp (W y i.val) 2 μ :=
        (memLp_congr_ae (hout i)).mp (Lp.memLp _)
      let z : Core p k := ⟨⟨y,hy,hi⟩,hyo b.property ho⟩
      refine ⟨z,?_,hby⟩
      apply PiLp.ext
      intro i
      exact Lp.ext ((hout i).trans (read z i).symm)
    have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
    have hmap : ∀ x : X p k, L x.val ∈ X p k :=
      maps_core_closure L (jet p k) (jet p k) hX hX (fun b => (maps b).imp fun _ h => h.1)
    let A := (L.domRestrict (X p k)).codRestrict (X p k) hmap
    refine ⟨A,fun x => hL x.val,?_⟩
    intro b x hx
    change ∃ z : Core p k, L x.val = jet p k z ∧ _
    rw [hx]
    exact maps b
  choose A hA using pick
  refine ⟨A,?_,fun p k => (hA p k).2⟩
  intro p k x i
  filter_upwards [(hA p k).1 x i] with q hq
  rw [hq]
  apply PiLp.ext
  intro l
  exact bracketSlot_apply p i.val (a q) (x.val i q) l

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
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (j : Tensor 0) (hj : CovariantSobolev.SmoothTensor ad j),
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) →
    ∃ A : ∀ (p k : ℕ), X p k →L[ℝ] X p k,
      (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
        (A p k x).val i q =
          WithLp.toLp 2 (fun l : CovariantSobolev.JetIndex (n := 4)
              (r := ASDDomains.coefficientDimension) p i.val =>
            originalModelCFCCommutator ASDDomains.coefficientDimension ASDDomains.coefficientBasis
              (selectCFCSlot ASDDomains.coefficientDimension p i.val l.1 (x.val i q))
              (CF q (j q 0)) l.2)) ∧
      ∀ (p k : ℕ) (b : Core p k) (x : X p k), x.val = jet p k b →
        ∃ z : Core p k, (A p k x).val = jet p k z ∧
          ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0) := all_native_slots.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
