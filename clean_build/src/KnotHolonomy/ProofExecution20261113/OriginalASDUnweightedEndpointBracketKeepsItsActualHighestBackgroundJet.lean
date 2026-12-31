import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces
import KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxHeartbeats 22000000
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet

universe u

def ExpectedWholeB2267 : Prop :=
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
  P →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    ∀ (p r l m n : ℕ), n ≤ l → n < m → 4 ≤ m →
      ∃ (B : X p l →L[ℝ] X r m →L[ℝ] X (p+r) n)
        (block : Tensor p → Tensor r → Tensor (p+r)),
        (∀ (a : Tensor p) (b : Tensor r) (q : P) (v : Fin p → Tan q) (w : Fin r → Tan q),
          block a b q (Fin.append v w) =
            originalAdjointCommutator (E.Fiber q) (a q v) (b q w)) ∧
        (∀ (a : Core p l) (b : Core r m) (x : X p l) (y : X r m),
          x.val = coreJet p l a → y.val = coreJet r m b →
          ∃ c : Core (p+r) n, (B x y).val = coreJet (p+r) n c ∧
            c.val.val = block a.val.val b.val.val) ∧
        ∀ (x : X p l) (y : X r m) (a : Tensor p) (b : Tensor r),
          Phys p l x a → Phys r m y b → Phys (p+r) n (B x y) (block a b)

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113 Module

open private blockProduct blockProduct_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
open private denseCoreBilinearCodRestrict orderedSplits orderedSplits_length packOrderedSlots
  selectCFCSlot selectCFCSlot_apply fixedCFCBracketTerm nativeBracketHasFixedCFCValue
  measuredBracketTerm measuredBracketTerm_apply measuredListSumCoe measuredListSumValues
  measuredDependentJetProduct measuredDependentJetProduct_apply packedDirectionsSurjective
  packOrderedSlots_map measuredDirections measuredDirections_apply packOrderedSlots_zero
  mapAppendDirections mappedListDirections mappedOrderedSplitsSum from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
set_option linter.unusedTactic false in
theorem the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values : ExpectedWholeB2267.{u} := by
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
  intro E J g Aref Dref μ ad Tan hGeom q₀ Tensor Jet Native Core coreJet X hX enc Phys
  let d := ASDDomains.coefficientDimension
  let basis := ASDDomains.coefficientBasis
  let Z (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := d) p j
  let frame (q : P) := CovariantSobolev.metricFrame g q
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q basis
  let Br (q : P) := originalAdjointCommutator (E.Fiber q)
  let W {p : ℕ} (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) a j
  let covJet {p : ℕ} (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.jetAt ad g Dref.val a j
  let F {p : ℕ} (a : Tensor p) (q : P) := CovariantWeakSobolev.weightedTensor ad g basis
    (fun _ => 1) a q
  let modelBr := originalModelCFCCommutator d basis

  have hCFC (q : P) (a b : ASDAdjoint.Fiber E q) :
      CF q (Br q a b) = modelBr (CF q a) (CF q b) :=
    nativeBracketHasFixedCFCValue E J d basis q a b
  have jetZero {p : ℕ} (a : Tensor p) (q : P) (v : Fin p → Tan q) :
      covJet a 0 q v = a q v := by
    change a q (fun i => FiberBundle.extend (Model 4) (v i) q) = a q v
    exact congrArg (a q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have readSlot {p : ℕ} (a : Tensor p) (j : ℕ) (q : P)
      (α : Fin (CovariantSobolev.tensorRank p j) → Fin 4) :
      selectCFCSlot d p j α (W a j q) = CF q (covJet a j q (fun i => frame q (α i))) := by
    apply PiLp.ext
    intro k
    simp only [selectCFCSlot_apply, W, CovariantSobolev.weightedJet, one_mul]
    rfl
  have pointRead {p : ℕ} (a : Tensor p) (q : P) :
      F a q = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q basis (a q) := by
    apply PiLp.ext
    intro i
    simp [F, CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value]
  have zeroRead {p : ℕ} (a : Tensor p) (q : P) : W a 0 q = F a q := by
    apply PiLp.ext
    intro i
    simp only [W, F, CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor, one_mul]
    change CovariantSobolev.metricFiberCoefficient ad basis q
      (covJet a 0 q (fun j => frame q (i.1 j))) i.2 = _
    rw [jetZero]
    rfl
  have coreRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q => coreJet p k a j q) =ᵐ[μ] W a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp

  let inCore (p k : ℕ) (a : Core p k) : X p k :=
    ⟨coreJet p k a, by
      have hh : coreJet p k a ∈ Native p k := subset_closure (mem_range_self a)
      rwa [← hX p k] at hh⟩
  have closedX (p k : ℕ) : IsClosed (X p k : Set (Jet p k)) := by
    rw [hX p k]
    exact isClosed_closure
  have dense (p k : ℕ) : DenseRange (inCore p k) := by
    intro x
    apply closure_subtype.mpr
    have hImage : ((Subtype.val : X p k → Jet p k) '' range (inCore p k)) =
        range (coreJet p k) := by
      ext a
      constructor
      · rintro ⟨_,⟨c,rfl⟩,rfl⟩
        exact ⟨c,rfl⟩
      · rintro ⟨c,rfl⟩
        exact ⟨inCore p k c,mem_range_self c,rfl⟩
    rw [hImage]
    change x.val ∈ Native p k
    rw [← hX p k]
    exact x.property
  let proj (p k : ℕ) (j : Fin (k+1)) : X p k →L[ℝ] Lp (Z p j.val) 2 μ :=
    (PiLp.proj 2 (fun i : Fin (k+1) => Lp (Z p i.val) 2 μ) j).domRestrict (X p k)
  have higherFour (p k j : ℕ) (hj : j+1 ≤ k) :
      ∃ L : X p k →L[ℝ] Lp (Z p j) 4 μ, ∀ x,
        (fun q => L x q) =ᵐ[μ] fun q => proj p k ⟨j,by omega⟩ x q := by
    obtain ⟨C,hC,hB⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hGeom p j
    let i : Fin (k+1) := ⟨j,by omega⟩
    have hProj (x : X p k) : eLpNorm (proj p k i x) 4 μ ≤ C * ENNReal.ofReal ‖x‖ :=
      hB k hj (enc p k x)
    obtain ⟨L,hL,_⟩ := original_L2_clm_with_global_L4_bound_has_same_value_L4_clm
      μ (proj p k i) C hC hProj
    exact ⟨L,hL⟩
  choose four fourRead using higherFour
  let full (p k j : ℕ) (x : X p k) (q : P) : Z p j :=
    if h : j ≤ k then proj p k ⟨j, by omega⟩ x q else 0
  have fullCore (p k j : ℕ) (hj : j ≤ k) (a : Core p k) :
      full p k j (inCore p k a) =ᵐ[μ] W a.val.val j := by
    simp only [full,dite_eq_left hj]
    change (fun q => coreJet p k a ⟨j,by omega⟩ q) =ᵐ[μ] W a.val.val j
    exact coreRead p k a ⟨j,by omega⟩

  let block {p r : ℕ} (a : Tensor p) (b : Tensor r) : Tensor (p+r) :=
    fun q => blockProduct (originalAdjointCommutatorFamily (E.Fiber q)) (a q) (b q)
  have blockAppend {p r : ℕ} (a : Tensor p) (b : Tensor r)
      (q : P) (v : Fin p → Tan q) (t : Fin r → Tan q) :
      block a b q (Fin.append v t) = Br q (a q v) (b q t) :=
    blockProduct_append _ _ _ _ _
  have hBracket {p r : ℕ} (a : Tensor p) (b : Tensor r)
      (ha : CovariantSobolev.SmoothTensor ad a) (hb : CovariantSobolev.SmoothTensor ad b) :
      CovariantSobolev.SmoothTensor ad (block a b) ∧
      (ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) (block a b)) ∧
      ∀ (q : P) (j : ℕ) (ds : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        covJet (block a b) j q (packOrderedSlots (p+r) j ds (Fin.append v w)) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            Br q (covJet a t.1.length q (packOrderedSlots p t.1.length t.1.get v))
              (covJet b t.2.length q (packOrderedSlots r t.2.length t.2.get w)))).sum := by
    obtain ⟨c,hc,ho,hJets⟩ :=
      OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.the_same_native_bracket_has_the_literal_ordered_covariant_Leibniz_expansion
        S hGeom p r a b ha hb
    have hSpec (q : P) (j : ℕ) (ds : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :
        covJet c j q (packOrderedSlots (p+r) j ds (Fin.append v w)) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            Br q (covJet a t.1.length q (packOrderedSlots p t.1.length t.1.get v))
              (covJet b t.2.length q (packOrderedSlots r t.2.length t.2.get w)))).sum :=
      hJets q j ds v w
    have hEq : c = block a b := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro α
      obtain ⟨ds,v,w,rfl⟩ := packedDirectionsSurjective p r 0 α
      rw [packOrderedSlots_zero, blockAppend]
      simpa only [packOrderedSlots_zero, List.ofFn_zero, orderedSplits, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_nil, jetZero, add_zero] using hSpec q 0 ds v w
    subst c
    exact ⟨hc,ho,hSpec⟩

  have framePack (q : P) {p j : ℕ} (d : Fin j → Fin 4) (v : Fin p → Fin 4) :
      (fun i => frame q (packOrderedSlots p j d v i)) =
        packOrderedSlots p j (frame q ∘ d) (frame q ∘ v) :=
    packOrderedSlots_map (frame q) p j d v
  have blockZero (p r : ℕ) (a : Tensor p) (b : Tensor r) (q : P)
      (v : Fin p → Fin 4) (w : Fin r → Fin 4) :
      selectCFCSlot d (p+r) 0 (Fin.append v w) (F (block a b) q) =
        modelBr (selectCFCSlot d p 0 v (F a q)) (selectCFCSlot d r 0 w (F b q)) := by
    calc
      _ = CF q (block a b q (fun i => frame q (Fin.append v w i))) := by
        rw [← zeroRead,readSlot,jetZero]
        rfl
      _ = CF q (block a b q (Fin.append (frame q ∘ v) (frame q ∘ w))) :=
        congrArg (fun u : Fin (p+r) → Tan q => CF q (block a b q u))
          (mapAppendDirections (frame q) v w)
      _ = _ := by
        rw [blockAppend,hCFC,← zeroRead,← zeroRead,readSlot,readSlot,jetZero,jetZero]
        rfl


  intro p r l m n hl hm hm4
  obtain ⟨_, _, hInfinity⟩ :=
    OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
      S hGeom q₀ r 0
  obtain ⟨directionInfinity, _, hInfinityRead⟩ := hInfinity m (by omega) (X r m) (hX r m)
  have directionInfinityRead (y : X r m) :
      (fun q => directionInfinity y q) =ᵐ[μ] fun q => proj r m ⟨0, by omega⟩ y q :=
    hInfinityRead y
  have termProduct (i j : ℕ) (hi : i+j ≤ n)
      (α : Fin (CovariantSobolev.tensorRank p i) → Fin 4)
      (β : Fin (CovariantSobolev.tensorRank r j) → Fin 4) :
      ∃ L : X p l →L[ℝ] X r m →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
        ∀ x y, (fun q => L x y q) =ᵐ[μ] fun q =>
          fixedCFCBracketTerm d p r i j basis α β (full p l i x q) (full r m j y q) := by
    by_cases hLow : i < l
    · have hil : i+1 ≤ l := by omega
      have hjm : j+1 ≤ m := by omega
      letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
        have h := congrArg (fun x : NNReal => (x : ℝ≥0∞))
          (show (4 : NNReal)⁻¹ + (4 : NNReal)⁻¹ = (2 : NNReal)⁻¹ by norm_num)
        simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
          ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩
      let f := fixedCFCBracketTerm d p r i j basis α β
      let La := four p l i hil
      let Lb := four r m j hjm
      refine ⟨measuredBracketTerm μ 4 4 La Lb f, fun x y => ?_⟩
      filter_upwards [measuredBracketTerm_apply μ 4 4 La Lb f x y,
        fourRead p l i hil x, fourRead r m j hjm y] with q hL hx hy
      change La x q = proj p l ⟨i,by omega⟩ x q at hx
      change Lb y q = proj r m ⟨j,by omega⟩ y q at hy
      rw [hL,hx,hy]
      simp only [full,dite_eq_left (show i ≤ l by omega),dite_eq_left (show j ≤ m by omega),f]
      rfl
    · have hil : i = l := by omega
      have hj0 : j = 0 := by omega
      subst i
      subst j
      letI : ENNReal.HolderTriple (2 : ℝ≥0∞) ∞ 2 := ENNReal.HolderTriple.instInfty 2
      let f := fixedCFCBracketTerm d p r l 0 basis α β
      let La := proj p l ⟨l, by omega⟩
      refine ⟨measuredBracketTerm μ 2 ∞ La directionInfinity f, fun x y => ?_⟩
      filter_upwards [measuredBracketTerm_apply μ 2 ∞ La directionInfinity f x y,
        directionInfinityRead y] with q hL hy
      rw [hL, hy]
      simp only [full, dite_eq_left (Nat.le_refl l), dite_eq_left (Nat.zero_le m), f, La]
      rfl
  choose term termRead using termProduct
  let makeTerm (v : Fin p → Fin 4) (w : Fin r → Fin 4) (t : List (Fin 4) × List (Fin 4)) :
      X p l →L[ℝ] X r m →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
    if hn : t.1.length + t.2.length ≤ n then
      term t.1.length t.2.length hn
        (packOrderedSlots p t.1.length t.1.get v) (packOrderedSlots r t.2.length t.2.get w)
    else 0
  let words (j : ℕ) (α : Fin (CovariantSobolev.tensorRank (p+r) j) → Fin 4) :=
    orderedSplits (List.ofFn (packedDirectionsSurjective p r j α).choose)
  let onDirection (j : Fin (n+1)) (α : Fin (CovariantSobolev.tensorRank (p+r) j.val) → Fin 4) :=
    let h := packedDirectionsSurjective p r j.val α
    ((words j.val α).map (makeTerm h.choose_spec.choose h.choose_spec.choose_spec.choose)).sum
  let D := measuredDependentJetProduct (fun j : Fin (n+1) => measuredDirections μ (onDirection j))
  have hD (x : X p l) (y : X r m) (j : Fin (n+1)) :
      ∀ᵐ q ∂μ, ∀ (α : Fin (CovariantSobolev.tensorRank (p+r) j.val) → Fin 4) (k : Fin d),
        let vs := (packedDirectionsSurjective p r j.val α).choose_spec.choose
        let ts := (packedDirectionsSurjective p r j.val α).choose_spec.choose_spec.choose
        D x y j q (α,k) = (((words j.val α).map (fun t =>
          fixedCFCBracketTerm d p r t.1.length t.2.length basis
            (packOrderedSlots p t.1.length t.1.get vs)
            (packOrderedSlots r t.2.length t.2.get ts)
            (full p l t.1.length x q) (full r m t.2.length y q))).sum) k := by
    have hInd (α : Fin (CovariantSobolev.tensorRank (p+r) j.val) → Fin 4) :
        (fun q => onDirection j α x y q) =ᵐ[μ] fun q =>
          let vs := (packedDirectionsSurjective p r j.val α).choose_spec.choose
          let ts := (packedDirectionsSurjective p r j.val α).choose_spec.choose_spec.choose
          ((words j.val α).map (fun t =>
            fixedCFCBracketTerm d p r t.1.length t.2.length basis
              (packOrderedSlots p t.1.length t.1.get vs)
              (packOrderedSlots r t.2.length t.2.get ts)
              (full p l t.1.length x q) (full r m t.2.length y q))).sum := by
      let h := packedDirectionsSurjective p r j.val α
      let vs := h.choose_spec.choose
      let ts := h.choose_spec.choose_spec.choose
      refine (measuredListSumCoe μ (words j.val α) (makeTerm vs ts) x y).trans ?_
      apply measuredListSumValues
      intro t ht
      have hlen := orderedSplits_length ht
      rw [List.length_ofFn] at hlen
      have hn : t.1.length + t.2.length ≤ n := by omega
      simp only [makeTerm,dite_eq_left hn]
      exact termRead t.1.length t.2.length hn _ _ x y
    filter_upwards [measuredDirections_apply μ (onDirection j) x y, ae_all_iff.mpr hInd]
      with q hdir hsum
    intro α k
    rw [show D x y j = measuredDirections μ (onDirection j) x y from measuredDependentJetProduct_apply _ _ _ _, hdir, hsum]
  have hOutCore (a : Core p l) (b : Core r m) :
      ∃ c : Core (p+r) n, D (inCore p l a) (inCore r m b) = coreJet (p+r) n c ∧
        c.val.val = block a.val.val b.val.val := by
    let c := block a.val.val b.val.val
    obtain ⟨hSmooth,hOrb,hGeo⟩ := hBracket a.val.val b.val.val a.val.property.1 b.val.property.1
    have hRead (j : Fin (n+1)) :
        (fun q => D (inCore p l a) (inCore r m b) j q) =ᵐ[μ] W c j.val := by
      have hLeft : ∀ᵐ q ∂μ, ∀ i : Fin (l+1), full p l i.val (inCore p l a) q = W a.val.val i.val q :=
        ae_all_iff.mpr fun i => fullCore p l i.val (by omega) a
      have hRight : ∀ᵐ q ∂μ, ∀ i : Fin (m+1), full r m i.val (inCore r m b) q = W b.val.val i.val q :=
        ae_all_iff.mpr fun i => fullCore r m i.val (by omega) b
      filter_upwards [hD (inCore p l a) (inCore r m b) j,hLeft,hRight] with q hval hA hB
      apply PiLp.ext
      rintro ⟨α,k⟩
      let dn := (packedDirectionsSurjective p r j.val α).choose
      let va := (packedDirectionsSurjective p r j.val α).choose_spec.choose
      let vb := (packedDirectionsSurjective p r j.val α).choose_spec.choose_spec.choose
      have hα : α = packOrderedSlots (p+r) j.val dn (Fin.append va vb) :=
        (packedDirectionsSurjective p r j.val α).choose_spec.choose_spec.choose_spec
      rw [hval α k]
      change _ = selectCFCSlot d (p+r) j.val α (W c j.val q) k
      have hJoin : frame q ∘ Fin.append va vb = Fin.append (frame q ∘ va) (frame q ∘ vb) :=
        mapAppendDirections (frame q) va vb
      conv_rhs =>
        rw [readSlot,hα,framePack,hJoin,hGeo,map_list_sum,List.map_map,mappedOrderedSplitsSum (frame q)]
      apply congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k)
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      rcases t with ⟨v,w⟩
      have hlen := orderedSplits_length ht
      rw [List.length_ofFn] at hlen
      have hv : v.length < l+1 := by omega
      have hw : w.length < m+1 := by omega
      dsimp only [Function.comp_apply]
      rw [hA ⟨v.length,hv⟩,hB ⟨w.length,hw⟩]
      change modelBr
        (selectCFCSlot d p v.length _ (W a.val.val v.length q))
        (selectCFCSlot d r w.length _ (W b.val.val w.length q)) = _
      rw [readSlot,readSlot,hCFC]
      rw [mappedListDirections (frame q) p (fun j τ => covJet a.val.val j q τ) v va,
        mappedListDirections (frame q) r (fun j τ => covJet b.val.val j q τ) w vb]
    have hMem (j : Fin (n+1)) : MemLp (W c j.val) 2 μ :=
      (memLp_congr_ae (hRead j)).mp (Lp.memLp _)
    let cCore : Core (p+r) n := ⟨⟨c,hSmooth,hMem⟩, hOrb a.property b.property⟩
    refine ⟨cCore,?_,rfl⟩
    apply PiLp.ext
    intro j
    exact Lp.ext ((hRead j).trans (coreRead (p+r) n cCore j).symm)
  have hRange (a : Core p l) (b : Core r m) : D (inCore p l a) (inCore r m b) ∈ X (p+r) n := by
    obtain ⟨c,hc,_⟩ := hOutCore a b
    rw [hc]
    change coreJet (p+r) n c ∈ (X (p+r) n : Set (Jet (p+r) n))
    rw [hX]
    exact subset_closure (mem_range_self c)
  obtain ⟨B,hB⟩ := denseCoreBilinearCodRestrict (inCore p l) (inCore r m) (dense p l) (dense r m)
    D (X (p+r) n) (closedX (p+r) n) hRange
  refine ⟨B, block, blockAppend, ?_, ?_⟩
  · intro a b x y hx hy
    have hx' : x = inCore p l a := Subtype.ext hx
    have hy' : y = inCore r m b := Subtype.ext hy
    subst x
    subst y
    obtain ⟨c,hc,hval⟩ := hOutCore a b
    exact ⟨c,(hB _ _).trans hc,hval⟩
  · intro x y a b hx hy
    change (fun q => F (block a b) q) =ᵐ[μ] fun q => (1 : ℝ) • (B x y).val 0 q
    change (fun q => F a q) =ᵐ[μ] fun q => (1 : ℝ) • x.val 0 q at hx
    change (fun q => F b q) =ᵐ[μ] fun q => (1 : ℝ) • y.val 0 q at hy
    simp only [one_smul] at hx hy ⊢
    rw [hB]
    filter_upwards [hD x y 0,hx,hy] with q hval ha hb
    apply PiLp.ext
    rintro ⟨α,k⟩
    let dn := (packedDirectionsSurjective p r 0 α).choose
    let va := (packedDirectionsSurjective p r 0 α).choose_spec.choose
    let vb := (packedDirectionsSurjective p r 0 α).choose_spec.choose_spec.choose
    have hα : α = Fin.append va vb :=
      ((packedDirectionsSurjective p r 0 α).choose_spec.choose_spec.choose_spec).trans
        (packOrderedSlots_zero (p+r) dn (Fin.append va vb))
    have hv := hval α k
    change D x y 0 q (α,k) = _ at hv
    simp only [words,List.ofFn_zero,orderedSplits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,List.length_nil,packOrderedSlots_zero,full,dite_eq_left (Nat.zero_le _)] at hv
    have hL := congrArg (selectCFCSlot d p 0 va) ha
    have hR := congrArg (selectCFCSlot d r 0 vb) hb
    have hBlock := blockZero p r a b q va vb
    rw [hL,hR] at hBlock
    calc
      _ = (modelBr (selectCFCSlot d p 0 va (x.val 0 q)) (selectCFCSlot d r 0 vb (y.val 0 q))) k := by
        rw [hα]
        exact congrArg (fun u : EuclideanSpace ℝ (Fin d) => u k) hBlock
      _ = _ := hv.symm

end KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
