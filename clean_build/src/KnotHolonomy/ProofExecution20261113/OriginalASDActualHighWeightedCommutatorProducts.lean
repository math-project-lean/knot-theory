import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000


namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
universe u

open private blockProduct blockProduct_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

private def noDir {V : Type*} : Fin 0 → V := Fin.elim0

private theorem denseCoreBilinearCodRestrict
    {A B H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {CA CB : Type*} (coreA : CA → A) (coreB : CB → B)
    (hA : DenseRange coreA) (hB : DenseRange coreB)
    (F : A →L[ℝ] B →L[ℝ] H) (N : Submodule ℝ H) (hN : IsClosed (N : Set H))
    (hCore : ∀ a b, F (coreA a) (coreB b) ∈ N) :
    ∃ G : A →L[ℝ] B →L[ℝ] N, ∀ x y, (G x y).val = F x y := by
  have hInto (x : A) (y : B) : F x y ∈ N := by
    have hFirst (a : CA) : F (coreA a) y ∈ N :=
      (hN.preimage (F (coreA a)).continuous).closure_subset_iff.mpr (by
        rintro _ ⟨b, rfl⟩
        exact hCore a b) (hB y)
    exact (hN.preimage (((ContinuousLinearMap.apply ℝ H y).comp F)).continuous).closure_subset_iff.mpr (by
      rintro _ ⟨a, rfl⟩
      exact hFirst a) (hA x)
  let lift : A →L[ℝ] B →L[ℝ] N :=
    LinearMap.mkContinuous
      { toFun := fun x => (F x).codRestrict N (hInto x)
        map_add' := by
          intro x y
          ext z
          simp
        map_smul' := by
          intro c x
          ext y
          simp } ‖F‖ (fun x => by
            apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
            intro y
            change ‖F x y‖ ≤ ‖F‖ * ‖x‖ * ‖y‖
            exact F.le_opNorm₂ x y)
  refine ⟨lift, ?_⟩
  intro x y
  rfl

private def orderedSplits {V : Type*} (xs : List V) : List (List V × List V) :=
  List.rec (motive := fun _ : List V => List (List V × List V))
    [([], [])] (fun v _ acc => acc.flatMap (fun ab =>
      [(v :: ab.1, ab.2), (ab.1, v :: ab.2)])) xs

private theorem orderedSplits_length {V : Type*} {coordinates : List V} {a b : List V}
    (h : (a, b) ∈ orderedSplits coordinates) : a.length + b.length = coordinates.length := by
  induction coordinates generalizing a b with
  | nil =>
    have hab : (a, b) = ([], []) := List.mem_singleton.mp h
    cases hab
    rfl
  | cons d ds ih =>
    obtain ⟨⟨p, q⟩, hpq, hp⟩ := List.mem_flatMap.mp h
    have hlen := ih hpq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp <;> cases hp <;> simp only [List.length_cons] <;> omega

private theorem orderedSplits_map {A B : Type*} (f : A → B) (coordinates : List A) :
    orderedSplits (coordinates.map f) =
      (orderedSplits coordinates).map (fun ab => (ab.1.map f, ab.2.map f)) := by
  induction coordinates with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons]
    change ((orderedSplits (ds.map f)).flatMap fun ab =>
        [(f d :: ab.1,ab.2),(ab.1,f d :: ab.2)]) =
      (((orderedSplits ds).flatMap fun ab => [(d :: ab.1,ab.2),(ab.1,d :: ab.2)]).map _)
    rw [ih, List.flatMap_map, List.map_flatMap]
    rfl

private theorem orderedTensorRank (p j : ℕ) : CovariantSobolev.tensorRank p j = j + p := by
  induction j with
  | zero => simp [CovariantSobolev.tensorRank]
  | succ j ih =>
    change CovariantSobolev.tensorRank p j + 1 = j + 1 + p
    rw [ih]
    omega

private def packOrderedSlots {V : Type*} (p j : ℕ) (d : Fin j → V) (x : Fin p → V) :
    Fin (CovariantSobolev.tensorRank p j) → V :=
  fun i => Fin.append d x (Fin.cast (orderedTensorRank p j) i)

private def insertCFCSlot {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (i : I) :
    EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ (I × J) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun ij => if ij.1 = i then v ij.2 else 0)
      map_add' := by
        intro u v
        apply PiLp.ext
        intro ij
        by_cases hi : ij.1 = i <;> simp [hi]
      map_smul' := by
        intro r v
        apply PiLp.ext
        intro ij
        by_cases hi : ij.1 = i <;> simp [hi] }

private def selectCFCSlot (d p j : ℕ) (α : Fin (CovariantSobolev.tensorRank p j) → Fin 4) :
    CovariantSobolev.JetValue (n := 4) (r := d) p j →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  originalCFCCoefficientSlot d (CovariantSobolev.tensorRank p j) α

private theorem selectCFCSlot_apply (d p j : ℕ)
    (α : Fin (CovariantSobolev.tensorRank p j) → Fin 4)
    (a : CovariantSobolev.JetValue (n := 4) (r := d) p j) (k : Fin d) :
    selectCFCSlot d p j α a k = a (α, k) := rfl

private def fixedCFCBracketTerm (d p r i j : ℕ)
    (b : Module.Basis (Fin d) ℝ ASDAdjoint.AdjointModel)
    (α : Fin (CovariantSobolev.tensorRank p i) → Fin 4)
    (β : Fin (CovariantSobolev.tensorRank r j) → Fin 4) :
    CovariantSobolev.JetValue (n := 4) (r := d) p i →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := d) r j →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
  (originalModelCFCCommutator d b).bilinearComp
    (selectCFCSlot d p i α) (selectCFCSlot d r j β)

private theorem nativeBracketHasFixedCFCValue
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
    letI : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q;
    letI : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q;
    ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ ASDAdjoint.AdjointModel)
      (q : ASDGeometry.Complement G) (a c : ASDAdjoint.Fiber E q),
      CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q b
        (originalAdjointCommutator (E.Fiber q) a c) =
      originalModelCFCCommutator d b
        (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q b a)
        (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q b c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : ASDGeometry.Complement G, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro d b q a c
  let coord := CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
  let hq := mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let U := J.unitaryFrame q q hq
  let conj := AdjointUnitaryConjugation.adjointConjugation E q U
  have hFrame (x : ASDAdjoint.Fiber E q) : coord x = conj x :=
    original_actual_native_adjoint_trivialization_equals_unitary_conjugation E J q q hq x
  have hBracket : coord (originalAdjointCommutator (E.Fiber q) a c) =
      originalModelCommutator (coord a) (coord c) := by
    rw [hFrame,hFrame,hFrame]
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (conj _) =
      ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (originalModelCommutator _ _)
    rw [originalModelCommutator_full_value]
    apply ContinuousLinearMap.ext
    intro z
    change U (ASDAdjoint.AdjointFiber.toEnd _ (originalAdjointCommutator (E.Fiber q) a c) (U.symm z)) =
      U (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ c (U.symm z))))) -
      U (ASDAdjoint.AdjointFiber.toEnd _ c (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm z)))))
    rw [original_adjoint_commutator_toEnd_apply, U.symm_apply_apply, U.symm_apply_apply, map_sub]
  have hCFC (x : ASDAdjoint.Fiber E q) :
      CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q b x =
        originalModelCFCCoefficientEquiv d b (coord x) :=
    original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J d b q x
  rw [hCFC,hCFC,hCFC,originalModelCFCCommutator_full_value,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, hBracket]

private theorem actualMeasuredSlotAtHolderExponent
    {M A H : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (proj : A →L[ℝ] Lp H 2 μ)
    (hMem : ∀ x, MemLp (fun q => proj x q) p μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x, eLpNorm (fun q => proj x q) p μ ≤ ENNReal.ofReal (C * ‖x‖)) :
    ∃ L : A →L[ℝ] Lp H p μ, ∀ x, (fun q => L x q) =ᵐ[μ] fun q => proj x q := by
  let Z (x : A) := (hMem x).toLp (fun q => proj x q)
  have hZ (x : A) : (fun q => Z x q) =ᵐ[μ] (fun q => proj x q) := (hMem x).coeFn_toLp
  let lin : A →ₗ[ℝ] Lp H p μ :=
    { toFun := Z
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [hZ (x + y), hZ x, hZ y, Lp.coeFn_add (Z x) (Z y),
          Lp.coeFn_add (proj x) (proj y)] with q hxy hx hy hsum hproj
        change Z (x + y) q = (Z x + Z y) q
        rw [hxy, map_add, hproj, hsum]
        simp only [Pi.add_apply, hx, hy]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [hZ (c • x), hZ x, Lp.coeFn_smul c (Z x),
          Lp.coeFn_smul c (proj x)] with q hcx hx hsmul hproj
        change Z (c • x) q = (c • Z x) q
        rw [hcx, map_smul, hproj, hsmul]
        simp only [Pi.smul_apply, hx] }
  have hb (x : A) : ‖lin x‖ ≤ C * ‖x‖ := by
    change ‖Z x‖ ≤ C * ‖x‖
    calc
      _ = (eLpNorm (fun q => proj x q) p μ).toReal := Lp.norm_toLp _ (hMem x)
      _ ≤ (ENNReal.ofReal (C * ‖x‖)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBound x)
      _ = _ := ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg _))
  exact ⟨lin.mkContinuous C hb, hZ⟩



private def measuredBracketTerm
    {M A B F G H : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure M) (e₁ e₂ : ℝ≥0∞)
    [Fact (1 ≤ e₁)] [Fact (1 ≤ e₂)] [ENNReal.HolderTriple e₁ e₂ 2]
    (P : A →L[ℝ] Lp F e₁ μ) (Q : B →L[ℝ] Lp G e₂ μ)
    (f : F →L[ℝ] G →L[ℝ] H) :
    A →L[ℝ] B →L[ℝ] Lp H 2 μ :=
  (f.holderL μ e₁ e₂ 2).bilinearComp P Q

private theorem measuredBracketTerm_apply
    {M A B F G H : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure M) (e₁ e₂ : ℝ≥0∞)
    [Fact (1 ≤ e₁)] [Fact (1 ≤ e₂)] [ENNReal.HolderTriple e₁ e₂ 2]
    (P : A →L[ℝ] Lp F e₁ μ) (Q : B →L[ℝ] Lp G e₂ μ)
    (f : F →L[ℝ] G →L[ℝ] H) (x : A) (y : B) :
    (fun q => measuredBracketTerm μ e₁ e₂ P Q f x y q) =ᵐ[μ]
      fun q => f (P x q) (Q y q) :=
  f.coeFn_holder (P x) (Q y)

private def measuredScalarMultiplier
    {M H : Type*} [MeasurableSpace M] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure M) (a : M → ℝ) (ha : MemLp a ∞ μ) :
    Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := H)).holderL μ ∞ 2 2) (ha.toLp a)

private theorem measuredScalarMultiplier_apply
    {M H : Type*} [MeasurableSpace M] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure M) (a : M → ℝ) (ha : MemLp a ∞ μ) (b : Lp H 2 μ) :
    (fun q => measuredScalarMultiplier μ a ha b q) =ᵐ[μ] fun q => a q • b q := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := H)).coeFn_holder
      (r := 2) (ha.toLp a) b, ha.coeFn_toLp] with q h₁ h₂
  exact h₁.trans (congrArg (fun c : ℝ => c • b q) h₂)

private def measuredBilinearPostcomp {A B H F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : H →L[ℝ] F) (B₀ : A →L[ℝ] B →L[ℝ] H) :
    A →L[ℝ] B →L[ℝ] F :=
  (L.postcomp B).comp B₀

private theorem measuredBilinearPostcomp_apply {A B H F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : H →L[ℝ] F) (B₀ : A →L[ℝ] B →L[ℝ] H) (x : A) (y : B) :
    measuredBilinearPostcomp L B₀ x y = L (B₀ x y) := rfl

private theorem measuredListSumCoe
    {M A B H I : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure M) (terms : List I) (L : I → A →L[ℝ] B →L[ℝ] Lp H 2 μ)
    (x : A) (y : B) :
    (fun q => (terms.map L).sum x y q) =ᵐ[μ]
      fun q => (terms.map (fun i => L i x y q)).sum := by
  induction terms with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_apply]
    filter_upwards [Lp.coeFn_zero H 2 μ] with q hq
    exact hq
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, add_apply]
    filter_upwards [Lp.coeFn_add (L i x y) ((is.map L).sum x y), ih] with q h₁ h₂
    simpa only [Pi.add_apply, h₂] using h₁

private theorem measuredListSumValues
    {M H I : Type*} [MeasurableSpace M] [AddMonoid H]
    (μ : Measure M) (terms : List I) (F G : I → M → H)
    (h : ∀ i ∈ terms, F i =ᵐ[μ] G i) :
    (fun q => (terms.map (fun i => F i q)).sum) =ᵐ[μ]
      fun q => (terms.map (fun i => G i q)).sum := by
  induction terms with
  | nil => simp
  | cons a l ih =>
    have tail : ∀ i ∈ l, F i =ᵐ[μ] G i := fun i hi => h i (List.mem_cons_of_mem _ hi)
    filter_upwards [h a (List.mem_cons_self ..), ih tail] with q h₁ h₂
    simp only [List.map_cons, List.sum_cons, h₁, h₂]

private def insertDependentJet {I : Type*} [Fintype I] [DecidableEq I] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (i : I) : H i →L[ℝ] PiLp 2 H :=
  (PiLp.continuousLinearEquiv 2 ℝ H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ H i)

private theorem insertDependentJet_same {I : Type*} [Fintype I] [DecidableEq I] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (i : I) (x : H i) : (insertDependentJet i x).ofLp i = x := by
  simp [insertDependentJet]

private theorem insertDependentJet_other {I : Type*} [Fintype I] [DecidableEq I] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    {i j : I} (h : i ≠ j) (x : H i) : (insertDependentJet i x).ofLp j = 0 := by
  simp [insertDependentJet, Ne.symm h]

private def measuredDependentJetProduct
    {A B I : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype I] [DecidableEq I] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (L : ∀ i, A →L[ℝ] B →L[ℝ] H i) :
    A →L[ℝ] B →L[ℝ] PiLp 2 H :=
  ∑ i, measuredBilinearPostcomp (insertDependentJet i) (L i)

private theorem measuredDependentJetProduct_apply
    {A B I : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype I] [DecidableEq I] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    (L : ∀ i, A →L[ℝ] B →L[ℝ] H i) (x : A) (y : B) (i : I) :
    measuredDependentJetProduct L x y i = L i x y := by
  have hsum : measuredDependentJetProduct L x y =
      ∑ j, insertDependentJet j (L j x y) := by
    simp only [measuredDependentJetProduct, sum_apply, measuredBilinearPostcomp_apply]
  change (PiLp.proj (𝕜 := ℝ) 2 H i) (measuredDependentJetProduct L x y) = L i x y
  rw [hsum, map_sum, Finset.sum_eq_single i]
  · exact insertDependentJet_same i (L i x y)
  · intro j _ hji
    exact insertDependentJet_other hji (L j x y)
  · simp

private theorem packedDirectionsSurjective {V : Type*} (p r j : ℕ)
    (α : Fin (CovariantSobolev.tensorRank (p+r) j) → V) :
    ∃ (d : Fin j → V) (v : Fin p → V) (t : Fin r → V),
      α = packOrderedSlots (p+r) j d (Fin.append v t) := by
  let a : Fin (j + (p+r)) → V := fun i =>
    α (Fin.cast (orderedTensorRank (p+r) j).symm i)
  let d : Fin j → V := fun i => a (Fin.castAdd (p+r) i)
  let z : Fin (p+r) → V := fun i => a (Fin.natAdd j i)
  let v : Fin p → V := fun i => z (Fin.castAdd r i)
  let t : Fin r → V := fun i => z (Fin.natAdd p i)
  have ht : Fin.append v t = z := by
    funext k
    refine Fin.addCases (fun x => ?_) (fun y => ?_) k
    · exact Fin.append_left v t x
    · exact Fin.append_right v t y
  refine ⟨d, v, t, ?_⟩
  rw [ht]
  have hz : Fin.append d z = a := by
    funext k
    refine Fin.addCases (fun x => ?_) (fun y => ?_) k
    · exact Fin.append_left d z x
    · exact Fin.append_right d z y
  funext k
  simp [packOrderedSlots, hz, a]

private theorem packOrderedSlots_map {V W : Type*} (f : V → W) (p j : ℕ)
    (d : Fin j → V) (x : Fin p → V) :
    (fun i => f (packOrderedSlots p j d x i)) =
      packOrderedSlots p j (fun i => f (d i)) (fun i => f (x i)) := by
  funext i
  simp only [packOrderedSlots]
  refine Fin.addCases (fun l => ?_) (fun r => ?_) (Fin.cast (orderedTensorRank p j) i)
  · simp
  · simp

private theorem orderedSplits_right_length {V : Type*} {ds : List V} {a b : List V}
    (h : (a, b) ∈ orderedSplits ds) : b.length ≤ ds.length := by
  have := orderedSplits_length h
  omega
private def measuredDirections
    {M A B I J : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype I] [Fintype J] [DecidableEq I]
    (μ : Measure M) (L : I → A →L[ℝ] B →L[ℝ] Lp (EuclideanSpace ℝ J) 2 μ) :
    A →L[ℝ] B →L[ℝ] Lp (EuclideanSpace ℝ (I × J)) 2 μ :=
  ∑ i, measuredBilinearPostcomp ((insertCFCSlot i).compLpL 2 μ) (L i)

set_option maxHeartbeats 1000000 in
private theorem measuredDirections_apply
    {M A B I J : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Fintype I] [Fintype J] [DecidableEq I]
    (μ : Measure M) (L : I → A →L[ℝ] B →L[ℝ] Lp (EuclideanSpace ℝ J) 2 μ)
    (x : A) (y : B) :
    ∀ᵐ q ∂μ, ∀ (i : I) (j : J),
      measuredDirections μ L x y q (i,j) = L i x y q j := by
  have hEq : measuredDirections μ L x y =
      ∑ i, (insertCFCSlot i).compLpL 2 μ (L i x y) := by
    simp only [measuredDirections, sum_apply, measuredBilinearPostcomp_apply]
  have hEach (i : I) :
      (fun q => ((insertCFCSlot i).compLpL 2 μ (L i x y)) q) =ᵐ[μ]
        (fun q => insertCFCSlot i (L i x y q)) := by
    let C : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ (I × J) := insertCFCSlot i
    exact C.coeFn_compLpL (L i x y)
  have hIns : ∀ᵐ q ∂μ, ∀ i,
      ((insertCFCSlot i).compLpL 2 μ (L i x y)) q = insertCFCSlot i (L i x y q) :=
    ae_all_iff.mpr hEach
  rw [hEq]
  filter_upwards [hIns, Lp.coeFn_finsetSum (s := Finset.univ)
    (fun i => (insertCFCSlot i).compLpL 2 μ (L i x y))] with q hi hsum
  intro i j
  rw [hsum, Finset.sum_apply]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : I × J => ℝ) (i,j))
    (∑ k, ((insertCFCSlot k).compLpL 2 μ (L k x y)) q) = _
  rw [map_sum]
  simp only [PiLp.proj_apply, hi]
  rw [Finset.sum_eq_single i]
  · simp [insertCFCSlot]
  · intro k _ hki
    simp [insertCFCSlot, Ne.symm hki]
  · simp

private def orderedWeightBracketWords {V : Type*} (d : List V) :
    List (List V × List V × List V) :=
  (orderedSplits d).flatMap fun w =>
    (orderedSplits w.2).map fun ab => (w.1, ab.1, ab.2)

private theorem orderedWeightBracketWords_length {V : Type*} {d w a b : List V}
    (h : (w, a, b) ∈ orderedWeightBracketWords d) :
    w.length + a.length + b.length = d.length := by
  obtain ⟨⟨u, l⟩, hu, hab⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨x, y⟩, hxy, hx⟩ := List.mem_map.mp hab
  cases hx
  have hw : u.length + l.length = d.length := orderedSplits_length hu
  have hh : x.length + y.length = l.length := orderedSplits_length hxy
  change u.length + x.length + y.length = d.length
  omega

private theorem orderedWeightBracketWords_map {V W : Type*} (f : V → W) (d : List V) :
    orderedWeightBracketWords (d.map f) =
      (orderedWeightBracketWords d).map (fun t => (t.1.map f, t.2.1.map f, t.2.2.map f)) := by
  simp only [orderedWeightBracketWords, orderedSplits_map, List.flatMap_map, List.map_flatMap]
  apply congrArg (fun g => (orderedSplits d).flatMap g)
  funext ab
  simp [List.map_map, Function.comp_def]

private theorem orderedWeightBracketWords_sum {V W : Type*} [AddCommMonoid W] [Module ℝ W]
    (d : List V) (x : List V → ℝ) (y : List V → List V → W) :
    ((orderedWeightBracketWords d).map (fun v => x v.1 • y v.2.1 v.2.2)).sum =
      ((orderedSplits d).map (fun v => x v.1 •
        ((orderedSplits v.2).map (fun t => y t.1 t.2)).sum)).sum := by
  unfold orderedWeightBracketWords
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  have flatten (xs : List (List V × List V)) :
      ((xs.flatMap (fun v => (orderedSplits v.2).map
        (fun t => x v.1 • y t.1 t.2)))).sum =
        (xs.map (fun v => ((orderedSplits v.2).map (fun t => x v.1 • y t.1 t.2)).sum)).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]
  rw [flatten]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  simp only [List.smul_sum, List.map_map, Function.comp_def]

private theorem packOrderedSlots_zero {V : Type*} (p : ℕ) (d : Fin 0 → V) (v : Fin p → V) :
    packOrderedSlots p 0 d v = v := by
  funext i
  have hi : Fin.cast (orderedTensorRank p 0) i = Fin.natAdd 0 i := by
    apply Fin.ext
    simp
  change Fin.append d v (Fin.cast (orderedTensorRank p 0) i) = v i
  rw [hi, Fin.append_right]

private theorem appendEmptyDirections {V : Type*} (r : ℕ)
    (w : Fin 0 → V) (v : Fin r → V) :
    Fin.append w v = fun i => v (Fin.cast (Nat.zero_add r) i) := by
  funext i
  refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
  rw [Fin.append_right]
  exact congrArg v (Fin.ext (by simp))

private theorem appendEmptyOne {V : Type*} (w : Fin 0 → V) (v : Fin 1 → V) :
    Fin.append w v = v := by
  simpa only [Fin.cast_refl,id_eq] using appendEmptyDirections 1 w v

private theorem mapAppendDirections {V W : Type*} (f : V → W) {p r : ℕ}
    (v : Fin p → V) (w : Fin r → V) :
    (fun i => f (Fin.append v w i)) = Fin.append (fun i => f (v i)) (fun i => f (w i)) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

private theorem mappedListDirections
    {V W H : Type*} (f : V → W) (p : ℕ) (T : ∀ j, (Fin (CovariantSobolev.tensorRank p j) → W) → H)
    (l : List V) (v : Fin p → V) :
    T (l.map f).length (packOrderedSlots p (l.map f).length (l.map f).get (f ∘ v)) =
      T l.length (fun i => f (packOrderedSlots p l.length l.get v i)) := by
  rw [packOrderedSlots_map]
  have h (m : List W) (n : ℕ) (nm : m.length = n) (g : Fin n → W)
      (hg : ∀ i : Fin m.length, m.get i = g (Fin.cast nm i)) :
      T m.length (packOrderedSlots p m.length m.get (fun i => f (v i))) =
        T n (packOrderedSlots p n g (fun i => f (v i))) := by
    subst n
    have ht : m.get = g := funext hg
    rw [ht]
  exact h (l.map f) l.length (List.length_map f) (fun i => f (l.get i)) (by
    intro i
    simp [List.get_eq_getElem])

private theorem mappedWeightBracketWords {V W A : Type*} (f : V → W) [AddCommMonoid A]
    {j : ℕ} (d : Fin j → V) (F : List W × List W × List W → A) :
    ((orderedWeightBracketWords (List.ofFn (f ∘ d))).map F).sum =
      ((orderedWeightBracketWords (List.ofFn d)).map
        (fun t => F (t.1.map f, t.2.1.map f, t.2.2.map f))).sum := by
  have hm : List.ofFn (f ∘ d) = (List.ofFn d).map f := List.ofFn_comp' d f
  rw [hm, orderedWeightBracketWords_map, List.map_map]
  rfl

private theorem mappedOrderedSplitsSum {V W A : Type*} (f : V → W) [AddCommMonoid A]
    {j : ℕ} (d : Fin j → V) (F : List W × List W → A) :
    ((orderedSplits (List.ofFn (f ∘ d))).map F).sum =
      ((orderedSplits (List.ofFn d)).map (fun t => F (t.1.map f,t.2.map f))).sum := by
  have hm : List.ofFn (f ∘ d) = (List.ofFn d).map f := List.ofFn_comp' d f
  rw [hm,orderedSplits_map,List.map_map]
  rfl


set_option maxHeartbeats 9500000 in
theorem the_original_high_commutator_respects_both_native_products_and_the_same_cartan_value :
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
        letI : ∀ p k : ℕ, Module ℝ (X p k) := fun p k => Submodule.module (X p k);
        letI : ∀ p k : ℕ, NormedSpace ℝ (X p k) := fun p k => Submodule.normedSpace (X p k);
        let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
          ⟨x.val,by
            change x.val ∈ Native p k
            rw [← hX p k]
            exact x.property⟩;
        let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Ah := X 1 s;
        let Y11 := X 2 (s-1);
        letI : MulAction ℝ Y11 := Y11.toSubMulAction.mulAction';
        letI : NormedSpace ℝ Y11 := Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) Y11;
        let Xh := WithLp 2 (X 0 (s+1) × ℝ);
        let PairCore (p r l m n : ℕ) (B : X p l →L[ℝ] X r m →L[ℝ] X (p+r) n) : Prop :=
          ∀ (a : Core p l) (b : Core r m) (x : X p l) (y : X r m),
            x.val = coreJet p l a → y.val = coreJet r m b →
            ∃ c : Core (p+r) n, (B x y).val = coreJet (p+r) n c ∧
              ∀ (q : P) (v : Fin p → Tan q) (t : Fin r → Tan q),
                c.val.val q (Fin.append v t) = S.weight q •
                  originalAdjointCommutator (E.Fiber q) (a.val.val q v) (b.val.val q t);
        let PairPhys (p r l m n : ℕ) (B : X p l →L[ℝ] X r m →L[ℝ] X (p+r) n) : Prop :=
          ∀ (x : X p l) (y : X r m) (a : Tensor p) (b : Tensor r),
            Phys p l x a → Phys r m y b →
            ∃ c : Tensor (p+r), Phys (p+r) n (B x y) c ∧
              ∀ᵐ q ∂μ, ∀ (v : Fin p → Tan q) (t : Fin r → Tan q),
                c q (Fin.append v t) = originalAdjointCommutator (E.Fiber q) (a q v) (b q t);
        ∃ (B₀₁ : X 0 (s+1) →L[ℝ] Ah →L[ℝ] Ah)
          (B₁₁ : Ah →L[ℝ] Ah →L[ℝ] Y11)
          (BR : Ah →L[ℝ] Ah)
          (B : Xh →L[ℝ] Ah →L[ℝ] Ah),
          PairCore 0 1 (s+1) s s B₀₁ ∧ PairPhys 0 1 (s+1) s s B₀₁ ∧
          PairCore 1 1 s s (s-1) B₁₁ ∧ PairPhys 1 1 s s (s-1) B₁₁ ∧
          (∀ (b : Core 1 s) (y : Ah), y.val = coreJet 1 s b →
            ∃ c : Core 1 s, (BR y).val = coreJet 1 s c ∧
              ∀ (q : P) (v : Tan q), c.val.val q ![v] =
                originalAdjointCommutator (E.Fiber q) (cR q 0) (b.val.val q ![v])) ∧
          (∀ d b, B d b = B₀₁ (WithLp.ofLp d).1 b + (WithLp.ofLp d).2 • BR b) ∧
          ∀ (d : Xh) (b : Ah) (a : Tensor 0) (v : Tensor 1),
            Phys 0 (s+1) (WithLp.ofLp d).1 (a - (WithLp.ofLp d).2 • cR) →
            Phys 1 s b v →
            ∃ c : Tensor 1, Phys 1 s (B d b) c ∧
              ∀ᵐ q ∂μ, ∀ t : Tan q, c q ![t] =
                originalAdjointCommutator (E.Fiber q) (a q 0) (v q ![t]) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  letI : BorelSpace P := ⟨rfl⟩
  letI := originalLpFourNormedFact
  letI := originalLpFourFourTwoHolder
  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hReg hWeight hTan hAdj
    region readTime hOpen hDis hRegion hTime Tensor ζ hζ hζPar χ cR Jet Native Core coreJet X hX
  letI : ∀ p k : ℕ, Module ℝ (X p k) := fun p k => Submodule.module (X p k)
  letI : ∀ p k : ℕ, NormedSpace ℝ (X p k) := fun p k => Submodule.normedSpace (X p k)
  intro enc Phys s Ah Y11
  letI : MulAction ℝ Y11 := Y11.toSubMulAction.mulAction'
  letI : NormedSpace ℝ Y11 := Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) Y11
  intro Xh PairCore PairPhys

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
  have zeroTop (p k : ℕ) (hk : 4 ≤ k) :
      ∃ L : X p k →L[ℝ] Lp (Z p 0) ∞ μ, ∀ x,
        (fun q => L x q) =ᵐ[μ] fun q => proj p k 0 x q := by
    obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound S hGeom p k hk
    have hBound (x : X p k) :
        eLpNorm (fun q => proj p k 0 x q) ∞ μ ≤ C * ENNReal.ofReal ‖x‖ :=
      hCb (enc p k x)
    have hMem (x : X p k) : MemLp (fun q => proj p k 0 x q) ∞ μ :=
      (hBound x).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
    refine actualMeasuredSlotAtHolderExponent μ ∞ (proj p k 0) hMem C.toReal ENNReal.toReal_nonneg ?_
    intro x
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    exact hBound x

  obtain ⟨hw, _, hMeasured⟩ :=
    OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hTan (fun e => e = false) hReg region hOpen hRegion
  let WT := originalRealScalarTensor S.weight
  have hWT := original_real_scalar_tensor_smooth S.weight hw
  let rawWeight (j : ℕ) (α : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) (q : P) :=
    originalRealScalarJet g S.weight hw j q (fun i => frame q (α i))
  have hRawWeight (j : ℕ) (α : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) :
      MemLp (rawWeight j α) ∞ μ := by
    obtain ⟨C,hC,h⟩ := hMeasured j
    let w := rawWeight j α
    have hEq (q : P) : w q = S.weight q * ((S.weight q)⁻¹ * w q) := by
      rw [← mul_assoc, mul_inv_cancel₀ (hWeight q).1.ne', one_mul]
    have hMs : Measurable w := by
      rw [show w = _ from funext hEq]
      exact hw.continuous.measurable.mul (h α).1
    apply memLp_top_of_bound hMs.aestronglyMeasurable C
    refine ae_of_all _ fun q => ?_
    rw [hEq q, norm_mul, Real.norm_of_nonneg (hWeight q).1.le]
    exact (mul_le_mul (hWeight q).2 ((h α).2.2.1 q).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  have hWeightEval (j : ℕ) (q : P) (v : Fin (CovariantSobolev.tensorRank 0 j) → Tan q) :
      CovariantSobolev.jetAt ℝ g (KnotHolonomy.Dots.Development.GaugeGeometry.trivialNativeCovariantDerivative (𝓡 4) ℝ)
        WT j q v = originalRealScalarJet g S.weight hw j q v :=
    (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g _ WT hWT
      original_real_trivial_covariant_derivative_smooth_on j q) v).symm
  obtain ⟨_,_,_,hLiftWeight⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e => e = false) hReg
  let full (p k j : ℕ) (x : X p k) (q : P) : Z p j :=
    if h : j ≤ k then proj p k ⟨j, by omega⟩ x q else 0
  have fullCore (p k j : ℕ) (hj : j ≤ k) (a : Core p k) :
      full p k j (inCore p k a) =ᵐ[μ] W a.val.val j := by
    simp only [full,dite_eq_left hj]
    change (fun q => coreJet p k a ⟨j,by omega⟩ q) =ᵐ[μ] W a.val.val j
    exact coreRead p k a ⟨j,by omega⟩

  have pairInJet (p r l m n : ℕ) (hl : n < l) (hm : n ≤ m)
      (hHigh : n = m → 4 ≤ l) :
      ∃ D : X p l →L[ℝ] X r m →L[ℝ] Jet (p+r) n,
        ∀ (x : X p l) (y : X r m) (j : Fin (n+1)),
        ∀ᵐ q ∂μ, ∀ (α : Fin (CovariantSobolev.tensorRank (p+r) j.val) → Fin 4) (k : Fin d),
          let ds := (packedDirectionsSurjective p r j.val α).choose
          let vs := (packedDirectionsSurjective p r j.val α).choose_spec.choose
          let ts := (packedDirectionsSurjective p r j.val α).choose_spec.choose_spec.choose
          D x y j q (α,k) =
            (((orderedWeightBracketWords (List.ofFn ds)).map (fun t =>
              rawWeight t.1.length (packOrderedSlots 0 t.1.length t.1.get noDir) q •
                fixedCFCBracketTerm d p r t.2.1.length t.2.2.length basis
                  (packOrderedSlots p t.2.1.length t.2.1.get vs)
                  (packOrderedSlots r t.2.2.length t.2.2.get ts)
                  (full p l t.2.1.length x q) (full r m t.2.2.length y q))).sum) k := by
    have termProduct (i j : ℕ) (hi : i+j ≤ n)
        (α : Fin (CovariantSobolev.tensorRank p i) → Fin 4)
        (β : Fin (CovariantSobolev.tensorRank r j) → Fin 4) :
        ∃ L : X p l →L[ℝ] X r m →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
          ∀ x y, (fun q => L x y q) =ᵐ[μ] fun q =>
            fixedCFCBracketTerm d p r i j basis α β (full p l i x q) (full r m j y q) := by
      have hil : i+1 ≤ l := by omega
      have hjm : j ≤ m := by omega
      let f := fixedCFCBracketTerm d p r i j basis α β
      by_cases hj : j+1 ≤ m
      · let La := four p l i hil
        let Lb := four r m j hj
        refine ⟨measuredBracketTerm μ 4 4 La Lb f, fun x y => ?_⟩
        filter_upwards [measuredBracketTerm_apply μ 4 4 La Lb f x y,
          fourRead p l i hil x, fourRead r m j hj y] with q hL hx hy
        change La x q = proj p l ⟨i,by omega⟩ x q at hx
        change Lb y q = proj r m ⟨j,by omega⟩ y q at hy
        rw [hL,hx,hy]
        simp only [full,dite_eq_left (show i ≤ l by omega),dite_eq_left hjm,f]
        rfl
      · have hi0 : i = 0 := by omega
        have hn : n = m := by omega
        subst i
        obtain ⟨La,hLa⟩ := zeroTop p l (hHigh hn)
        let Lb := proj r m ⟨j,by omega⟩
        refine ⟨measuredBracketTerm μ ∞ 2 La Lb f, fun x y => ?_⟩
        filter_upwards [measuredBracketTerm_apply μ ∞ 2 La Lb f x y, hLa x] with q hL hx
        rw [hL, hx]
        simp only [full,dite_eq_left (Nat.zero_le _),dite_eq_left hjm,Lb,f]
        rfl
    choose term termRead using termProduct
    let makeTerm (v : Fin p → Fin 4) (w : Fin r → Fin 4)
        (t : List (Fin 4) × List (Fin 4) × List (Fin 4)) :
        X p l →L[ℝ] X r m →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
      if hj : t.2.1.length + t.2.2.length ≤ n then
        let weightValue := rawWeight t.1.length (packOrderedSlots 0 t.1.length t.1.get noDir)
        measuredBilinearPostcomp (measuredScalarMultiplier μ weightValue (hRawWeight _ _))
          (term t.2.1.length t.2.2.length hj (packOrderedSlots p t.2.1.length t.2.1.get v)
            (packOrderedSlots r t.2.2.length t.2.2.get w))
      else 0
    let onDirection (j : Fin (n+1))
        (α : Fin (CovariantSobolev.tensorRank (p+r) j.val) → Fin 4) :=
      let h := packedDirectionsSurjective p r j.val α
      ((orderedWeightBracketWords (List.ofFn h.choose)).map
        (makeTerm h.choose_spec.choose h.choose_spec.choose_spec.choose)).sum
    let D := measuredDependentJetProduct (fun j : Fin (n+1) => measuredDirections μ (onDirection j))
    refine ⟨D,fun x y j => ?_⟩
    have hInd (α : Fin (CovariantSobolev.tensorRank (p+r) j.val) → Fin 4) :
        (fun q => onDirection j α x y q) =ᵐ[μ] fun q =>
          let ds := (packedDirectionsSurjective p r j.val α).choose
          let vs := (packedDirectionsSurjective p r j.val α).choose_spec.choose
          let ts := (packedDirectionsSurjective p r j.val α).choose_spec.choose_spec.choose
          ((orderedWeightBracketWords (List.ofFn ds)).map (fun t =>
            rawWeight t.1.length (packOrderedSlots 0 t.1.length t.1.get noDir) q •
              fixedCFCBracketTerm d p r t.2.1.length t.2.2.length basis
                (packOrderedSlots p t.2.1.length t.2.1.get vs)
                (packOrderedSlots r t.2.2.length t.2.2.get ts)
                (full p l t.2.1.length x q) (full r m t.2.2.length y q))).sum := by
      let h := packedDirectionsSurjective p r j.val α
      let ds := h.choose
      let vs := h.choose_spec.choose
      let ts := h.choose_spec.choose_spec.choose
      let words := orderedWeightBracketWords (List.ofFn ds)
      refine (measuredListSumCoe μ words (makeTerm vs ts) x y).trans ?_
      apply measuredListSumValues
      intro t ht
      rcases t with ⟨u,a,b⟩
      have hlen := orderedWeightBracketWords_length ht
      rw [List.length_ofFn] at hlen
      have hn : a.length + b.length ≤ n := by omega
      let weightValue := rawWeight u.length (packOrderedSlots 0 u.length u.get noDir)
      let A := packOrderedSlots p a.length a.get vs
      let B := packOrderedSlots r b.length b.get ts
      have hmeas := measuredScalarMultiplier_apply μ weightValue (hRawWeight _ _)
        (term a.length b.length hn A B x y)
      filter_upwards [hmeas,termRead a.length b.length hn A B x y] with q h1 h2
      change (makeTerm vs ts (u,a,b) x y) q = _
      simp only [makeTerm, dite_eq_left hn, measuredBilinearPostcomp_apply]
      exact h1.trans (congrArg (weightValue q • ·) h2)
    filter_upwards [measuredDirections_apply μ (onDirection j) x y, ae_all_iff.mpr hInd]
      with q hdir hsum
    intro α k
    rw [show D x y j = measuredDirections μ (onDirection j) x y from measuredDependentJetProduct_apply _ _ _ _, hdir, hsum]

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

  have castTensorSmooth {m n : ℕ} (h : m = n) (a : Tensor m)
      (hs : CovariantSobolev.SmoothTensor ad a) :
      CovariantSobolev.SmoothTensor ad (h ▸ a : Tensor n) := by
    subst n
    exact hs
  have castOrbifoldTensorSmooth {m n : ℕ} (h : m = n) (a : Tensor m)
      (ha : ASDAdjoint.OrbifoldSmoothTensor E S.atlas m a) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas n (h ▸ a) := by
    subst n
    exact ha
  have castTensorJet {m n : ℕ} (h : m = n) (a : Tensor m) (q : P)
      (j : ℕ) (ds : Fin j → Tan q) (v : Fin n → Tan q) :
      covJet (h ▸ a : Tensor n) j q (packOrderedSlots n j ds v) =
        covJet a j q (packOrderedSlots m j ds (fun i => v (Fin.cast h i))) := by
    subst n
    rfl
  let weightedBlock {p r : ℕ} (a : Tensor p) (b : Tensor r) : Tensor (p+r) :=
    fun q => S.weight q • block a b q
  have hWtBracket {p r : ℕ} (a : Tensor p) (b : Tensor r)
      (ha : CovariantSobolev.SmoothTensor ad a) (hb : CovariantSobolev.SmoothTensor ad b) :
      CovariantSobolev.SmoothTensor ad (weightedBlock a b) ∧
      (ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) (weightedBlock a b)) ∧
      ∀ (q : P) (j : ℕ) (ds : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        covJet (weightedBlock a b) j q (packOrderedSlots (p+r) j ds (Fin.append v w)) =
          ((orderedWeightBracketWords (List.ofFn ds)).map (fun t =>
            originalRealScalarJet g S.weight hw t.1.length q
              (packOrderedSlots 0 t.1.length t.1.get noDir) •
              Br q (covJet a t.2.1.length q (packOrderedSlots p t.2.1.length t.2.1.get v))
                (covJet b t.2.2.length q (packOrderedSlots r t.2.2.length t.2.2.get w)))).sum := by
    let b0 := block a b
    obtain ⟨hbs,hbo,hbj⟩ := hBracket a b ha hb
    obtain ⟨cc,hc,hco,hcj⟩ :=
      OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
        S hGeom 0 (p+r) WT b0 hWT hbs
    let hRank : 0+(p+r) = p+r := Nat.zero_add (p+r)
    let c : Tensor (p+r) := hRank ▸ cc
    have hLift : ∀ z : Completion.Surface disk,
        let C := S.atlas.charts z
        let U := ASDGeometry.uniformizingSource G ν C.chart
        ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ℝ,
          ContDiffOn ℝ ∞ F U ∧
            ∀ (w : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
              F w.val v = WT (ASDAdjoint.coverPoint ν C.chart w)
                (fun i => ASDAdjoint.coverTangent ν C.chart w (v i)) := by
      intro z C U
      obtain ⟨ϕ,hϕ,hRead,_,_,_,_⟩ := hLiftWeight z
      let op : ℝ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ℝ :=
        (continuousMultilinearCurryFin0 ℝ (Model 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      refine ⟨fun w => op (ϕ w), op.contDiff.comp_contDiffOn hϕ, fun w v => ?_⟩
      exact hRead w
    have hCJet (q : P) (j : ℕ) (ds : Fin j → Tan q) (v : Fin (p+r) → Tan q) :
        covJet c j q (packOrderedSlots (p+r) j ds v) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            originalRealScalarJet g S.weight hw t.1.length q
              (packOrderedSlots 0 t.1.length t.1.get noDir) •
              covJet b0 t.2.length q (packOrderedSlots (p+r) t.2.length t.2.get v))).sum := by
      have hp := hcj q j ds noDir v
      have hPack := castTensorJet hRank cc q j ds v
      rw [appendEmptyDirections] at hp
      refine hPack.trans (hp.trans ?_)
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      apply congrArg (fun k : ℝ => k • covJet b0 t.2.length q
        (packOrderedSlots (p+r) t.2.length t.2.get v))
      exact hWeightEval t.1.length q (packOrderedSlots 0 t.1.length t.1.get noDir)
    have hEq : c = weightedBlock a b := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have h0 := hCJet q 0 noDir v
      have hScalar : originalRealScalarJet g S.weight hw 0 q noDir = S.weight q := by
        change WT q noDir = S.weight q
        rfl
      simpa [packOrderedSlots_zero,orderedSplits,jetZero,hScalar,weightedBlock,b0,smul_apply] using h0
    have hs := castTensorSmooth hRank cc hc
    have ho (hao : ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a)
        (hbo' : ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b) :=
      castOrbifoldTensorSmooth hRank cc (hco hLift (hbo hao hbo'))
    rw [← hEq]
    refine ⟨hs,ho,fun q j ds v w => ?_⟩
    let weightPart (u : List (Tan q)) :=
      originalRealScalarJet g S.weight hw u.length q (packOrderedSlots 0 u.length u.get noDir)
    let bracketPart (u z : List (Tan q)) :=
      Br q (covJet a u.length q (packOrderedSlots p u.length u.get v))
        (covJet b z.length q (packOrderedSlots r z.length z.get w))
    rw [hCJet,orderedWeightBracketWords_sum (List.ofFn ds) weightPart bracketPart]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    rw [hbj q u.2.length u.2.get v w, List.ofFn_get]

  have framePack (q : P) {p j : ℕ} (d : Fin j → Fin 4) (v : Fin p → Fin 4) :
      (fun i => frame q (packOrderedSlots p j d v i)) =
        packOrderedSlots p j (frame q ∘ d) (frame q ∘ v) :=
    packOrderedSlots_map (frame q) p j d v
  have weightZero (q : P) (α : Fin 0 → Fin 4) : rawWeight 0 α q = S.weight q := by
    change WT q (fun i => frame q (α i)) = _
    rfl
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

  have pairActual (p r l m n : ℕ) (hl : n < l) (hm : n ≤ m)
      (hHigh : n = m → 4 ≤ l) :
      ∃ B : X p l →L[ℝ] X r m →L[ℝ] X (p+r) n, PairCore p r l m n B ∧ PairPhys p r l m n B := by
    obtain ⟨D,hD⟩ := pairInJet p r l m n hl hm hHigh
    have hOutCore (a : Core p l) (b : Core r m) :
        ∃ c : Core (p+r) n, D (inCore p l a) (inCore r m b) = coreJet (p+r) n c ∧
          c.val.val = weightedBlock a.val.val b.val.val := by
      let c := weightedBlock a.val.val b.val.val
      obtain ⟨hSmooth,hOrb,hGeo⟩ := hWtBracket a.val.val b.val.val a.val.property.1 b.val.property.1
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
          rw [readSlot,hα,framePack,hJoin,hGeo,map_list_sum,List.map_map,mappedWeightBracketWords (frame q) dn]
        apply congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k)
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        rcases t with ⟨u,v,w⟩
        have hlen := orderedWeightBracketWords_length ht
        rw [List.length_ofFn] at hlen
        have hv : v.length < l+1 := by omega
        have hw' : w.length < m+1 := by omega
        dsimp only [Function.comp_apply]
        rw [hA ⟨v.length,hv⟩,hB ⟨w.length,hw'⟩]
        change rawWeight u.length _ q • modelBr
          (selectCFCSlot d p v.length _ (W a.val.val v.length q))
          (selectCFCSlot d r w.length _ (W b.val.val w.length q)) = _
        rw [readSlot,readSlot,map_smul,hCFC]
        rw [mappedListDirections (frame q) p (fun j τ => covJet a.val.val j q τ) v va,
          mappedListDirections (frame q) r (fun j τ => covJet b.val.val j q τ) w vb]
        have hW := mappedListDirections (frame q) 0
          (fun j τ => originalRealScalarJet g S.weight hw j q τ) u noDir
        rw [show (frame q ∘ (noDir : Fin 0 → Fin 4)) = noDir from Subsingleton.elim _ _] at hW
        rw [hW]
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
    refine ⟨B,?_,?_⟩
    · intro a b x y hx hy
      have hx' : x = inCore p l a := Subtype.ext hx
      have hy' : y = inCore r m b := Subtype.ext hy
      subst x
      subst y
      obtain ⟨c,hc,hval⟩ := hOutCore a b
      refine ⟨c,(hB _ _).trans hc,fun q v t => ?_⟩
      rw [hval]
      exact congrArg (S.weight q • ·) (blockAppend a.val.val b.val.val q v t)
    · intro x y a b hx hy
      refine ⟨block a b,?_,ae_of_all _ (blockAppend a b)⟩
      change (fun q => F (block a b) q) =ᵐ[μ] fun q => S.weight q • (B x y).val 0 q
      change (fun q => F a q) =ᵐ[μ] fun q => S.weight q • x.val 0 q at hx
      change (fun q => F b q) =ᵐ[μ] fun q => S.weight q • y.val 0 q at hy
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
      simp only [List.ofFn_zero,orderedWeightBracketWords,orderedSplits,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,List.length_nil,weightZero,packOrderedSlots_zero,full,dite_eq_left (Nat.zero_le _)] at hv
      have hL := congrArg (selectCFCSlot d p 0 va) ha
      have hR := congrArg (selectCFCSlot d r 0 vb) hb
      have hBlock := blockZero p r a b q va vb
      simp only [hL,hR,map_smul,smul_apply] at hBlock
      have hLeft : F (block a b) q (α,k) =
          (S.weight q • (S.weight q • modelBr
            (selectCFCSlot d p 0 va (x.val 0 q)) (selectCFCSlot d r 0 vb (y.val 0 q)))) k := by
        rw [hα]
        exact congrArg (fun u : EuclideanSpace ℝ (Fin d) => u k) hBlock
      rw [hLeft]
      change _ = S.weight q * D x y 0 q (α,k)
      rw [hv]
      rfl

  have hs : 4 ≤ s := hGeom.order_admissible
  obtain ⟨B₀₁,hCore₀₁,hPhys₀₁⟩ := pairActual 0 1 (s+1) s s (by omega) le_rfl (fun _ => by omega)
  obtain ⟨B₁₁,hCore₁₁,hPhys₁₁⟩ := pairActual 1 1 s s (s-1) (by omega) (by omega) (fun _ => hs)
  obtain ⟨hcSmooth,hcOrb,_,_,hcNorm,_,hcExt,_⟩ :=
    OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport.the_same_incoming_cartan_and_normalized_reference_shell_are_orbifold_smooth_with_exact_higher_support
      S hGeom hReg region readTime hOpen hDis hRegion hTime ζ hζ hζPar
  have hCNormZero (q : P) : ‖W cR 0 q‖ = ‖cR q 0‖ := by
    rw [zeroRead, pointRead]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let e := CFCMetricReadout.originalMetricONB g q
    have h := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E) ad g q basis e (cR q)
    refine h.trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨Fin.elim0⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan q => ‖cR q v‖ ^ 2) (Subsingleton.elim _ _)
  have cMem (j : ℕ) : MemLp (W cR j) ∞ μ := by
    letI : MeasurableSpace (Z 0 j) := borel _
    letI : BorelSpace (Z 0 j) := ⟨rfl⟩
    have hMeas : Measurable (W cR j) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 cR hcSmooth (fun _ => 1) measurable_const j
    let body : Set P := {q | q.val ∈ originalCompletionCompactBody disk 3}
    have hBodyVolume : μ body < ⊤ :=
      OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body
        S hGeom 3
    obtain ⟨C,hC,hB⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 0 cR hcSmooth hcOrb 3 j
    have hBound (q : P) (hq : q ∈ body) : ‖W cR j q‖ ≤ C := (hB q hq).1
    cases j with
    | zero =>
      exact memLp_top_of_bound hMeas.aestronglyMeasurable 1 (ae_of_all _ fun q =>
        (le_of_eq (hCNormZero q)).trans (hcNorm q))
    | succ j =>
      have hClosed : IsClosed body :=
        (original_completion_compact_body_isCompact disk 3).isClosed.preimage continuous_subtype_val
      have hOff (q : P) (hq : q ∉ body) : W cR (j+1) q = 0 := by
        apply PiLp.ext
        intro i
        let vs := fun l => CovariantSobolev.metricFrame g q (i.1 l)
        have hz : CovariantSobolev.jetAt ad g Dref.val cR (j+1) q vs = 0 := hcExt q hq j vs
        change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad basis q
          (CovariantSobolev.jetAt ad g Dref.val cR (j+1) q vs) i.2 = 0
        rw [hz]
        simp [CovariantSobolev.metricFiberCoefficient]
      have hRestr : MemLp (W cR (j+1)) 2 (μ.restrict body) := by
        letI : IsFiniteMeasure (μ.restrict body) :=
          ⟨by simpa only [Measure.restrict_apply_univ] using hBodyVolume⟩
        exact MemLp.of_bound hMeas.aestronglyMeasurable.restrict C
          ((ae_restrict_mem hClosed.measurableSet).mono hBound)
      have hInd : body.indicator (W cR (j+1)) = W cR (j+1) := by
        funext q
        by_cases hq : q ∈ body
        · exact indicator_of_mem hq _
        · exact (indicator_of_notMem hq _).trans (hOff q hq).symm
      have hGlobal : MemLp (W cR (j+1)) 2 μ :=
        hInd ▸ (memLp_indicator_iff_restrict hClosed.measurableSet).mpr hRestr
      refine memLp_top_of_bound hGlobal.aestronglyMeasurable C (ae_of_all _ fun q => ?_)
      by_cases hq : q ∈ body
      · exact hBound q hq
      · rw [hOff q hq,norm_zero]
        exact hC.le

  let cJet (j : ℕ) : Lp (Z 0 j) ∞ μ := (cMem j).toLp (W cR j)
  let BRterm (v : Fin 1 → Fin 4) (t : List (Fin 4) × List (Fin 4)) :
      ℝ →L[ℝ] Ah →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
    if h : t.2.length ≤ s then
      measuredBracketTerm μ ∞ 2
        (ContinuousLinearMap.toSpanSingleton ℝ (cJet t.1.length))
        (proj 1 s ⟨t.2.length,by omega⟩)
        (fixedCFCBracketTerm d 0 1 t.1.length t.2.length basis
          (packOrderedSlots 0 t.1.length t.1.get noDir) (packOrderedSlots 1 t.2.length t.2.get v))
    else 0
  let cartanDirection (j : Fin (s+1))
      (α : Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4) :=
    let h := packedDirectionsSurjective 0 1 j.val α
    ((orderedSplits (List.ofFn h.choose)).map (BRterm h.choose_spec.choose_spec.choose)).sum
  let R : Ah →L[ℝ] Jet 1 s :=
    measuredDependentJetProduct (fun j : Fin (s+1) => measuredDirections μ (cartanDirection j)) 1
  have hR (x : Ah) (j : Fin (s+1)) :
      ∀ᵐ q ∂μ, ∀ (α : Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4) (k : Fin d),
        let h := packedDirectionsSurjective 0 1 j.val α
        R x j q (α,k) =
          (((orderedSplits (List.ofFn h.choose)).map (fun t =>
            fixedCFCBracketTerm d 0 1 t.1.length t.2.length basis
              (packOrderedSlots 0 t.1.length t.1.get noDir)
              (packOrderedSlots 1 t.2.length t.2.get h.choose_spec.choose_spec.choose)
              (W cR t.1.length q) (full 1 s t.2.length x q))).sum) k := by
    have hd (α : Fin (CovariantSobolev.tensorRank 1 j.val) → Fin 4) :
        (fun q => cartanDirection j α 1 x q) =ᵐ[μ] fun q =>
          let h := packedDirectionsSurjective 0 1 j.val α
          ((orderedSplits (List.ofFn h.choose)).map (fun t =>
            fixedCFCBracketTerm d 0 1 t.1.length t.2.length basis
              (packOrderedSlots 0 t.1.length t.1.get noDir)
              (packOrderedSlots 1 t.2.length t.2.get h.choose_spec.choose_spec.choose)
              (W cR t.1.length q) (full 1 s t.2.length x q))).sum := by
      let h := packedDirectionsSurjective 0 1 j.val α
      let ds := h.choose
      let v := h.choose_spec.choose_spec.choose
      let words := orderedSplits (List.ofFn ds)
      refine (measuredListSumCoe μ words (BRterm v) 1 x).trans ?_
      apply measuredListSumValues
      rintro ⟨a,b⟩ ht
      have hb := orderedSplits_right_length ht
      rw [List.length_ofFn] at hb
      have hn : b.length ≤ s := by omega
      let f := fixedCFCBracketTerm d 0 1 a.length b.length basis
        (packOrderedSlots 0 a.length a.get noDir) (packOrderedSlots 1 b.length b.get v)
      have hterm := measuredBracketTerm_apply μ ∞ 2
        (ContinuousLinearMap.toSpanSingleton ℝ (cJet a.length)) (proj 1 s ⟨b.length,by omega⟩) f 1 x
      filter_upwards [hterm,(cMem a.length).coeFn_toLp] with q hq hc
      simpa only [BRterm,dite_eq_left hn,ContinuousLinearMap.toSpanSingleton_apply_one,full,cJet,hc] using hq
    filter_upwards [measuredDirections_apply μ (cartanDirection j) 1 x, ae_all_iff.mpr hd] with q hq hs
    intro α k
    rw [show R x j = measuredDirections μ (cartanDirection j) 1 x from measuredDependentJetProduct_apply _ _ _ _,hq,hs]

  have hCartanCore (b : Core 1 s) :
      ∃ c : Core 1 s, R (inCore 1 s b) = coreJet 1 s c ∧ c.val.val = block cR b.val.val := by
    let c := block cR b.val.val
    obtain ⟨hc,hco,hcj⟩ := hBracket cR b.val.val hcSmooth b.val.property.1
    have hRead (j : Fin (s+1)) :
        (fun q => R (inCore 1 s b) j q) =ᵐ[μ] W c j.val := by
      have hB : ∀ᵐ q ∂μ, ∀ i : Fin (s+1), full 1 s i.val (inCore 1 s b) q = W b.val.val i.val q :=
        ae_all_iff.mpr fun i => fullCore 1 s i.val (by omega) b
      filter_upwards [hR (inCore 1 s b) j,hB] with q hVal hB
      apply PiLp.ext
      rintro ⟨α,k⟩
      let h := packedDirectionsSurjective 0 1 j.val α
      let ds := h.choose
      let v := h.choose_spec.choose_spec.choose
      have hn : h.choose_spec.choose = (noDir : Fin 0 → Fin 4) := Subsingleton.elim _ _
      have hα : α = packOrderedSlots 1 j.val ds (Fin.append noDir v) :=
        h.choose_spec.choose_spec.choose_spec.trans
          (congrArg (fun u : Fin 0 → Fin 4 => packOrderedSlots 1 j.val ds (Fin.append u v)) hn)
      rw [hVal α k]
      change _ = selectCFCSlot d 1 j.val α (W c j.val q) k
      have hJoin : frame q ∘ Fin.append (noDir : Fin 0 → Fin 4) v =
          Fin.append (frame q ∘ noDir) (frame q ∘ v) :=
        mapAppendDirections (frame q) noDir v
      conv_rhs =>
        rw [readSlot,hα,framePack,hJoin,hcj,map_list_sum,List.map_map,
          mappedOrderedSplitsSum (frame q) ds]
      apply congrArg (fun u : EuclideanSpace ℝ (Fin d) => u k)
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨u,w⟩ hmem
      have hl := orderedSplits_right_length hmem
      rw [List.length_ofFn] at hl
      have hw' : w.length < s+1 := by omega
      dsimp only [Function.comp_apply]
      rw [hB ⟨w.length,hw'⟩]
      change modelBr (selectCFCSlot d 0 u.length _ (W cR u.length q))
        (selectCFCSlot d 1 w.length _ (W b.val.val w.length q)) = _
      rw [readSlot,readSlot,hCFC]
      rw [mappedListDirections (frame q) 0 (fun j τ => covJet cR j q τ) u noDir,
        mappedListDirections (frame q) 1 (fun j τ => covJet b.val.val j q τ) w v]
    have hMem (j : Fin (s+1)) : MemLp (W c j.val) 2 μ :=
      (memLp_congr_ae (hRead j)).mp (Lp.memLp _)
    let cCore : Core 1 s := ⟨⟨c,hc,hMem⟩, hco hcOrb b.property⟩
    refine ⟨cCore,?_,rfl⟩
    apply PiLp.ext
    intro j
    exact Lp.ext ((hRead j).trans (coreRead 1 s cCore j).symm)
  have hRRange (x : Ah) : R x ∈ X 1 s :=
    ((closedX 1 s).preimage R.continuous).closure_subset_iff.mpr (by
      rintro _ ⟨b,rfl⟩
      obtain ⟨c,hc,_⟩ := hCartanCore b
      change R (inCore 1 s b) ∈ (X 1 s : Set (Jet 1 s))
      rw [hc]
      rw [hX]
      exact subset_closure (mem_range_self c)) (dense 1 s x)
  let BR : Ah →L[ℝ] Ah := R.codRestrict (X 1 s) hRRange
  have BRCore (b : Core 1 s) (y : Ah) (hy : y.val = coreJet 1 s b) :
      ∃ c : Core 1 s, (BR y).val = coreJet 1 s c ∧ ∀ (q : P) (v : Tan q),
        c.val.val q ![v] = Br q (cR q 0) (b.val.val q ![v]) := by
    have hy' : y = inCore 1 s b := Subtype.ext hy
    subst y
    obtain ⟨c,hc,hC⟩ := hCartanCore b
    refine ⟨c,hc,fun q v => ?_⟩
    rw [hC, ← appendEmptyOne (noDir : Fin 0 → Tan q) ![v], blockAppend]
    simp only [appendEmptyOne]
    exact congrArg (fun e : Fin 0 → Tan q => Br q (cR q e) (b.val.val q ![v])) (Subsingleton.elim _ _)

  have BRPhysical (y : Ah) (b : Tensor 1) (hy : Phys 1 s y b) :
      Phys 1 s (BR y) (block cR b) := by
    change (fun q => F (block cR b) q) =ᵐ[μ] fun q => S.weight q • R y 0 q
    change (fun q => F b q) =ᵐ[μ] fun q => S.weight q • y.val 0 q at hy
    filter_upwards [hR y 0,hy] with q hR hy
    apply PiLp.ext
    rintro ⟨α,k⟩
    let h := packedDirectionsSurjective 0 1 0 α
    let dn := h.choose
    let v := h.choose_spec.choose_spec.choose
    have hn : h.choose_spec.choose = (noDir : Fin 0 → Fin 4) := Subsingleton.elim _ _
    have hα : α = Fin.append noDir v :=
      (h.choose_spec.choose_spec.choose_spec.trans
        (packOrderedSlots_zero 1 dn (Fin.append h.choose_spec.choose v))).trans
          (congrArg (fun u : Fin 0 → Fin 4 => Fin.append u v) hn)
    have hR0 := hR α k
    change R y 0 q (α,k) = _ at hR0
    simp only [orderedSplits,List.ofFn_zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,List.length_nil,packOrderedSlots_zero,full,dite_eq_left (Nat.zero_le _),zeroRead] at hR0
    have hr := blockZero 0 1 cR b q noDir v
    simp only [hy,map_smul] at hr
    have hLeft : F (block cR b) q (α,k) =
        (S.weight q • modelBr (selectCFCSlot d 0 0 noDir (F cR q))
          (selectCFCSlot d 1 0 v (y.val 0 q))) k := by
      rw [hα]
      exact congrArg (fun u : EuclideanSpace ℝ (Fin d) => u k) hr
    rw [hLeft]
    change S.weight q * _ = S.weight q * R y 0 q (α,k)
    rw [hR0]
    rfl

  let pair := (WithLp.prodContinuousLinearEquiv 2 ℝ (X 0 (s+1)) ℝ).toContinuousLinearMap
  let first : Xh →L[ℝ] X 0 (s+1) := (ContinuousLinearMap.fst ℝ _ _).comp pair
  let second : Xh →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp pair
  let B : Xh →L[ℝ] Ah →L[ℝ] Ah :=
    B₀₁.comp first + (ContinuousLinearMap.toSpanSingleton ℝ BR).comp second
  have BVal (x : Xh) (y : Ah) :
      B x y = B₀₁ (WithLp.ofLp x).1 y + (WithLp.ofLp x).2 • BR y := rfl
  refine ⟨B₀₁,B₁₁,BR,B,hCore₀₁,hPhys₀₁,hCore₁₁,hPhys₁₁,BRCore,BVal,?_⟩
  intro x y a b hA hB
  let z := (WithLp.ofLp x).2
  let ya := B₀₁ (WithLp.ofLp x).1 y
  let yr := BR y
  obtain ⟨c,hc,hval⟩ := hPhys₀₁ _ y (a-z•cR) b hA hB
  have hCR := BRPhysical y b hB
  refine ⟨c + z • block cR b,?_,?_⟩
  · change (fun q => F (c+z • block cR b) q) =ᵐ[μ] fun q => S.weight q • (B x y).val 0 q
    change (fun q => F c q) =ᵐ[μ] fun q => S.weight q • ya.val 0 q at hc
    change (fun q => F (block cR b) q) =ᵐ[μ] fun q => S.weight q • yr.val 0 q at hCR
    have hAdd : (fun q => (ya.val 0 + z • yr.val 0) q) =ᵐ[μ]
        fun q => ya.val 0 q + (z • yr.val 0) q := Lp.coeFn_add _ _
    filter_upwards [hc,hCR,hAdd,Lp.coeFn_smul z (yr.val 0)] with q hq hR hsum hsmul
    rw [BVal]
    change F (c + z • block cR b) q = S.weight q • (ya.val 0 + z • yr.val 0) q
    rw [pointRead] at hq hR
    rw [hsum,hsmul,pointRead]
    change CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q basis
      (c q + z • block cR b q) = _
    simp only [map_add,map_smul,hq,hR,smul_add]
    let va : Z 1 0 := ya.val 0 q
    let vr : Z 1 0 := yr.val 0 q
    change S.weight q • va + z • (S.weight q • vr) =
      S.weight q • va + S.weight q • (z • vr)
    exact congrArg (fun v : Z 1 0 => S.weight q • va + v) (smul_comm z (S.weight q) vr)
  · filter_upwards [hval] with q hq t
    have hn : Fin.append (noDir : Fin 0 → Tan q) ![t] = ![t] :=
      appendEmptyOne _ _
    have hv := hq noDir ![t]
    rw [hn] at hv
    have hr := blockAppend cR b q noDir ![t]
    rw [hn] at hr
    change c q ![t] + z • block cR b q ![t] = Br q (a q 0) (b q ![t])
    rw [hv,hr]
    have hn0 : (noDir : Fin 0 → Tan q) = 0 := Subsingleton.elim _ _
    rw [hn0]
    change Br q (a q 0 - z • cR q 0) (b q ![t]) + _ = _
    let bracket := originalAdjointCommutatorFamily (E.Fiber q)
    change bracket (a q 0 - z • cR q 0) (b q ![t]) +
      z • bracket (cR q 0) (b q ![t]) = bracket (a q 0) (b q ![t])
    rw [map_sub,sub_apply,map_smul,smul_apply,sub_add_cancel]

end KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
