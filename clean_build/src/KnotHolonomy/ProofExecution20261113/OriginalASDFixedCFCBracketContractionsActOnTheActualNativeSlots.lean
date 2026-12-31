import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDThreeNativeJetsHaveTheirActualBoundedCubicProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open private nestedJetAt_same from KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
open private blockProduct_append from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFixedCFCBracketContractionsActOnTheActualNativeSlots

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1494:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6400cace8830_B1494_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Word4 (p : ℕ) := Fin p → Fin 4
private abbrev Block (r p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p 0
private abbrev FiberCoefficients (r : ℕ) := EuclideanSpace ℝ (Fin r)

private def bracketSlotValue (r p m t : ℕ) (B : FiberCoefficients r →L[ℝ] FiberCoefficients r →L[ℝ] FiberCoefficients r)
    (a : Word4 t → Word4 p) (c : Word4 t → Word4 m)
    (x : Block r p) (y : Block r m) : Block r t :=
  WithLp.toLp 2 fun i => B (originalCFCCoefficientSlot r p (a i.1) x)
    (originalCFCCoefficientSlot r m (c i.1) y) i.2

private def bracketSlotRight (r p m t : ℕ) (B : FiberCoefficients r →L[ℝ] FiberCoefficients r →L[ℝ] FiberCoefficients r)
    (a : Word4 t → Word4 p) (c : Word4 t → Word4 m) (x : Block r p) :
    Block r m →L[ℝ] Block r t :=
  LinearMap.toContinuousLinearMap {
    toFun := bracketSlotValue r p m t B a c x
    map_add' := by
      intro y z
      apply PiLp.ext
      intro i
      let X := originalCFCCoefficientSlot r p (a i.1) x
      let Y := originalCFCCoefficientSlot r m (c i.1)
      change B X (Y (y+z)) i.2 = B X (Y y) i.2 + B X (Y z) i.2
      simp only [map_add, PiLp.add_apply]
    map_smul' := by
      intro d y
      apply PiLp.ext
      intro i
      let X := originalCFCCoefficientSlot r p (a i.1) x
      let Y := originalCFCCoefficientSlot r m (c i.1)
      change B X (Y (d • y)) i.2 = d • B X (Y y) i.2
      simp only [map_smul, PiLp.smul_apply] }

private def bracketSlots (r p m t : ℕ)
    (B : FiberCoefficients r →L[ℝ] FiberCoefficients r →L[ℝ] FiberCoefficients r)
    (a : Word4 t → Word4 p) (c : Word4 t → Word4 m) :
    Block r p →L[ℝ] Block r m →L[ℝ] Block r t :=
  LinearMap.toContinuousLinearMap {
    toFun := bracketSlotRight r p m t B a c
    map_add' := by
      intro x z
      apply ContinuousLinearMap.ext
      intro y
      apply PiLp.ext
      intro i
      let X := originalCFCCoefficientSlot r p (a i.1)
      let Y := originalCFCCoefficientSlot r m (c i.1) y
      change B (X (x+z)) Y i.2 = B (X x) Y i.2 + B (X z) Y i.2
      simp only [map_add, add_apply, PiLp.add_apply]
    map_smul' := by
      intro d x
      apply ContinuousLinearMap.ext
      intro y
      apply PiLp.ext
      intro i
      let X := originalCFCCoefficientSlot r p (a i.1)
      let Y := originalCFCCoefficientSlot r m (c i.1) y
      change B (X (d • x)) Y i.2 = d • B (X x) Y i.2
      simp only [map_smul, smul_apply, PiLp.smul_apply] }

private theorem bracketSlots_apply
    (r p m t : ℕ) (B : FiberCoefficients r →L[ℝ] FiberCoefficients r →L[ℝ] FiberCoefficients r)
    (a : Word4 t → Word4 p) (c : Word4 t → Word4 m)
    (x : Block r p) (y : Block r m) (i : Word4 t) (f : Fin r) :
    bracketSlots r p m t B a c x y (i,f) =
      B (originalCFCCoefficientSlot r p (a i) x)
        (originalCFCCoefficientSlot r m (c i) y) f := rfl

private def nestedSlots {X Y Z V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (outer : X →L[ℝ] V →L[ℝ] V) (inner : Y →L[ℝ] Z →L[ℝ] V) :
    X →L[ℝ] Y →L[ℝ] Z →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (ContinuousLinearMap.compL ℝ Z V V (outer x)).comp inner
    map_add' := by
      intro x x'
      apply ContinuousLinearMap.ext
      intro y
      apply ContinuousLinearMap.ext
      intro z
      change outer (x+x') (inner y z) = outer x (inner y z) + outer x' (inner y z)
      rw [map_add, add_apply]
    map_smul' := by
      intro c x
      apply ContinuousLinearMap.ext
      intro y
      apply ContinuousLinearMap.ext
      intro z
      change outer (c • x) (inner y z) = c • outer x (inner y z)
      rw [map_smul, smul_apply] }

private theorem nestedSlots_bound {X Y Z V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (outer : X →L[ℝ] V →L[ℝ] V) (inner : Y →L[ℝ] Z →L[ℝ] V)
    (x : X) (y : Y) (z : Z) :
    ‖nestedSlots outer inner x y z‖ ≤ (‖outer‖*‖inner‖)*‖x‖*‖y‖*‖z‖ := by
  change ‖outer x (inner y z)‖ ≤ _
  calc
    _ ≤ ‖outer‖ * ‖x‖ * ‖inner y z‖ := outer.le_opNorm₂ x (inner y z)
    _ ≤ ‖outer‖ * ‖x‖ * (‖inner‖ * ‖y‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (inner.le_opNorm₂ y z) (by positivity)
    _ = _ := by ring

private theorem read_assembled_slot
    (r p m t : ℕ) (B : FiberCoefficients r →L[ℝ] FiberCoefficients r →L[ℝ] FiberCoefficients r)
    (a : Word4 t → Word4 p) (c : Word4 t → Word4 m)
    (x : Block r p) (y : Block r m) (i : Word4 t) :
    originalCFCCoefficientSlot r t i (bracketSlots r p m t B a c x y) =
      B (originalCFCCoefficientSlot r p (a i) x) (originalCFCCoefficientSlot r m (c i) y) := by
  apply PiLp.ext
  intro f
  change bracketSlots r p m t B a c x y (i,f) = _
  exact bracketSlots_apply r p m t B a c x y i f

run_cmd recordBoundary "FINITE_CFC_SLOT_READ_ASSEMBLY_AND_NESTED_NORM"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_native_bracket_has_its_fixed_bilinear_and_nested_trilinear_slot_contractions :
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
  let ad := ASDAdjoint.AdjointModel;
  let r := ASDDomains.coefficientDimension;
  let b := ASDDomains.coefficientBasis;
  let R := CovariantSobolev.tensorRank;
  let Word := fun p j : ℕ => Fin (R p j) → Fin 4;
  let Z := fun p j : ℕ => CovariantSobolev.JetValue (n := 4) (r := r) p j;
  let C := fun q : P => CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b;
  let B := originalModelCFCCommutator r b;
  let slot := fun (p j : ℕ) (i : Word p j) (x : Z p j) =>
    originalCFCCoefficientSlot r (R p j) i x;
  (∀ (q : P) (a c : ASDAdjoint.Fiber E q),
    C q (originalAdjointCommutator (E.Fiber q) a c) = B (C q a) (C q c)) ∧
  (∀ (p j m k t l : ℕ) (a : Word t l → Word p j) (c : Word t l → Word m k),
    ∃ L : Z p j →L[ℝ] Z m k →L[ℝ] Z t l,
      ∀ (x : Z p j) (y : Z m k) (i : Word t l) (f : Fin r),
        L x y (i,f) = B (slot p j (a i) x) (slot m k (c i) y) f) ∧
  ∀ (p j m k n s t l : ℕ)
    (a : Word t l → Word p j) (c : Word t l → Word m k) (d : Word t l → Word n s),
    ∃ (T : Z p j →L[ℝ] Z m k →L[ℝ] Z n s →L[ℝ] Z t l) (M : ℝ),
      0 ≤ M ∧
      (∀ (x : Z p j) (y : Z m k) (z : Z n s), ‖T x y z‖ ≤ M * ‖x‖ * ‖y‖ * ‖z‖) ∧
      ∀ (x : Z p j) (y : Z m k) (z : Z n s) (i : Word t l) (f : Fin r),
        T x y z (i,f) = B (slot p j (a i) x)
          (B (slot m k (c i) y) (slot n s (d i) z)) f := by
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
  intro E ad r b R Word Z C B slot
  constructor
  · intro q a c
    let J := S.adjoint
    let F := ASDAdjoint.AdjointModel
    let coord := CovariantSobolev.fiberCoordinates F (V := ASDAdjoint.Fiber E) q
    let U := J.unitaryFrame q q (mem_baseSet_trivializationAt _ _ q)
    let conj := KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation.adjointConjugation E q U
    have hFrame (x : ASDAdjoint.Fiber E q) : coord x = conj x :=
      original_actual_native_adjoint_trivialization_equals_unitary_conjugation
        E J q q (mem_baseSet_trivializationAt _ _ q) x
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
    change C q (originalAdjointCommutator (E.Fiber q) a c) =
      originalModelCFCCommutator r b (C q a) (C q c)
    have hcfc (x : ASDAdjoint.Fiber E q) : C q x = originalModelCFCCoefficientEquiv r b (coord x) :=
      original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q x
    rw [hcfc,hcfc,hcfc,originalModelCFCCommutator_full_value,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, hBracket]
  run_tac liftM (recordBoundary "SAME_ORIGINAL_UNITARY_FIBER_BRACKET_IN_CFC")
  constructor
  · intro p j m k t l a c
    refine ⟨bracketSlots r (R p j) (R m k) (R t l) B a c,?_⟩
    intro x y i f
    exact bracketSlots_apply r (R p j) (R m k) (R t l) B a c x y i f
  · intro p j m k n s t l a c d
    let L : Block r (R p j) →L[ℝ] Block r (R t l) →L[ℝ] Block r (R t l) :=
      bracketSlots r (R p j) (R t l) (R t l) B a id
    let Q : Block r (R m k) →L[ℝ] Block r (R n s) →L[ℝ] Block r (R t l) :=
      bracketSlots r (R m k) (R n s) (R t l) B c d
    refine ⟨nestedSlots L Q, ‖L‖ * ‖Q‖, mul_nonneg (norm_nonneg L) (norm_nonneg Q),
      nestedSlots_bound L Q, ?_⟩
    intro x y z i f
    change L x (Q y z) (i,f) = _
    change bracketSlots r (R p j) (R t l) (R t l) B a id x
      (bracketSlots r (R m k) (R n s) (R t l) B c d y z) (i,f) = _
    rw [bracketSlots_apply]
    change B (slot p j (a i) x)
       (originalCFCCoefficientSlot r (R t l) i
         (bracketSlots r (R m k) (R n s) (R t l) B c d y z)) f = _
    rw [read_assembled_slot]

run_cmd recordBoundary "SAME_ORDERED_BILINEAR_AND_TRILINEAR_NATIVE_COEFFICIENT_MAPS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFixedCFCBracketContractionsActOnTheActualNativeSlots
