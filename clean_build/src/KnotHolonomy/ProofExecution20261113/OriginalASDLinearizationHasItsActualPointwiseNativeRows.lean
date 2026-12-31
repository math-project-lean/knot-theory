import KnotHolonomy.ProofExecution20261113.OriginalASDCoreEstimatesConstructTheActualClosedLinearization
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private def recordBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"B1058:{stage}:NOT_PASS"
  stderr.flush

run_cmd recordBoundary "ACTUAL_FROZEN_PREDECESSORS"

private def transportBilinear {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : A ≃ₗᵢ[ℝ] V) (K : V →L[ℝ] V →L[ℝ] V) :
    A →L[ℝ] A →L[ℝ] A :=
  ((ContinuousLinearMap.compL ℝ V V A e.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    K).bilinearComp e.toContinuousLinearEquiv.toContinuousLinearMap
      e.toContinuousLinearEquiv.toContinuousLinearMap

private theorem transportBilinear_norm_le {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : A ≃ₗᵢ[ℝ] V) (K : V →L[ℝ] V →L[ℝ] V) :
    ‖transportBilinear e K‖ ≤ ‖K‖ := by
  refine (transportBilinear e K).opNorm_le_bound (norm_nonneg K) ?_
  intro a
  refine (transportBilinear e K a).opNorm_le_bound (mul_nonneg (norm_nonneg K) (norm_nonneg a)) ?_
  intro b
  change ‖e.symm (K (e a) (e b))‖ ≤ (‖K‖ * ‖a‖) * ‖b‖
  rw [e.symm.norm_map]
  calc
    _ ≤ ‖K (e a)‖ * ‖e b‖ := (K (e a)).le_opNorm (e b)
    _ ≤ (‖K‖ * ‖e a‖) * ‖e b‖ := mul_le_mul_of_nonneg_right (K.le_opNorm (e a)) (norm_nonneg _)
    _ = _ := by simp only [e.norm_map]

private def oneSlot {X A : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => X) A) : X →L[ℝ] A :=
  T.toContinuousLinearMap 0 0

private theorem oneSlot_value {X A : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => X) A) (x : X) :
    oneSlot T x = T ![x] := by
  change T (Function.update 0 0 x) = T ![x]
  congr 1
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  simp

private def composedTwoSlots {X A : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (C : A →L[ℝ] A →L[ℝ] A) (L R : X →L[ℝ] A) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A where
  toFun w := C (L (w 0)) (R (w 1))
  map_update_add' := by
    intro _ w i x y
    fin_cases i <;> simp [map_add]
  map_update_smul' := by
    intro _ w i t x
    fin_cases i <;> simp [map_smul]
  cont := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := A) (F := A)).continuous.comp
    ((C.continuous.comp (L.continuous.comp (continuous_apply 0))).prodMk
      (R.continuous.comp (continuous_apply 1)))

private def alternatingPart {X A : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A) :
    X [⋀^Fin 2]→L[ℝ] A := by
  refine ⟨T - T.domDomCongr (Equiv.swap 0 1), ?_⟩
  intro w i j he hne
  have he01 : w 0 = w 1 := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hswap : (fun i => w (Equiv.swap (0 : Fin 2) 1 i)) = w := by
    funext i
    fin_cases i <;> simp [he01]
  change T w - T (fun i => w (Equiv.swap (0 : Fin 2) 1 i)) = 0
  rw [hswap, sub_self]

private theorem alternatingPart_value {X A : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A) (x y : X) :
    alternatingPart T ![x,y] = T ![x,y] - T ![y,x] := by
  change T ![x,y] - T (fun i => ![x,y] (Equiv.swap (0 : Fin 2) 1 i)) = _
  congr 2
  funext i
  fin_cases i <;> simp

run_cmd recordBoundary "MODEL_TRANSPORT_AND_NATIVE_TOPOLOGICAL_ALTERNATION"

theorem the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∃ bracket : ∀ q : P, ASDAdjoint.Fiber E q →L[ℝ]
      ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q,
    (∀ (q : P) (A B : ASDAdjoint.Fiber E q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (bracket q A B) s =
        ASDAdjoint.AdjointFiber.toEnd _ A (ASDAdjoint.AdjointFiber.toEnd _ B s) -
          ASDAdjoint.AdjointFiber.toEnd _ B (ASDAdjoint.AdjointFiber.toEnd _ A s)) ∧
    (∃ C > (0 : ℝ), ∀ q, ‖bracket q‖ ≤ C) ∧
    (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (k : ℕ) (a : ASDAdjoint.CovariantTensor E 1)
      (b₀ : ASDLinearization.InputCore E J S.atlas g μ S.reference D k),
      let v := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D k φ b₀;
      let B := fun (q : P) (X Y : Tan q) =>
        CovariantSobolev.jetAt ad g D.val v 1 q ![X,Y] + bracket q (a q ![X]) (v q ![Y]);
      (∀ (q : P) (X Y : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (B q X Y) s =
          ASDLinearization.covariantAction E J g S.reference D a v q X Y s) ∧
      ∃ (r₀ : ASDAdjoint.CovariantTensor E 0) (F : ASDClosedGraph.TwoForm E),
        (∀ q, r₀ q 0 = ∑ i : Fin 4, ∑ j : Fin 4,
          ((CovariantSobolev.metricGram g q)⁻¹ i j) •
            B q (CovariantSobolev.tangentFrame q i) (CovariantSobolev.tangentFrame q j)) ∧
        (∀ (q : P) (X Y : Tan q), F q ![X,Y] = B q X Y - B q Y X) ∧
        ASDLinearization.ExteriorDerivativeRepresents E J g μ S.reference D a v F ∧
        (∀ (q : P) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (r₀ q 0) s =
            ASDLinearization.negativeCodifferentialAction E J g S.reference D a v q s)) := by
  intro K disk ν omega S G P E J g μ D φ ad Tan
  let : FiberBundle ad (ASDAdjoint.Fiber E) := J.fiberBundle
  let : VectorBundle ℝ ad (ASDAdjoint.Fiber E) := J.vectorBundle
  let : ContMDiffVectorBundle ∞ ad (ASDAdjoint.Fiber E) (𝓡 4) := J.smoothBundle
  let : MeasurableSpace P := borel P
  let U (q : P) : E.Fiber q ≃ₗᵢ[ℂ] ASDSectors.SU2Model :=
    J.unitaryFrame q q (mem_baseSet_trivializationAt _ _ q)
  let L (q : P) : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ad :=
    AdjointUnitaryConjugation.adjointConjugation E q (U q)
  let M := originalModelCommutatorBilinear
  let bracket (q : P) := transportBilinear (L q) M
  have hBracket (q : P) (A B : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (bracket q A B) s =
        ASDAdjoint.AdjointFiber.toEnd _ A (ASDAdjoint.AdjointFiber.toEnd _ B s) -
          ASDAdjoint.AdjointFiber.toEnd _ B (ASDAdjoint.AdjointFiber.toEnd _ A s) := by
    have hConj (T : ASDAdjoint.Fiber E q) (x : E.Fiber q) :
        ASDAdjoint.AdjointFiber.toEnd _ (L q T) (U q x) =
          U q (ASDAdjoint.AdjointFiber.toEnd _ T x) := by
      have h := DFunLike.congr_fun
        (congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q (U q)) T) (U q x)
      change _ = U q (ASDAdjoint.AdjointFiber.toEnd _ T ((U q).symm (U q x))) at h
      simpa only [LinearIsometryEquiv.symm_apply_apply] using h
    let z := M (L q A) (L q B)
    change ASDAdjoint.AdjointFiber.toEnd _ ((L q).symm z) s = _
    apply (U q).injective
    calc
      U q (ASDAdjoint.AdjointFiber.toEnd _ ((L q).symm z) s) =
          ASDAdjoint.AdjointFiber.toEnd _ (L q ((L q).symm z)) (U q s) :=
        (hConj ((L q).symm z) s).symm
      _ = ASDAdjoint.AdjointFiber.toEnd _ z (U q s) := by rw [LinearIsometryEquiv.apply_symm_apply]
      _ = ASDAdjoint.AdjointFiber.toEnd _ (L q A)
            (ASDAdjoint.AdjointFiber.toEnd _ (L q B) (U q s)) -
          ASDAdjoint.AdjointFiber.toEnd _ (L q B)
            (ASDAdjoint.AdjointFiber.toEnd _ (L q A) (U q s)) :=
        DFunLike.congr_fun (originalModelCommutatorBilinear_full_value (L q A) (L q B)) (U q s)
      _ = U q (ASDAdjoint.AdjointFiber.toEnd _ A (ASDAdjoint.AdjointFiber.toEnd _ B s)) -
          U q (ASDAdjoint.AdjointFiber.toEnd _ B (ASDAdjoint.AdjointFiber.toEnd _ A s)) := by
        rw [hConj B s, hConj A s, hConj A, hConj B]
      _ = _ := (map_sub (U q) _ _).symm
  refine ⟨bracket, hBracket, ⟨‖M‖+1, by positivity, fun q =>
    (transportBilinear_norm_le (L q) M).trans (le_add_of_nonneg_right zero_le_one)⟩, ?_⟩
  intro hφ k a b₀ v B
  have hv : CovariantSobolev.SmoothTensor ad v :=
    original_smooth_scalar_mul_tensor E J φ hφ 1 b₀.val.val b₀.val.property.1
  let Z (q : P) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (ASDAdjoint.Fiber E q) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val D v hv 1 q
  have hZ (q : P) (w : Fin 2 → Tan q) :
      Z q w = CovariantSobolev.jetAt ad g D.val v 1 q w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
      E J g S.reference.val.val D v hv 1 q) w
  let A (q : P) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (ASDAdjoint.Fiber E q) :=
    Z q + composedTwoSlots (bracket q) (oneSlot (a q)) (oneSlot (v q))
  have hA (q : P) (X Y : Tan q) : A q ![X,Y] = B q X Y := by
    change Z q ![X,Y] + bracket q (oneSlot (a q) X) (oneSlot (v q) Y) = _
    rw [hZ, oneSlot_value, oneSlot_value]
  let value (q : P) (s : E.Fiber q) : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q :=
    (ContinuousLinearMap.apply ℝ (E.Fiber q) s).comp (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q))
  have hB (q : P) (X Y : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (B q X Y) s =
        ASDLinearization.covariantAction E J g S.reference D a v q X Y s := by
    change value q s (CovariantSobolev.jetAt ad g D.val v 1 q ![X,Y] +
      bracket q (a q ![X]) (v q ![Y])) = _
    rw [map_add]
    change ASDAdjoint.AdjointFiber.toEnd _ (CovariantSobolev.jetAt ad g D.val v 1 q ![X,Y]) s +
      ASDAdjoint.AdjointFiber.toEnd _ (bracket q (a q ![X]) (v q ![Y])) s = _
    rw [hBracket]
    unfold ASDLinearization.covariantAction
    abel
  let trace (q : P) :=
    ∑ i : Fin 4, ∑ j : Fin 4, ((CovariantSobolev.metricGram g q)⁻¹ i j) •
      B q (CovariantSobolev.tangentFrame q i) (CovariantSobolev.tangentFrame q j)
  let r₀ : ASDAdjoint.CovariantTensor E 0 := fun q =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Tan q) (trace q)
  let F : ASDClosedGraph.TwoForm E := fun q => alternatingPart (A q)
  have hF (q : P) (X Y : Tan q) : F q ![X,Y] = B q X Y - B q Y X := by
    change alternatingPart (A q) ![X,Y] = _
    rw [alternatingPart_value, hA, hA]
  refine ⟨hB, r₀, F, fun _ => rfl, hF, ?_, ?_⟩
  · unfold ASDLinearization.ExteriorDerivativeRepresents
    apply Filter.Eventually.of_forall
    intro q X Y s
    change value q s (F q ![X,Y]) = _
    rw [hF, map_sub]
    exact congrArg₂ (· - ·) (hB q X Y s) (hB q Y X s)
  · intro q s
    change value q s (trace q) = _
    unfold trace ASDLinearization.negativeCodifferentialAction
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (((CovariantSobolev.metricGram g q)⁻¹ i j) • ·)
      (hB q (CovariantSobolev.tangentFrame q i) (CovariantSobolev.tangentFrame q j) s)

run_cmd recordBoundary "SAME_PHYSICAL_VARIATION_AND_EXACT_NATIVE_TRACE_EXTERIOR"

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows
