import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4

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
open private smooth_add jetAt_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHessianDifferenceIsTheExactFourBracketTensors

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1491:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_35abd7b61233_B1491_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open private orbifold_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

private theorem single_const {V : Type*} (x : V) : (fun _ : Fin 1 => x) = ![x] := by
  funext i
  fin_cases i
  rfl

private theorem append_single_empty {V : Type*} (x : V) (e : Fin 0 → V) :
    Fin.append ![x] e = ![x] := by
  funext i
  fin_cases i
  rfl

private theorem append_pair_empty {V : Type*} (x y : V) (e : Fin 0 → V) :
    Fin.append ![x,y] e = ![x,y] := by
  funext i
  fin_cases i <;> rfl

private theorem append_two_singles {V : Type*} (x y : V) :
    Fin.append ![x] ![y] = ![x,y] := by
  funext i
  fin_cases i <;> rfl

private theorem cons_single {V : Type*} (x y : V) : Fin.cons x ![y] = ![x,y] := by
  funext i
  fin_cases i <;> rfl

private theorem cons_empty {V : Type*} (x : V) (e : Fin 0 → V) : Fin.cons x e = ![x] := by
  funext i
  fin_cases i
  rfl

private theorem update_single {V : Type*} (v : Fin 1 → V) (x : V) :
    Function.update v 0 x = fun _ => x := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1), Function.update_self]

private theorem swap_pair {V : Type*} (x y : V) :
    (fun i => (![x,y] : Fin 2 → V) (Equiv.swap 0 1 i)) = ![y,x] := by
  funext i
  fin_cases i
  · simp [Equiv.swap_apply_left]
  · simp [Equiv.swap_apply_right]

run_cmd recordBoundary "ORDERED_FIN_ONE_AND_TWO_SLOTS_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_native_scalar_hessian_and_laplacian_differences_use_the_same_four_bracket_terms :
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  let Orb := fun (r : ℕ) (T : Tensor r) => ASDAdjoint.OrbifoldSmoothTensor E S.atlas r T;
  ∀ (a : Tensor 1), CovariantSobolev.SmoothTensor ad a → Orb 1 a →
    let A := ASDAdjoint.addToConnection E Aref a;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A),
      ∀ (u : Tensor 0), CovariantSobolev.SmoothTensor ad u → Orb 0 u →
        ∃ (b : Tensor 1) (U V W : Tensor 2),
          CovariantSobolev.SmoothTensor ad b ∧ Orb 1 b ∧
          CovariantSobolev.SmoothTensor ad U ∧ Orb 2 U ∧
          CovariantSobolev.SmoothTensor ad V ∧ Orb 2 V ∧
          CovariantSobolev.SmoothTensor ad W ∧ Orb 2 W ∧
          (∀ (q : P) (x : Tan q),
            b q ![x] = Br q (a q ![x]) (u q 0)) ∧
          (∀ (q : P) (x y : Tan q),
            U q ![x,y] = Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q ![x,y]) (u q 0) ∧
            V q ![x,y] = Br q (a q ![x]) (CovariantSobolev.jetAt ad g Dref.val u 1 q ![y]) ∧
            W q ![x,y] = Br q (a q ![x]) (b q ![y])) ∧
          let H : Tensor 2 := fun q => U q + V q + (V q).domDomCongr (Equiv.swap (0 : Fin 2) 1) + W q;
          CovariantSobolev.SmoothTensor ad H ∧ Orb 2 H ∧
          (∀ (q : P) (x y : Tan q),
            CovariantSobolev.jetAt ad g DA.val u 2 q ![x,y] -
              CovariantSobolev.jetAt ad g Dref.val u 2 q ![x,y] = H q ![x,y]) ∧
          scalarNativeDeltaCore E J g A DA u - scalarNativeDeltaCore E J g Aref Dref u =
            originalScalarMetricTrace E g H := by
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
  intro E J g Aref Dref ad hGeom Tan Tensor Br Orb a ha haOrb A DA u hu huOrb
  have bracket :=
    OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule.the_actual_native_bracket_tensor_is_orbifold_smooth_and_has_the_exact_first_leibniz_rule
      S hGeom
  have nested :=
    OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets.the_original_higher_covariant_tensor_is_orbifold_smooth_and_its_nested_jets_are_the_same_original_slots
      S hGeom
  let a₁ : Tensor 2 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha 1
  let u₁ : Tensor 1 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref u hu 1
  have ha₁ : CovariantSobolev.SmoothTensor ad a₁ :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref a ha 1
  have hu₁ : CovariantSobolev.SmoothTensor ad u₁ :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref u hu 1
  have ha₁Orb : Orb 2 a₁ := (nested 1 a ha haOrb 1).1
  have hu₁Orb : Orb 1 u₁ := (nested 0 u hu huOrb 1).1
  obtain ⟨b,hb,hbLift,hbAppend,hbRule⟩ := bracket 1 0 a u ha hu
  obtain ⟨U,hU,hULift,hUAppend,_⟩ := bracket 2 0 a₁ u ha₁ hu
  obtain ⟨V,hV,hVLift,hVAppend,_⟩ := bracket 1 1 a u₁ ha hu₁
  obtain ⟨W,hW,hWLift,hWAppend,_⟩ := bracket 1 1 a b ha hb
  have hbOrb : Orb 1 b := hbLift haOrb huOrb
  have hUOrb : Orb 2 U := hULift ha₁Orb huOrb
  have hVOrb : Orb 2 V := hVLift haOrb hu₁Orb
  have hWOrb : Orb 2 W := hWLift haOrb hbOrb
  have hbVal (q : P) (x : Tan q) : b q ![x] = Br q (a q ![x]) (u q 0) := by
    simpa only [append_single_empty] using hbAppend q ![x] 0
  have hUVal (q : P) (x y : Tan q) :
      U q ![x,y] = Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q ![x,y]) (u q 0) := by
    have he := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref a ha 1 q)
      (![x,y] : Fin 2 → Tan q)
    change a₁ q ![x,y] = _ at he
    calc
      _ = Br q (a₁ q ![x,y]) (u q 0) := by
        simpa only [append_pair_empty] using hUAppend q ![x,y] 0
      _ = _ := congrArg (fun t : ASDAdjoint.Fiber E q => Br q t (u q 0)) he
  have hVVal (q : P) (x y : Tan q) :
      V q ![x,y] = Br q (a q ![x]) (CovariantSobolev.jetAt ad g Dref.val u 1 q ![y]) := by
    have he := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref u hu 1 q)
      (![y] : Fin 1 → Tan q)
    change u₁ q ![y] = _ at he
    calc
      _ = Br q (a q ![x]) (u₁ q ![y]) := by
        simpa only [append_two_singles] using hVAppend q ![x] ![y]
      _ = _ := congrArg (Br q (a q ![x])) he
  have hWVal (q : P) (x y : Tan q) : W q ![x,y] = Br q (a q ![x]) (b q ![y]) := by
    simpa only [append_two_singles] using hWAppend q ![x] ![y]
  have hbJet (q : P) (x y : Tan q) :
      CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] = U q ![x,y] + V q ![y,x] := by
    have hr := hbRule q x ![y] 0
    rw [append_single_empty, cons_single, cons_empty] at hr
    rw [hUVal, hVVal]
    exact hr
  run_tac liftM (recordBoundary "EXACT_FOUR_BRACKET_TENSORS_AND_FIRST_BRACKET_JET")
  let τ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let Vswap : Tensor 2 := fun q => (V q).domDomCongr τ
  have hVswap (q : P) (x y : Tan q) : Vswap q ![x,y] = V q ![y,x] :=
    congrArg (V q) (swap_pair x y)
  have hVswapS : CovariantSobolev.SmoothTensor ad Vswap := by
    intro q α
    have hs := hV q (fun i => α (τ i))
    exact hs
  have hVswapOrb : Orb 2 Vswap := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨F,hF,hRead,_⟩ := hVOrb s
    let L := (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Model 4) ASDAdjoint.AdjointModel τ).toContinuousLinearEquiv
    have hSmooth : ContDiffOn ℝ ∞ (fun z => (F z).domDomCongr τ)
        (ASDGeometry.uniformizingSource G ν C.chart) :=
      L.toContinuousLinearMap.contDiff.comp_contDiffOn hF
    apply original_smooth_native_tensor_lift_is_orbifold E C 2 Vswap
      (fun z => (F z).domDomCongr τ) hSmooth
    intro z v
    exact hRead z (fun i => v (τ i))
  let H : Tensor 2 := fun q => U q + V q + Vswap q + W q
  have hHS : CovariantSobolev.SmoothTensor ad H :=
    smooth_add E J (U + V + Vswap) W
      (smooth_add E J (U + V) Vswap (smooth_add E J U V hU hV) hVswapS) hW
  have hHOrb : Orb 2 H :=
    orbifold_add E S.atlas 2 (U + V + Vswap) W
      (orbifold_add E S.atlas 2 (U + V) Vswap
        (orbifold_add E S.atlas 2 U V hUOrb hVOrb) hVswapOrb) hWOrb
  have hH (q : P) (x y : Tan q) :
      CovariantSobolev.jetAt ad g DA.val u 2 q ![x,y] -
      CovariantSobolev.jetAt ad g Dref.val u 2 q ![x,y] = H q ![x,y] := by
    obtain ⟨X,hX,hx⟩ := original_global_smooth_vector_field_with_value q x
    obtain ⟨Y,hY,hy⟩ := original_global_smooth_vector_field_with_value q y
    let field := CovariantSobolev.VectorField (n := 4) (M := P)
    let L : Fin 2 → field := Fin.cons X (fun _ : Fin 1 => Y)
    have hL (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun z => (⟨z,L i z⟩ : TangentBundle (𝓡 4) P)) q := by
      fin_cases i
      · exact hX.contMDiffAt.mdifferentiableAt (by simp)
      · exact hY.contMDiffAt.mdifferentiableAt (by simp)
    have hLval : (fun i => L i q) = ![x,y] := by
      funext i
      fin_cases i
      · exact hx
      · exact hy
    let bY : ASDAdjoint.Section E := fun z => b z ![Y z]
    let lc := CovariantSobolev.leviCivitaFormula g Y X q
    have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g Dref.val b hb q L hL
    have hFirst := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val b hb q)
      (![x,y] : Fin 2 → Tan q)
    have hbStep : Dref.val bY q (X q) - b q ![lc] =
        CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] := by
      rw [hLval, hFirst] at hStep
      simp only [CovariantSobolev.covariantStep, L, Fin.cons_zero, Fin.cons_succ] at hStep
      have hSection : (fun z : P => b z (fun _ : Fin 1 => Y z)) = bY := by
        funext z
        exact congrArg (b z) (single_const (Y z))
      have hCorrection : b q (fun _ : Fin 1 => lc) = b q ![lc] :=
        congrArg (b q) (single_const lc)
      have hSum :
          (∑ i : Fin 1, b q (fun j =>
            (Function.update (fun _ : Fin 1 => Y) i (CovariantSobolev.leviCivitaFormula g Y X)) j q)) =
              b q (fun _ : Fin 1 => lc) := by
        rw [Fin.sum_univ_one, update_single]
      rw [hSection] at hStep
      change Dref.val bY q (X q) -
          (∑ i : Fin 1, b q (fun j =>
            (Function.update (fun _ : Fin 1 => Y) i (CovariantSobolev.leviCivitaFormula g Y X)) j q)) =
          CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] at hStep
      rw [hSum, hCorrection] at hStep
      exact hStep
    have hEvalA (z : P) (v : Tan z) : a z (fun _ : Fin 1 => v) = a z ![v] :=
      congrArg (a z) (single_const v)
    have hYRead : (fun z : P => Br z (a z (fun _ : Fin 1 => Y z)) (u z 0)) = bY := by
      funext z
      rw [hEvalA]
      exact (hbVal z (Y z)).symm
    have huRead : CovariantSobolev.jetAt ad g Dref.val u 1 q ![y] =
        Dref.val (fun z => u z 0) q y :=
      actual_scalar_first_jet_is_native_derivative E J g Aref Dref u q ![y]
    have hDiff := original_actual_scalar_second_native_jet_connection_difference_value E J g
      Aref Dref a DA u hu X Y hX hY q
    change _ = Dref.val (fun z => Br z (a z (fun _ : Fin 1 => Y z)) (u z 0)) q (X q) +
      Br q (a q (fun _ : Fin 1 => X q)) (Dref.val (fun z => u z 0) q (Y q)) +
      Br q (a q (fun _ : Fin 1 => X q))
        (Br q (a q (fun _ : Fin 1 => Y q)) (u q 0)) -
      Br q (a q (fun _ : Fin 1 => lc)) (u q 0) at hDiff
    rw [hYRead] at hDiff
    simp only [hEvalA,hx,hy] at hDiff
    rw [← huRead, ← hVVal q x y, ← hbVal q y, ← hWVal q x y, ← hbVal q lc] at hDiff
    rw [hDiff]
    calc
      _ = (Dref.val bY q x - b q ![lc]) + V q ![x,y] + W q ![x,y] := by abel
      _ = H q ![x,y] := by
        rw [← hx, hbStep, hbJet, hx]
        simp only [H, add_apply, hVswap]
        abel
  run_tac liftM (recordBoundary "NATIVE_HESSIAN_DIFFERENCE_WITH_SAME_LEVI_CIVITA_CORRECTION")
  refine ⟨b,U,V,W,hb,hbOrb,hU,hUOrb,hV,hVOrb,hW,hWOrb,hbVal,
    fun q x y => ⟨hUVal q x y,hVVal q x y,hWVal q x y⟩,hHS,hHOrb,hH,?_⟩
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  let m (i : Fin 4) := CovariantSobolev.metricFrame g q i
  let e (i : Fin 4) := CovariantSobolev.tangentFrame q i
  let R (i j : Fin 4) := (CovariantSobolev.metricGram g q)⁻¹ i j
  change -(∑ i : Fin 4, ∑ j : Fin 4,
      R i j • CovariantSobolev.jetAt ad g DA.val u 2 q ![e i,e j]) -
    -(∑ i : Fin 4, ∑ j : Fin 4,
      R i j • CovariantSobolev.jetAt ad g Dref.val u 2 q ![e i,e j]) =
      -(∑ i : Fin 4, H q ![m i,m i])
  rw [← original_scalar_second_jet_trace E J g A DA u hu q,
      ← original_scalar_second_jet_trace E J g Aref Dref u hu q]
  change -(∑ i : Fin 4, CovariantSobolev.jetAt ad g DA.val u 2 q ![m i,m i]) -
    -(∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val u 2 q ![m i,m i]) = _
  have hSum : (∑ i : Fin 4, CovariantSobolev.jetAt ad g DA.val u 2 q ![m i,m i]) -
      (∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val u 2 q ![m i,m i]) =
        ∑ i : Fin 4, H q ![m i,m i] := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hH q (m i) (m i)
  rw [← hSum]
  abel

run_cmd recordBoundary "SAME_ORIGINAL_METRIC_TRACE_GIVES_NATIVE_LAPLACIAN_DIFFERENCE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHessianDifferenceIsTheExactFourBracketTensors
