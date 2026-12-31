import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
import Mathlib.Topology.Sequences

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2322 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  ∃ Y₀ : Submodule ℝ (WithLp 2 (H₂ × H₃)),
    (Y₀ : Set (WithLp 2 (H₂ × H₃))) = range graph ∧
    Y₀.topologicalClosure = X ∧
    ∀ x : X, ∃ (β : ℕ → Core) (xₙ : ℕ → X),
      (∀ n, (xₙ n).val = graph (β n)) ∧ Tendsto xₙ atTop (𝓝 x) ∧
      Tendsto (fun n => (WithLp.ofLp (graph (β n))).1) atTop
        (𝓝 (WithLp.ofLp x.val).1) ∧
      Tendsto (fun n => (WithLp.ofLp (graph (β n))).2) atTop
        (𝓝 (WithLp.ofLp x.val).2)

open private cutoff_hodgeAt cutoff_tensor_first_jet from
  KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
  (tensorEvaluation_mdifferentiableAt)
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness (smoothNativeTensor)

private theorem hodgeAt_add {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    ∀ (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      ASDGeometry.hodgeAt G g q (A + B) =
        ASDGeometry.hodgeAt G g q A + ASDGeometry.hodgeAt G g q B := by
  let _ := G.ambientCharts
  intro A B
  have raised (i j : Fin 4) :
      ASDGeometry.raisedCoefficient G g q (A + B) i j =
        ASDGeometry.raisedCoefficient G g q A i j + ASDGeometry.raisedCoefficient G g q B i j := by
    simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.add_apply,
      smul_add, Finset.sum_add_distrib]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
    raised, smul_eq_mul, mul_add, Finset.sum_add_distrib]

section ScalarTensor

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

private theorem tensorJet_add (g : SmoothMetric (n := 4) M)
    (T U : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) 2)
    (hT : CovariantSobolev.SmoothTensor ℝ T) (hU : CovariantSobolev.SmoothTensor ℝ U)
    (q : M) (v : Fin 3 → TangentSpace (𝓡 4) q) :
    CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) (T + U) 1 q v =
      CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) T 1 q v +
        CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) U 1 q v := by
  let X : CovariantSobolev.VectorField (n := 4) (M := M) :=
    FiberBundle.extend (Model 4) (v 0)
  let Y (i : Fin 2) : CovariantSobolev.VectorField (n := 4) (M := M) :=
    FiberBundle.extend (Model 4) (v i.succ)
  have hY (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) M)) q :=
    (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 4) (Model 4) (v i.succ)).mdifferentiableAt (by simp)
  have hEval (A : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) 2)
      (hA : CovariantSobolev.SmoothTensor ℝ A) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (fun x => A x (fun i => Y i x)) q :=
    (mdifferentiableAt_trivial_section_iff (𝓡 4) ℝ _ q).mp
      (tensorEvaluation_mdifferentiableAt ℝ A hA q Y hY)
  simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep, trivialNativeCovariantDerivative_apply]
  change mvfderiv (𝓡 4) (fun x => T x (fun i => Y i x) + U x (fun i => Y i x)) q (X q) -
    (∑ i : Fin 2, (T q
      (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j q) +
      U q (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j q))) =
      (mvfderiv (𝓡 4) (fun x => T x (fun i => Y i x)) q (X q) -
        ∑ i : Fin 2, T q
          (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j q)) +
      (mvfderiv (𝓡 4) (fun x => U x (fun i => Y i x)) q (X q) -
        ∑ i : Fin 2, U q
          (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j q))
  rw [mvfderiv_fun_add (hEval T hT) (hEval U hU)]
  simp only [add_apply, Finset.sum_add_distrib]
  abel

private theorem tensorJet_smul (g : SmoothMetric (n := 4) M)
    (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) 2)
    (hT : CovariantSobolev.SmoothTensor ℝ T) (c : ℝ)
    (q : M) (v : Fin 3 → TangentSpace (𝓡 4) q) :
    CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) (c • T) 1 q v =
      c * CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) T 1 q v := by
  have hPointwise : (fun x => c • T x) = c • T := by funext x; rfl
  simpa only [hPointwise, mvfderiv_const, zero_apply, zero_mul, add_zero] using
    cutoff_tensor_first_jet g T hT (fun _ : M => c) contMDiff_const q v

end ScalarTensor

private theorem toLp_eq_of_eq {A : Type u} {E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] {μ : Measure A} {p : ℝ≥0∞} {f g : A → E}
    (hf : MemLp f p μ) (hg : MemLp g p μ) (h : f = g) : hf.toLp f = hg.toLp g :=
  hf.toLp_congr hg (Filter.Eventually.of_forall (congrFun h))

/-- The original scalar native core graphs form a submodule, and their actual graph
sequences converge in each strong L² component of the original completion. -/
theorem the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences :
    ExpectedWholeB2322.{u} := by
  intro K disk ν omega S G M P g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge
    readZero readOne Core graph X
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let Smooth := smoothNativeTensor (n := 4) (M := P) (p := 2) ℝ
  have hTensorZero : CovariantSobolev.SmoothTensor ℝ (tensor (0 : F)) := Smooth.zero_mem
  have hTensorAdd (β γ : F) : tensor (β + γ) = tensor β + tensor γ := rfl
  have hTensorSmul (c : ℝ) (β : F) : tensor (c • β) = c • tensor β := rfl

  have hZero₀ : readZero (0 : F) = 0 := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  have hAdd₀ (β γ : F) : readZero (β + γ) = readZero β + readZero γ := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  have hSmul₀ (c : ℝ) (β : F) : readZero (c • β) = c • readZero β := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    rfl
  have hZero₁ : readOne (0 : F) = 0 := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    change CovariantSobolev.jetAt ℝ g Dref
      (0 : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 2) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2] = 0
    simpa only [zero_smul, zero_mul] using
      tensorJet_smul g (tensor (0 : F)) hTensorZero 0 q ![e q i.1,e q i.2.1,e q i.2.2]
  have hAdd₁ (β γ : F) (hβ : CovariantSobolev.SmoothTensor ℝ (tensor β))
      (hγ : CovariantSobolev.SmoothTensor ℝ (tensor γ)) :
      readOne (β + γ) = readOne β + readOne γ := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    change CovariantSobolev.jetAt ℝ g Dref (tensor (β + γ)) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2] =
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![e q i.1,e q i.2.1,e q i.2.2] +
      CovariantSobolev.jetAt ℝ g Dref (tensor γ) 1 q ![e q i.1,e q i.2.1,e q i.2.2]
    rw [hTensorAdd]
    exact tensorJet_add g (tensor β) (tensor γ) hβ hγ q _
  have hSmul₁ (c : ℝ) (β : F) (hβ : CovariantSobolev.SmoothTensor ℝ (tensor β)) :
      readOne (c • β) = c • readOne β := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    change CovariantSobolev.jetAt ℝ g Dref (tensor (c • β)) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2] =
      c * CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![e q i.1,e q i.2.1,e q i.2.2]
    rw [hTensorSmul]
    exact tensorJet_smul g (tensor β) hβ c q _

  let zeroCore : Core := ⟨0, by
    refine ⟨?_, hTensorZero, ⟨∅, isCompact_empty, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
    · intro q
      change ASDGeometry.hodgeAt G g q (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) = 0
      simpa only [zero_smul] using
        cutoff_hodgeAt G g q 0 (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    · intro s chart U
      exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    · rw [hZero₀]
      exact MemLp.zero
    · rw [hZero₁]
      exact MemLp.zero⟩
  let addCore (β γ : Core) : Core := ⟨β.val + γ.val, by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      change ASDGeometry.hodgeAt G g q (β.val q + γ.val q) = β.val q + γ.val q
      rw [hodgeAt_add G g q]
      exact congrArg₂ (· + ·) (β.property.1 q) (γ.property.1 q)
    · rw [hTensorAdd]
      exact Smooth.add_mem β.property.2.1 γ.property.2.1
    · obtain ⟨Q, hQ, hβQ⟩ := β.property.2.2.1
      obtain ⟨R, hR, hγR⟩ := γ.property.2.2.1
      refine ⟨Q ∪ R, hQ.union hR, fun q hq => ?_⟩
      change β.val q + γ.val q = 0
      rw [hβQ q (fun h => hq (Or.inl h)), hγR q (fun h => hq (Or.inr h)), add_zero]
    · intro s chart U
      obtain ⟨b, hb, hReadB, hDeckB⟩ := β.property.2.2.2.1 s
      obtain ⟨a, ha, hReadA, hDeckA⟩ := γ.property.2.2.2.1 s
      refine ⟨fun z => b z + a z, hb.add ha, ?_, ?_⟩
      · intro z v
        exact congrArg₂ (· + ·) (hReadB z v) (hReadA z v)
      · intro k z hz v
        exact congrArg₂ (· + ·) (hDeckB k z hz v) (hDeckA k z hz v)
    · rw [hAdd₀]
      exact β.property.2.2.2.2.1.add γ.property.2.2.2.2.1
    · rw [hAdd₁ _ _ β.property.2.1 γ.property.2.1]
      exact β.property.2.2.2.2.2.add γ.property.2.2.2.2.2⟩
  let smulCore (c : ℝ) (β : Core) : Core := ⟨c • β.val, by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      change ASDGeometry.hodgeAt G g q (c • β.val q) = c • β.val q
      rw [cutoff_hodgeAt G g q]
      exact congrArg (fun value => c • value) (β.property.1 q)
    · rw [hTensorSmul]
      exact Smooth.smul_mem c β.property.2.1
    · obtain ⟨Q, hQ, hβQ⟩ := β.property.2.2.1
      refine ⟨Q, hQ, fun q hq => ?_⟩
      change c • β.val q = 0
      rw [hβQ q hq, smul_zero]
    · intro s chart U
      obtain ⟨b, hb, hReadB, hDeckB⟩ := β.property.2.2.2.1 s
      refine ⟨fun z => c • b z, hb.const_smul c, ?_, ?_⟩
      · intro z v
        exact congrArg (fun value : ℝ => c • value) (hReadB z v)
      · intro k z hz v
        exact congrArg (fun value : ℝ => c • value) (hDeckB k z hz v)
    · rw [hSmul₀]
      exact β.property.2.2.2.2.1.const_smul c
    · rw [hSmul₁ _ _ β.property.2.1]
      exact β.property.2.2.2.2.2.const_smul c⟩

  have hGraphZero : graph zeroCore = 0 := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (toLp_eq_of_eq zeroCore.property.2.2.2.2.1 MemLp.zero hZero₀).trans
        (MemLp.toLp_zero _)
    · exact (toLp_eq_of_eq zeroCore.property.2.2.2.2.2 MemLp.zero hZero₁).trans
        (MemLp.toLp_zero _)
  have hGraphAdd (β γ : Core) : graph (addCore β γ) = graph β + graph γ := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (toLp_eq_of_eq (addCore β γ).property.2.2.2.2.1
        (β.property.2.2.2.2.1.add γ.property.2.2.2.2.1) (hAdd₀ β.val γ.val)).trans
        (MemLp.toLp_add β.property.2.2.2.2.1 γ.property.2.2.2.2.1)
    · exact (toLp_eq_of_eq (addCore β γ).property.2.2.2.2.2
        (β.property.2.2.2.2.2.add γ.property.2.2.2.2.2)
        (hAdd₁ β.val γ.val β.property.2.1 γ.property.2.1)).trans
        (MemLp.toLp_add β.property.2.2.2.2.2 γ.property.2.2.2.2.2)
  have hGraphSmul (c : ℝ) (β : Core) : graph (smulCore c β) = c • graph β := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (toLp_eq_of_eq (smulCore c β).property.2.2.2.2.1
        (β.property.2.2.2.2.1.const_smul c) (hSmul₀ c β.val)).trans
        (MemLp.toLp_const_smul c β.property.2.2.2.2.1)
    · exact (toLp_eq_of_eq (smulCore c β).property.2.2.2.2.2
        (β.property.2.2.2.2.2.const_smul c) (hSmul₁ c β.val β.property.2.1)).trans
        (MemLp.toLp_const_smul c β.property.2.2.2.2.2)
  let Y₀ : Submodule ℝ (WithLp 2 (H₂ × H₃)) :=
    { carrier := range graph
      zero_mem' := ⟨zeroCore, hGraphZero⟩
      add_mem' := by
        rintro _ _ ⟨β, rfl⟩ ⟨γ, rfl⟩
        exact ⟨addCore β γ, hGraphAdd β γ⟩
      smul_mem' := by
        rintro c _ ⟨β, rfl⟩
        exact ⟨smulCore c β, hGraphSmul c β⟩ }
  have hRange : (Y₀ : Set (WithLp 2 (H₂ × H₃))) = range graph := rfl
  have hX : Y₀.topologicalClosure = X := by
    change Y₀.topologicalClosure = (Submodule.span ℝ (range graph)).topologicalClosure
    rw [← hRange, Submodule.span_eq]
  refine ⟨Y₀, hRange, hX, ?_⟩
  intro x
  have hClosure : (X : Set (WithLp 2 (H₂ × H₃))) = closure (range graph) := by
    rw [← hX, Submodule.topologicalClosure_coe, hRange]
  have hx : x.val ∈ closure (range graph) := by
    rw [← hClosure]
    exact x.property
  obtain ⟨values, hValues, hLimit⟩ := mem_closure_iff_seq_limit.mp hx
  choose β hβ using hValues
  have hGraphLimit : Tendsto (fun n => graph (β n)) atTop (𝓝 x.val) := by
    simpa only [hβ] using hLimit
  let xₙ (n : ℕ) : X := ⟨graph (β n), by
    change graph (β n) ∈ (X : Set (WithLp 2 (H₂ × H₃)))
    rw [hClosure]
    exact subset_closure ⟨β n, rfl⟩⟩
  exact ⟨β, xₙ, fun _ => rfl, tendsto_subtype_rng.mpr hGraphLimit,
    (Continuous.tendsto (WithLp.continuous_fst 2 H₂ H₃) x.val).comp hGraphLimit,
    (Continuous.tendsto (WithLp.continuous_snd 2 H₂ H₃) x.val).comp hGraphLimit⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences

end
