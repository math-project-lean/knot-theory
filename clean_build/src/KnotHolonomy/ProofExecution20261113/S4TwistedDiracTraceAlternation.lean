import KnotHolonomy.ProofExecution20261113.S4TwistedDiracCovariantHessian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B179:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5ab223f92e02_B179_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B179" then
    IO.FS.withFile "B179_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDiracTraceAlternation

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open S4TwistedDiracCovariantHessian

private abbrev S4 := S4StereographicMetric.S4

universe u

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

run_cmd recordBoundary "BEGIN"

-- The transposed sum is obtained by exchanging the two finite indices.
-- The local anticommutator then gives the symmetric term exactly.
private theorem separate_trace_and_alternation
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (F : Fin 5 → Fin 5 → V → V) (H : Fin 5 → Fin 5 → V)
    (metric : Fin 5 → Fin 5 → ℝ)
    (hSub : ∀ i j x y, F i j (x - y) = F i j x - F i j y)
    (hSym : ∀ i j, F i j (H i j) + F j i (H i j) =
      ((-2 : ℂ) * (metric i j : ℂ)) • H i j) :
    (∑ i : Fin 5, ∑ j : Fin 5, F i j (H i j)) =
      -(∑ i : Fin 5, ∑ j : Fin 5, metric i j • H i j) +
        (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, F i j (H i j - H j i) := by
  let P := ∑ i : Fin 5, ∑ j : Fin 5, F i j (H i j)
  let Q := ∑ i : Fin 5, ∑ j : Fin 5, F j i (H i j)
  let trace := ∑ i : Fin 5, ∑ j : Fin 5, metric i j • H i j
  let alt := ∑ i : Fin 5, ∑ j : Fin 5, F i j (H i j - H j i)
  have hSwap : (∑ i : Fin 5, ∑ j : Fin 5, F i j (H j i)) = Q := Finset.sum_comm
  have hAlt : alt = P - Q := by
    change (∑ i : Fin 5, ∑ j : Fin 5, F i j (H i j - H j i)) = P - Q
    simp only [hSub, Finset.sum_sub_distrib, hSwap] <;> rfl
  have hTerm (i j : Fin 5) :
      F i j (H i j) + F j i (H i j) = (-2 : ℂ) • (metric i j • H i j) := by
    calc
      _ = ((-2 : ℂ) * (metric i j : ℂ)) • H i j := hSym i j
      _ = (-2 : ℂ) • ((metric i j : ℂ) • H i j) := (smul_smul _ _ _).symm
      _ = _ := congrArg (fun z : V => (-2 : ℂ) • z)
        (IsScalarTower.algebraMap_smul ℂ (metric i j) (H i j))
  have hSymSum : P + Q = (-2 : ℂ) • trace := by
    simp only [P, Q, trace, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hTerm i j))
  have hTwo : (2 : ℂ) • P = (-2 : ℂ) • trace + alt := by
    rw [hAlt, ← hSymSum, two_smul, add_assoc]
    rw [add_comm Q (P - Q), sub_add_cancel]
  have hHalf := congrArg (fun v : V => (1 / 2 : ℂ) • v) hTwo
  have hPos : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  have hNeg : (1 / 2 : ℂ) * (-2) = -1 := by norm_num
  change P = -trace + (1 / 2 : ℂ) • alt
  simpa only [smul_add, smul_smul, hPos, hNeg, one_smul, neg_one_smul] using hHalf

run_cmd recordBoundary "FINITE_ALGEBRA_DONE"


run_cmd recordBoundary "PLUS_FIBER_ALGEBRA_BEGIN"

set_option backward.isDefEq.respectTransparency true in
private theorem plus_input_trace_and_alternation
    (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (X : Fin 5 → TangentSpace (𝓡 4) p) (H : Fin 5 → Fin 5 → TwistedPlus E p) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      twistedCliffordMinus E p (X i) (twistedCliffordPlus E p (X j) (H i j))) =
      -(∑ i : Fin 5, ∑ j : Fin 5, S4StereographicMetric.roundInner p (X i) (X j) • H i j) +
        (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
          twistedCliffordMinus E p (X i) (twistedCliffordPlus E p (X j) (H i j - H j i)) := by
  let F (i j : Fin 5) (z : TwistedPlus E p) :=
    twistedCliffordMinus E p (X i) (twistedCliffordPlus E p (X j) z)
  let metric (i j : Fin 5) := S4StereographicMetric.roundInner p (X i) (X j)
  have hSub (i j : Fin 5) (x y : TwistedPlus E p) : F i j (x - y) = F i j x - F i j y := by
    simp only [F, map_sub]
  have hSym (i j : Fin 5) : F i j (H i j) + F j i (H i j) =
      ((-2 : ℂ) * (metric i j : ℂ)) • H i j :=
    twisted_clifford_relations.1 E p (X i) (X j) (H i j)
  exact separate_trace_and_alternation F H metric hSub hSym

run_cmd recordBoundary "PLUS_FIBER_ALGEBRA_DONE"

run_cmd recordBoundary "PLUS_PUBLIC_BEGIN"

theorem diracMinus_diracPlus_trace_and_alternation :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (σ : (q : S4) → TwistedPlus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
∀ (p : S4),
let X := fun (i : Fin 5) (q : S4) =>
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
let η := fun (j : Fin 5) (q : S4) =>
  S4TwistedCovariantDerivative.tensorConnectionPlus E A σ q (X j q);
let H := fun (i j : Fin 5) =>
  S4TwistedCovariantDerivative.tensorConnectionPlus E A (η j) p (X i p) -
  S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p
    (S4NativeProjectedConnection.projectedConnection (X j) p (X i p));
let metric := fun (i j : Fin 5) => S4StereographicMetric.roundInner p (X i p) (X j p);
S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p =
  -(∑ i : Fin 5, ∑ j : Fin 5, metric i j • H i j) +
  (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
    S4TwistedClifford.twistedCliffordMinus E p (X i p)
      (S4TwistedClifford.twistedCliffordPlus E p (X j p) (H i j - H j i)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hA hC σ hσ p
  let X (j : Fin 5) (q : S4) :=
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single j (1 : ℝ))
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let η (j : Fin 5) (q : S4) := D σ q (X j q)
  let H (i j : Fin 5) := D (η j) p (X i p) -
    D σ p (S4NativeProjectedConnection.projectedConnection (X j) p (X i p))
  have hHessian := diracMinus_diracPlus_covariantHessian E A hA hC σ hσ p
  have hTrace := plus_input_trace_and_alternation E p (fun j => X j p) H
  exact hHessian.trans hTrace

run_cmd recordBoundary "PLUS_INPUT_PUBLIC_DONE"


run_cmd recordBoundary "MINUS_FIBER_ALGEBRA_BEGIN"

set_option backward.isDefEq.respectTransparency true in
private theorem minus_input_trace_and_alternation
    (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (X : Fin 5 → TangentSpace (𝓡 4) p) (H : Fin 5 → Fin 5 → TwistedMinus E p) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      twistedCliffordPlus E p (X i) (twistedCliffordMinus E p (X j) (H i j))) =
      -(∑ i : Fin 5, ∑ j : Fin 5, S4StereographicMetric.roundInner p (X i) (X j) • H i j) +
        (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
          twistedCliffordPlus E p (X i) (twistedCliffordMinus E p (X j) (H i j - H j i)) := by
  let F (i j : Fin 5) (z : TwistedMinus E p) :=
    twistedCliffordPlus E p (X i) (twistedCliffordMinus E p (X j) z)
  let metric (i j : Fin 5) := S4StereographicMetric.roundInner p (X i) (X j)
  have hSub (i j : Fin 5) (x y : TwistedMinus E p) : F i j (x - y) = F i j x - F i j y := by
    simp only [F, map_sub]
  have hSym (i j : Fin 5) : F i j (H i j) + F j i (H i j) =
      ((-2 : ℂ) * (metric i j : ℂ)) • H i j :=
    twisted_clifford_relations.2 E p (X i) (X j) (H i j)
  exact separate_trace_and_alternation F H metric hSub hSym

run_cmd recordBoundary "MINUS_FIBER_ALGEBRA_DONE"

run_cmd recordBoundary "MINUS_PUBLIC_BEGIN"

theorem diracPlus_diracMinus_trace_and_alternation :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (σ : (q : S4) → TwistedMinus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
∀ (p : S4),
let X := fun (i : Fin 5) (q : S4) =>
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
let η := fun (j : Fin 5) (q : S4) =>
  S4TwistedCovariantDerivative.tensorConnectionMinus E A σ q (X j q);
let H := fun (i j : Fin 5) =>
  S4TwistedCovariantDerivative.tensorConnectionMinus E A (η j) p (X i p) -
  S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p
    (S4NativeProjectedConnection.projectedConnection (X j) p (X i p));
let metric := fun (i j : Fin 5) => S4StereographicMetric.roundInner p (X i p) (X j p);
S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p =
  -(∑ i : Fin 5, ∑ j : Fin 5, metric i j • H i j) +
  (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
    S4TwistedClifford.twistedCliffordPlus E p (X i p)
      (S4TwistedClifford.twistedCliffordMinus E p (X j p) (H i j - H j i)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hA hC σ hσ p
  let X (j : Fin 5) (q : S4) :=
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single j (1 : ℝ))
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let η (j : Fin 5) (q : S4) := D σ q (X j q)
  let H (i j : Fin 5) := D (η j) p (X i p) -
    D σ p (S4NativeProjectedConnection.projectedConnection (X j) p (X i p))
  have hHessian := diracPlus_diracMinus_covariantHessian E A hA hC σ hσ p
  have hTrace := minus_input_trace_and_alternation E p (fun j => X j p) H
  exact hHessian.trans hTrace

run_cmd recordBoundary "MINUS_INPUT_PUBLIC_DONE"

end KnotHolonomy.ProofExecution20261113.S4TwistedDiracTraceAlternation

-- Keep the original local dictionaries in scope for the generated type witnesses.
attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

run_cmd recordBoundary "EXPECTED_DICTIONARIES_READY"

run_cmd recordBoundary "SOURCE_EOF"
