import KnotHolonomy.ProofExecution20261113.S4TwistedDiracTraceAlternation

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDiracDifferentialCurvatureTrace

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open S4TwistedDiracTraceAlternation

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

run_cmd do let out ← IO.getStderr; out.putStrLn "B183:PLUS_INPUT_BEGIN:NOT_PASS"; out.flush

theorem diracMinus_diracPlus_actualCurvatureTrace :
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
let R := fun (i j : Fin 5) =>
  S4TwistedCovariantDerivative.tensorConnectionPlus E A (η j) p (X i p) -
  S4TwistedCovariantDerivative.tensorConnectionPlus E A (η i) p (X j p) -
  S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p
    (VectorField.mlieBracket (𝓡 4) (X i) (X j) p);
S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p =
  -(∑ i : Fin 5, H i i) +
  (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
    S4TwistedClifford.twistedCliffordMinus E p (X i p)
      (S4TwistedClifford.twistedCliffordPlus E p (X j p) (R i j)) := by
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
  let X (i : Fin 5) (q : S4) :=
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ))
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let η (j : Fin 5) (q : S4) := D σ q (X j q)
  let projected (j : Fin 5) := S4NativeProjectedConnection.projectedConnection (X j) p
  let H (i j : Fin 5) := D (η j) p (X i p) - D σ p (projected j (X i p))
  let R (i j : Fin 5) := D (η j) p (X i p) - D (η i) p (X j p) -
    D σ p (VectorField.mlieBracket (𝓡 4) (X i) (X j) p)
  let gram (i j : Fin 5) := S4StereographicMetric.roundInner p (X i p) (X j p)
  let F (j : Fin 5) : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p :=
    D (η j) p - (D σ p).comp (projected j)
  have hF (i j : Fin 5) : F j (X i p) = H i j := rfl
  have hParseval (j : Fin 5) : (∑ i : Fin 5, gram i j • X i p) = X j p :=
    (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 (X j p)
  have hTrace : (∑ i : Fin 5, ∑ j : Fin 5, gram i j • H i j) = ∑ j : Fin 5, H j j := by
    calc
      _ = (∑ j : Fin 5, ∑ i : Fin 5, gram i j • H i j) := Finset.sum_comm
      _ = ∑ j : Fin 5, F j (∑ i : Fin 5, gram i j • X i p) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum (F j)]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hF i j]
        exact ((F j).map_smul (gram i j) (X i p)).symm
      _ = ∑ j : Fin 5, H j j :=
        Finset.sum_congr rfl (fun j _ => (congrArg (F j) (hParseval j)).trans (hF j j))
  have hX (i : Fin 5) : S4NativeProjectedConnection.FieldMDiffAt (X i) p :=
    (S4TwistedDiracSmooth.projected_constant_field_smooth
      (EuclideanSpace.single i (1 : ℝ))).mdifferentiableAt (by simp)
  have hAlt (i j : Fin 5) : H i j - H j i = R i j := by
    have ht : projected j (X i p) - projected i (X j p) =
        VectorField.mlieBracket (𝓡 4) (X i) (X j) p :=
      S4NativeProjectedConnection.round_torsion_free (X i) (X j) p (hX i) (hX j)
    have hBracket : D σ p (VectorField.mlieBracket (𝓡 4) (X i) (X j) p) =
        D σ p (projected j (X i p)) - D σ p (projected i (X j p)) :=
      (congrArg (D σ p) ht.symm).trans (map_sub (D σ p) _ _)
    change (D (η j) p (X i p) - D σ p (projected j (X i p))) -
        (D (η i) p (X j p) - D σ p (projected i (X j p))) =
      D (η j) p (X i p) - D (η i) p (X j p) -
        D σ p (VectorField.mlieBracket (𝓡 4) (X i) (X j) p)
    rw [hBracket]
    abel
  let C (j : Fin 5) := S4TwistedClifford.twistedCliffordPlus E p (X j p)
  let Cback (i : Fin 5) := S4TwistedClifford.twistedCliffordMinus E p (X i p)
  have hParent := diracMinus_diracPlus_trace_and_alternation E A hA hC σ hσ p
  change _ = -(∑ i : Fin 5, ∑ j : Fin 5, gram i j • H i j) +
    (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, Cback i (C j (H i j - H j i)) at hParent
  change _ = -(∑ i : Fin 5, H i i) +
    (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, Cback i (C j (R i j))
  simpa only [hTrace, hAlt] using hParent

run_cmd do let out ← IO.getStderr; out.putStrLn "B183:MINUS_INPUT_BEGIN:NOT_PASS"; out.flush

theorem diracPlus_diracMinus_actualCurvatureTrace :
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
let R := fun (i j : Fin 5) =>
  S4TwistedCovariantDerivative.tensorConnectionMinus E A (η j) p (X i p) -
  S4TwistedCovariantDerivative.tensorConnectionMinus E A (η i) p (X j p) -
  S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p
    (VectorField.mlieBracket (𝓡 4) (X i) (X j) p);
S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p =
  -(∑ i : Fin 5, H i i) +
  (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
    S4TwistedClifford.twistedCliffordPlus E p (X i p)
      (S4TwistedClifford.twistedCliffordMinus E p (X j p) (R i j)) := by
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
  let X (i : Fin 5) (q : S4) :=
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ))
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let η (j : Fin 5) (q : S4) := D σ q (X j q)
  let projected (j : Fin 5) := S4NativeProjectedConnection.projectedConnection (X j) p
  let H (i j : Fin 5) := D (η j) p (X i p) - D σ p (projected j (X i p))
  let R (i j : Fin 5) := D (η j) p (X i p) - D (η i) p (X j p) -
    D σ p (VectorField.mlieBracket (𝓡 4) (X i) (X j) p)
  let gram (i j : Fin 5) := S4StereographicMetric.roundInner p (X i p) (X j p)
  let F (j : Fin 5) : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p :=
    D (η j) p - (D σ p).comp (projected j)
  have hF (i j : Fin 5) : F j (X i p) = H i j := rfl
  have hParseval (j : Fin 5) : (∑ i : Fin 5, gram i j • X i p) = X j p :=
    (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 (X j p)
  have hTrace : (∑ i : Fin 5, ∑ j : Fin 5, gram i j • H i j) = ∑ j : Fin 5, H j j := by
    calc
      _ = (∑ j : Fin 5, ∑ i : Fin 5, gram i j • H i j) := Finset.sum_comm
      _ = ∑ j : Fin 5, F j (∑ i : Fin 5, gram i j • X i p) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum (F j)]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hF i j]
        exact ((F j).map_smul (gram i j) (X i p)).symm
      _ = ∑ j : Fin 5, H j j :=
        Finset.sum_congr rfl (fun j _ => (congrArg (F j) (hParseval j)).trans (hF j j))
  have hX (i : Fin 5) : S4NativeProjectedConnection.FieldMDiffAt (X i) p :=
    (S4TwistedDiracSmooth.projected_constant_field_smooth
      (EuclideanSpace.single i (1 : ℝ))).mdifferentiableAt (by simp)
  have hAlt (i j : Fin 5) : H i j - H j i = R i j := by
    have ht : projected j (X i p) - projected i (X j p) =
        VectorField.mlieBracket (𝓡 4) (X i) (X j) p :=
      S4NativeProjectedConnection.round_torsion_free (X i) (X j) p (hX i) (hX j)
    have hBracket : D σ p (VectorField.mlieBracket (𝓡 4) (X i) (X j) p) =
        D σ p (projected j (X i p)) - D σ p (projected i (X j p)) :=
      (congrArg (D σ p) ht.symm).trans (map_sub (D σ p) _ _)
    change (D (η j) p (X i p) - D σ p (projected j (X i p))) -
        (D (η i) p (X j p) - D σ p (projected i (X j p))) =
      D (η j) p (X i p) - D (η i) p (X j p) -
        D σ p (VectorField.mlieBracket (𝓡 4) (X i) (X j) p)
    rw [hBracket]
    abel
  let C (j : Fin 5) := S4TwistedClifford.twistedCliffordMinus E p (X j p)
  let Cback (i : Fin 5) := S4TwistedClifford.twistedCliffordPlus E p (X i p)
  have hParent := diracPlus_diracMinus_trace_and_alternation E A hA hC σ hσ p
  change _ = -(∑ i : Fin 5, ∑ j : Fin 5, gram i j • H i j) +
    (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, Cback i (C j (H i j - H j i)) at hParent
  change _ = -(∑ i : Fin 5, H i i) +
    (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, Cback i (C j (R i j))
  simpa only [hTrace, hAlt] using hParent

end KnotHolonomy.ProofExecution20261113.S4TwistedDiracDifferentialCurvatureTrace

-- Retain the concrete dictionaries for the appended exact type checks.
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

run_cmd do let out ← IO.getStderr; out.putStrLn "B183:EXPECTED_DICTIONARIES_READY:NOT_PASS"; out.flush

run_cmd do let out ← IO.getStderr; out.putStrLn "B183:SOURCE_EOF:NOT_PASS"; out.flush
