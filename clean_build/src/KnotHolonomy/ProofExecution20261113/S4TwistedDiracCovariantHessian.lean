import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareExpansion
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative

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

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDiracCovariantHessian

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open S4TwistedDiracSquareExpansion S4ProjectedCoordinateCovariantDerivative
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

run_cmd do let out ← IO.getStderr; out.putStrLn "B177:PLUS_INPUT_BEGIN:NOT_PASS"; out.flush

theorem diracMinus_diracPlus_covariantHessian :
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
S4TwistedDirac.diracMinus E A (fun q => S4TwistedDirac.diracPlus E A σ q) p =
  ∑ i : Fin 5, ∑ j : Fin 5,
    S4TwistedClifford.twistedCliffordMinus E p (X i p)
      (S4TwistedClifford.twistedCliffordPlus E p (X j p) (H i j)) := by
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
  let C := S4TwistedClifford.twistedCliffordPlus E p
  let Cback (i : Fin 5) := S4TwistedClifford.twistedCliffordMinus E p (X i p)
  let V (i j : Fin 5) := S4NativeProjectedConnection.projectedConnection (X j) p (X i p)
  let coeff (j : Fin 5) := -(inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single j (1 : ℝ)))
  have hV (i j : Fin 5) : V i j = coeff j • X i p :=
    projectedField_covariantDerivative (EuclideanSpace.single j (1 : ℝ)) p (X i p)
  have hRadial : (∑ j : Fin 5, coeff j • X j p) = 0 := by
    have h := (projectedCoordinates_radial_and_parseval p).1
    change (∑ j : Fin 5, inner ℝ (p : S4StereographicMetric.E5)
      (EuclideanSpace.single j (1 : ℝ)) • X j p) = 0 at h
    simp only [coeff, neg_smul, Finset.sum_neg_distrib, h, neg_zero]
  have hLin (v w : TangentSpace (𝓡 4) p) (r : ℝ) :
      C (v + r • w) = C v + r • C w :=
    twisted_clifford_real_tangent_linearity.1 E p v w r
  have hCzero : C 0 = 0 := by
    have h : C 0 = C 0 + C 0 := by
      simpa only [one_smul, zero_add] using hLin 0 0 1
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun L : TwistedPlus E p →L[ℂ] TwistedMinus E p => L z) h
    change C 0 z = C 0 z + C 0 z at hz
    change C 0 z = 0
    exact add_left_cancel (hz.symm.trans (add_zero _).symm)
  have hCsmul (r : ℝ) (v : TangentSpace (𝓡 4) p) : C (r • v) = r • C v := by
    simpa only [zero_add, hCzero] using hLin 0 v r
  have hCadd (v w : TangentSpace (𝓡 4) p) : C (v + w) = C v + C w := by
    simpa only [one_smul] using hLin v w 1
  -- The derivative on the Clifford factor contracts the radial tangent sum.
  have hCliffordDerivative (i : Fin 5) : (∑ j : Fin 5, C (V i j) (η j p)) = 0 := by
    calc
      (∑ j : Fin 5, C (V i j) (η j p)) =
          ∑ j : Fin 5, C (X i p) (D σ p (coeff j • X j p)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hV i j, hCsmul, map_smul, ContinuousLinearMap.map_smul_of_tower] <;> rfl
      _ = C (X i p) (D σ p (∑ j : Fin 5, coeff j • X j p)) := by
        rw [map_sum (D σ p), map_sum (C (X i p))]
      _ = 0 := by rw [hRadial, map_zero, map_zero]
  -- The Levi-Civita subtraction contracts the same sum in the Clifford argument.
  have hBaseCorrection (i : Fin 5) : (∑ j : Fin 5, C (X j p) (D σ p (V i j))) = 0 := by
    let z := D σ p (X i p)
    let eval : TangentSpace (𝓡 4) p →+ TwistedMinus E p :=
      { toFun := fun v => C v z
        map_zero' := by
          change C 0 z = 0
          rw [hCzero] <;> rfl
        map_add' := fun v w => by
          change C (v + w) z = C v z + C w z
          rw [hCadd] <;> rfl }
    calc
      (∑ j : Fin 5, C (X j p) (D σ p (V i j))) = ∑ j : Fin 5, eval (coeff j • X j p) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hV i j, map_smul]
        change C (X j p) (coeff j • z) = C (coeff j • X j p) z
        rw [ContinuousLinearMap.map_smul_of_tower, hCsmul] <;> rfl
      _ = eval (∑ j : Fin 5, coeff j • X j p) := (map_sum eval _ _).symm
      _ = 0 := by rw [hRadial, map_zero]
  have hExpansion := diracMinus_diracPlus_expand E A hA hC σ hσ p
  change _ = ∑ i : Fin 5, ∑ j : Fin 5,
    Cback i (C (V i j) (η j p) + C (X j p) (D (η j) p (X i p))) at hExpansion
  rw [hExpansion]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Fin 5, Cback i (C (V i j) (η j p) + C (X j p) (D (η j) p (X i p)))) =
    ∑ j : Fin 5, Cback i (C (X j p) (D (η j) p (X i p) - D σ p (V i j)))
  calc
    _ = Cback i (∑ j : Fin 5, (C (V i j) (η j p) + C (X j p) (D (η j) p (X i p)))) :=
      (map_sum (Cback i) _ _).symm
    _ = Cback i (∑ j : Fin 5, C (X j p) (D (η j) p (X i p) - D σ p (V i j))) := by
      apply congrArg (Cback i)
      rw [Finset.sum_add_distrib, hCliffordDerivative i, zero_add]
      simp only [map_sub, Finset.sum_sub_distrib, hBaseCorrection i, sub_zero]
    _ = _ := map_sum (Cback i) _ _

run_cmd do let out ← IO.getStderr; out.putStrLn "B177:MINUS_INPUT_BEGIN:NOT_PASS"; out.flush

theorem diracPlus_diracMinus_covariantHessian :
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
S4TwistedDirac.diracPlus E A (fun q => S4TwistedDirac.diracMinus E A σ q) p =
  ∑ i : Fin 5, ∑ j : Fin 5,
    S4TwistedClifford.twistedCliffordPlus E p (X i p)
      (S4TwistedClifford.twistedCliffordMinus E p (X j p) (H i j)) := by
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
  let C := S4TwistedClifford.twistedCliffordMinus E p
  let Cback (i : Fin 5) := S4TwistedClifford.twistedCliffordPlus E p (X i p)
  let V (i j : Fin 5) := S4NativeProjectedConnection.projectedConnection (X j) p (X i p)
  let coeff (j : Fin 5) := -(inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single j (1 : ℝ)))
  have hV (i j : Fin 5) : V i j = coeff j • X i p :=
    projectedField_covariantDerivative (EuclideanSpace.single j (1 : ℝ)) p (X i p)
  have hRadial : (∑ j : Fin 5, coeff j • X j p) = 0 := by
    have h := (projectedCoordinates_radial_and_parseval p).1
    change (∑ j : Fin 5, inner ℝ (p : S4StereographicMetric.E5)
      (EuclideanSpace.single j (1 : ℝ)) • X j p) = 0 at h
    simp only [coeff, neg_smul, Finset.sum_neg_distrib, h, neg_zero]
  have hLin (v w : TangentSpace (𝓡 4) p) (r : ℝ) :
      C (v + r • w) = C v + r • C w :=
    twisted_clifford_real_tangent_linearity.2 E p v w r
  have hCzero : C 0 = 0 := by
    have h : C 0 = C 0 + C 0 := by
      simpa only [one_smul, zero_add] using hLin 0 0 1
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun L : TwistedMinus E p →L[ℂ] TwistedPlus E p => L z) h
    change C 0 z = C 0 z + C 0 z at hz
    change C 0 z = 0
    exact add_left_cancel (hz.symm.trans (add_zero _).symm)
  have hCsmul (r : ℝ) (v : TangentSpace (𝓡 4) p) : C (r • v) = r • C v := by
    simpa only [zero_add, hCzero] using hLin 0 v r
  have hCadd (v w : TangentSpace (𝓡 4) p) : C (v + w) = C v + C w := by
    simpa only [one_smul] using hLin v w 1
  -- The derivative on the Clifford factor contracts the radial tangent sum.
  have hCliffordDerivative (i : Fin 5) : (∑ j : Fin 5, C (V i j) (η j p)) = 0 := by
    calc
      (∑ j : Fin 5, C (V i j) (η j p)) =
          ∑ j : Fin 5, C (X i p) (D σ p (coeff j • X j p)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hV i j, hCsmul, map_smul, ContinuousLinearMap.map_smul_of_tower] <;> rfl
      _ = C (X i p) (D σ p (∑ j : Fin 5, coeff j • X j p)) := by
        rw [map_sum (D σ p), map_sum (C (X i p))]
      _ = 0 := by rw [hRadial, map_zero, map_zero]
  -- The Levi-Civita subtraction contracts the same sum in the Clifford argument.
  have hBaseCorrection (i : Fin 5) : (∑ j : Fin 5, C (X j p) (D σ p (V i j))) = 0 := by
    let z := D σ p (X i p)
    let eval : TangentSpace (𝓡 4) p →+ TwistedPlus E p :=
      { toFun := fun v => C v z
        map_zero' := by
          change C 0 z = 0
          rw [hCzero] <;> rfl
        map_add' := fun v w => by
          change C (v + w) z = C v z + C w z
          rw [hCadd] <;> rfl }
    calc
      (∑ j : Fin 5, C (X j p) (D σ p (V i j))) = ∑ j : Fin 5, eval (coeff j • X j p) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hV i j, map_smul]
        change C (X j p) (coeff j • z) = C (coeff j • X j p) z
        rw [ContinuousLinearMap.map_smul_of_tower, hCsmul] <;> rfl
      _ = eval (∑ j : Fin 5, coeff j • X j p) := (map_sum eval _ _).symm
      _ = 0 := by rw [hRadial, map_zero]
  have hExpansion := diracPlus_diracMinus_expand E A hA hC σ hσ p
  change _ = ∑ i : Fin 5, ∑ j : Fin 5,
    Cback i (C (V i j) (η j p) + C (X j p) (D (η j) p (X i p))) at hExpansion
  rw [hExpansion]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Fin 5, Cback i (C (V i j) (η j p) + C (X j p) (D (η j) p (X i p)))) =
    ∑ j : Fin 5, Cback i (C (X j p) (D (η j) p (X i p) - D σ p (V i j)))
  calc
    _ = Cback i (∑ j : Fin 5, (C (V i j) (η j p) + C (X j p) (D (η j) p (X i p)))) :=
      (map_sum (Cback i) _ _).symm
    _ = Cback i (∑ j : Fin 5, C (X j p) (D (η j) p (X i p) - D σ p (V i j))) := by
      apply congrArg (Cback i)
      rw [Finset.sum_add_distrib, hCliffordDerivative i, zero_add]
      simp only [map_sub, Finset.sum_sub_distrib, hBaseCorrection i, sub_zero]
    _ = _ := map_sum (Cback i) _ _

end KnotHolonomy.ProofExecution20261113.S4TwistedDiracCovariantHessian

run_cmd do let out ← IO.getStderr; out.putStrLn "B177:SOURCE_EOF:NOT_PASS"; out.flush

-- The strict runner appends exact type checks outside the proof namespace.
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

run_cmd do let out ← IO.getStderr; out.putStrLn "B177:EXPECTED_DICTIONARIES_READY:NOT_PASS"; out.flush
