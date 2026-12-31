import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordCovariance
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import KnotHolonomy.ProofExecution20261113.S4TwistedPlusHermitianPairingSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordNamespaced
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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

namespace KnotHolonomy.ProofExecution20261113.S4DiracGreenFlux

open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate


universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5

run_cmd do let e ← IO.getStderr; e.putStrLn "B222:PAIRING_ALGEBRA_BEGIN:NOT_PASS"; e.flush

private def roundRow (p : S4) (v : TangentSpace (𝓡 4) p) : TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ :=
  (innerSL ℝ (S4OutwardNativeOrientation.ambientColumn p v)).toLinearMap.comp
    (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap

private theorem roundInner_swap (p : S4) (v w : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p v w = S4StereographicMetric.roundInner p w v :=
  real_inner_comm _ _

private theorem realCliffordSkew (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (v : TangentSpace (𝓡 4) p) (z : TwistedPlus E p) (w : TwistedMinus E p) :
    (inner ℂ (twistedCliffordPlus E p v z) w).re =
      -(inner ℂ z (twistedCliffordMinus E p v w)).re := by
  have h := congrArg Complex.re (twisted_clifford_skew_pairing E p v z w)
  simpa only [Complex.neg_re] using h

private def realCliffordPair (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4)
    (z : TwistedPlus E p) (w : TwistedMinus E p) : TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ where
  toFun v := (inner ℂ (twistedCliffordPlus E p v z) w).re
  map_add' v₁ v₂ := by
    have hAction : twistedCliffordPlus E p (v₁ + v₂) z =
        twistedCliffordPlus E p v₁ z + twistedCliffordPlus E p v₂ z := by
      have h := DFunLike.congr_fun (twisted_clifford_real_tangent_linearity.1 E p v₁ v₂ 1) z
      simpa only [one_smul, _root_.add_apply] using h
    change (inner ℂ (twistedCliffordPlus E p (v₁ + v₂) z) w).re =
      (inner ℂ (twistedCliffordPlus E p v₁ z) w).re +
        (inner ℂ (twistedCliffordPlus E p v₂ z) w).re
    rw [hAction]
    have h := inner_add_left (𝕜 := ℂ) (twistedCliffordPlus E p v₁ z)
      (twistedCliffordPlus E p v₂ z) w
    exact (congrArg Complex.re h).trans (Complex.add_re _ _)
  map_smul' r v := by
    have hZero : twistedCliffordPlus E p 0 z = 0 := by
      have h := DFunLike.congr_fun (twisted_clifford_real_tangent_linearity.1 E p 0 0 1) z
      have h' : twistedCliffordPlus E p 0 z + 0 =
          twistedCliffordPlus E p 0 z + twistedCliffordPlus E p 0 z := by
        simpa only [one_smul, add_zero, _root_.add_apply] using h
      exact (add_left_cancel h').symm
    have hAction : twistedCliffordPlus E p (r • v) z = r • twistedCliffordPlus E p v z := by
      have h := DFunLike.congr_fun (twisted_clifford_real_tangent_linearity.1 E p 0 v r) z
      simpa only [zero_add, _root_.add_apply, _root_.smul_apply, hZero] using h
    have hScale : (r : ℂ) • twistedCliffordPlus E p v z =
        r • twistedCliffordPlus E p v z := algebraMap_smul ℂ r _
    change (inner ℂ (twistedCliffordPlus E p (r • v) z) w).re =
      r * (inner ℂ (twistedCliffordPlus E p v z) w).re
    rw [hAction, ← hScale]
    have h := inner_smul_real_left (𝕜 := ℂ) (twistedCliffordPlus E p v z) w r
    exact (congrArg Complex.re h).trans (RCLike.smul_re (K := ℂ) r _)

private theorem mvfderiv_neg_real_part (f : S4 → ℂ) (p : S4)
    (v : TangentSpace (𝓡 4) p) (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p) :
    mvfderiv (𝓡 4) (fun q : S4 => -(f q).re) p v = -(mvfderiv (𝓡 4) f p v).re := by
  let L : ℂ →L[ℝ] ℝ := -Complex.reCLM
  have hSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ L := L.contDiff.contMDiff
  have hL : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) L (f p) :=
    hSmooth.mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply p hL hf v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

private theorem re_sum_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : Fin 5 → F) (b : F) :
    (inner ℂ (∑ i : Fin 5, a i) b).re = ∑ i : Fin 5, (inner ℂ (a i) b).re := by
  have h := sum_inner (𝕜 := ℂ) (Finset.univ : Finset (Fin 5)) a b
  exact (congrArg Complex.re h).trans (Complex.re_sum (s := Finset.univ) (fun i => inner ℂ (a i) b))

private theorem re_inner_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : Fin 5 → F) (b : F) :
    (inner ℂ b (∑ i : Fin 5, a i)).re = ∑ i : Fin 5, (inner ℂ b (a i)).re := by
  have h := inner_sum (𝕜 := ℂ) (Finset.univ : Finset (Fin 5)) a b
  exact (congrArg Complex.re h).trans (Complex.re_sum (s := Finset.univ) (fun i => inner ℂ b (a i)))

run_cmd do let e ← IO.getStderr; e.putStrLn "B222:FLUX_ALGEBRA_END:NOT_PASS"; e.flush

/-- The real Green flux of the two original twisted Dirac operators. -/
theorem dirac_green_flux :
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
    (∀ (s t : (q : S4) → E.Fiber q),
     ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
     ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
     ∀ (p:S4)(u:TangentSpace (𝓡 4) p),
     mvfderiv (𝓡 4) (fun q:S4=>inner ℂ (s q) (t q)) p u =
     inner ℂ (A s p u) (t p) + inner ℂ (s p) (A t p u)) →
    ∀ (σ : (q : S4) → TwistedPlus E q) (τ : (q : S4) → TwistedMinus E q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) →
    let X := fun (i : Fin 5) (q : S4) =>
      S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
    ∃ J : (p : S4) → TangentSpace (𝓡 4) p,
      (∀ (p : S4), J p = ∑ i : Fin 5,
        (inner ℂ (S4TwistedClifford.twistedCliffordPlus E p (X i p) (σ p)) (τ p)).re • X i p) ∧
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (J p)) ∧
      (∀ (p : S4), S4RoundWeightedDivergence.roundDivergence J p =
        (inner ℂ (S4TwistedDirac.diracPlus E A σ p) (τ p)).re -
        (inner ℂ (σ p) (S4TwistedDirac.diracMinus E A τ p)).re) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  dsimp only
  intro hA hC hUnitary σ τ hσ hτ
  let X (i : Fin 5) (p : S4) : TangentSpace (𝓡 4) p :=
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
  let L := S4NativeProjectedConnection.projectedConnection
  let Dplus := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let Dminus := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let a (p : S4) (v : TangentSpace (𝓡 4) p) : ℝ :=
    (inner ℂ (twistedCliffordPlus E p v (σ p)) (τ p)).re
  let η (i : Fin 5) (p : S4) := twistedCliffordMinus E p (X i p) (τ p)
  let pairing (i : Fin 5) (p : S4) := inner ℂ (σ p) (η i p)
  let term (i : Fin 5) (p : S4) : TangentSpace (𝓡 4) p := a p (X i p) • X i p
  let J (p : S4) : TangentSpace (𝓡 4) p := ∑ i : Fin 5, term i p
  have hX (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (X i p)) :=
    S4TwistedDiracSmooth.projected_constant_field_smooth (EuclideanSpace.single i (1 : ℝ))
  have hη (i : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η i p)) :=
    S4TwistedCliffordSmooth.twisted_clifford_smooth_section_apply.2 E (X i) τ (hX i) hτ
  have hPairing (i : Fin 5) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (pairing i) :=
    S4TwistedPlusHermitianPairingSmooth.twistedPlus_inner_smooth E σ (η i) hσ (hη i)
  have hSkewCoeff (i : Fin 5) :
      (fun p => a p (X i p)) = (fun p : S4 => -(pairing i p).re) :=
    funext fun p => realCliffordSkew E p (X i p) (σ p) (τ p)
  have hTerm (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (term i p)) := by
    have hCoef : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : S4 => a p (X i p)) := by
      rw [hSkewCoeff i]
      exact (-Complex.reCLM).contDiff.contMDiff.comp (hPairing i)
    exact hCoef.smul_section (hX i)
  have hSmooth : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (J p)) :=
    ContMDiff.sum_section (s := Finset.univ) (fun i _ => hTerm i)
  have hDual (p : S4) (v : TangentSpace (𝓡 4) p) :
      S4StereographicMetric.roundInner p (J p) v = a p v := by
    let co (i : Fin 5) := S4StereographicMetric.roundInner p (X i p) v
    let R := roundRow p v
    let β := realCliffordPair E p (σ p) (τ p)
    have hResolution : (∑ i : Fin 5, co i • X i p) = v :=
      (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 v
    calc
      _ = R (∑ i : Fin 5, a p (X i p) • X i p) := roundInner_swap p (J p) v
      _ = ∑ i : Fin 5, a p (X i p) • R (X i p) := by simp only [map_sum, map_smul]
      _ = ∑ i : Fin 5, co i • β (X i p) := by
        apply Finset.sum_congr rfl
        intro i _
        change a p (X i p) * S4StereographicMetric.roundInner p v (X i p) =
          co i * a p (X i p)
        rw [roundInner_swap p v (X i p)]
        exact mul_comm _ _
      _ = β (∑ i : Fin 5, co i • X i p) := by simp only [map_sum, map_smul]
      _ = _ := congrArg β hResolution
  let termPlus (p : S4) (i : Fin 5) :=
    twistedCliffordPlus E p (X i p) (Dplus σ p (X i p))
  let termMinus (p : S4) (i : Fin 5) :=
    twistedCliffordMinus E p (X i p) (Dminus τ p (X i p))
  have hDiagonal (p : S4) (i : Fin 5) :
      S4StereographicMetric.roundInner p (L J p (X i p)) (X i p) =
        (inner ℂ (termPlus p i) (τ p)).re - (inner ℂ (σ p) (termMinus p i)).re := by
    have hRound := S4NativeProjectedConnection.round_metric_compatibility J (X i) p
      (hSmooth.mdifferentiableAt (by simp)) ((hX i).mdifferentiableAt (by simp)) (X i p)
    have hPairFunction : (fun q : S4 => S4StereographicMetric.roundInner q (J q) (X i q)) =
        (fun q : S4 => -(pairing i q).re) :=
      (funext fun q => hDual q (X i q)).trans (hSkewCoeff i)
    have hMetric :
        mvfderiv (𝓡 4) (pairing i) p (X i p) =
          inner ℂ (Dplus σ p (X i p)) (η i p) + inner ℂ (σ p) (Dplus (η i) p (X i p)) :=
      S4TwistedCovariantDerivativeRegularity.tensor_connection_local_metric.1 E A hA hC hUnitary
        Set.univ isOpen_univ σ (η i) hσ.contMDiffOn (hη i).contMDiffOn p (Set.mem_univ p) (X i p)
    have hCovariance :
        Dplus (η i) p (X i p) =
          twistedCliffordMinus E p (L (X i) p (X i p)) (τ p) + termMinus p i :=
      S4TwistedCliffordCovariance.twisted_connection_clifford_covariance.2 E A hC
        Set.univ isOpen_univ (X i) (hX i).contMDiffOn p (Set.mem_univ p) τ
        (hτ.mdifferentiableAt (by simp)) (X i p)
    have hCorrection :
        S4StereographicMetric.roundInner p (J p) (L (X i) p (X i p)) =
          -(inner ℂ (σ p) (twistedCliffordMinus E p (L (X i) p (X i p)) (τ p))).re :=
      (hDual p (L (X i) p (X i p))).trans
        (realCliffordSkew E p (L (X i) p (X i p)) (σ p) (τ p))
    have hFirst : (inner ℂ (termPlus p i) (τ p)).re =
        -(inner ℂ (Dplus σ p (X i p)) (η i p)).re :=
      realCliffordSkew E p (X i p) (Dplus σ p (X i p)) (τ p)
    change mvfderiv (𝓡 4) (fun q : S4 => S4StereographicMetric.roundInner q (J q) (X i q)) p (X i p) =
      S4StereographicMetric.roundInner p (L J p (X i p)) (X i p) +
        S4StereographicMetric.roundInner p (J p) (L (X i) p (X i p)) at hRound
    rw [hPairFunction, mvfderiv_neg_real_part (pairing i) p (X i p)
      ((hPairing i).mdifferentiableAt (by simp)), hMetric, hCovariance, hCorrection] at hRound
    have hAdd := inner_add_right (𝕜 := ℂ) (σ p)
      (twistedCliffordMinus E p (L (X i) p (X i p)) (τ p)) (termMinus p i)
    rw [hAdd, Complex.add_re, Complex.add_re] at hRound
    linarith only [hRound, hFirst]
  refine ⟨J, (fun _ => rfl), hSmooth, ?_⟩
  intro p
  have hTrace : S4RoundWeightedDivergence.roundDivergence J p =
      ∑ i : Fin 5, S4StereographicMetric.roundInner p (L J p (X i p)) (X i p) :=
    (S4RoundWeightedDivergence.roundDivergence_exact J).1 p
  have hDiracPlus : S4TwistedDirac.diracPlus E A σ p = ∑ i : Fin 5, termPlus p i := by
    have hValue := congrFun (congrFun (S4TwistedDirac.dirac_data_values.1 E A) σ) p
    exact hValue.trans (congrFun (congrFun (congrFun
      S4TwistedDiracContraction.contraction_data_values.2.1 E) p) (Dplus σ p))
  have hDiracMinus : S4TwistedDirac.diracMinus E A τ p = ∑ i : Fin 5, termMinus p i := by
    have hValue := congrFun (congrFun (S4TwistedDirac.dirac_data_values.2 E A) τ) p
    exact hValue.trans (congrFun (congrFun (congrFun
      S4TwistedDiracContraction.contraction_data_values.2.2 E) p) (Dminus τ p))
  simp only [hTrace, hDiagonal, hDiracPlus, hDiracMinus, Finset.sum_sub_distrib]
  exact congrArg₂ (fun x y : ℝ => x - y)
    (re_sum_inner (F := TwistedMinus E p) (termPlus p) (τ p)).symm
    (re_inner_sum (F := TwistedPlus E p) (termMinus p) (σ p)).symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B222:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.S4DiracGreenFlux
