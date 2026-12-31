import KnotHolonomy.ProofExecution20261113.S4TwistedPlusHermitianPairingSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity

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

namespace KnotHolonomy.ProofExecution20261113.S4TwistedPlusEnergyFlux

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B218:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8e7f1a741ec6_B218_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B218" then
    IO.FS.withFile "B218_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5

private def projectedDirection (i : Fin 5) (p : S4) : TangentSpace (𝓡 4) p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private def roundRow (p : S4) (v : TangentSpace (𝓡 4) p) : TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ :=
  (innerSL ℝ (S4OutwardNativeOrientation.ambientColumn p v)).toLinearMap.comp
    (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap

private theorem roundRow_apply (p : S4) (v w : TangentSpace (𝓡 4) p) :
    roundRow p v w = S4StereographicMetric.roundInner p v w := rfl

private theorem roundInner_swap (p : S4) (v w : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p v w = S4StereographicMetric.roundInner p w v :=
  real_inner_comm _ _

def twistedPlusEnergyFlux :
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
  ∀ (σ : (q : S4) → TwistedPlus E q),
  (p : S4) → TangentSpace (𝓡 4) p := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro σ p
  exact ∑ i : Fin 5,
    (inner ℂ (S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p (projectedDirection i p))
      (σ p)).re • projectedDirection i p

theorem twistedPlusEnergyFlux_value :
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
  ∀ (σ : (q : S4) → TwistedPlus E q),
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let X := fun (i : Fin 5) (q : S4) =>
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
  ∀ (p : S4),
    twistedPlusEnergyFlux E A σ p =
      ∑ i : Fin 5, (inner ℂ (D σ p (X i p)) (σ p)).re • X i p := by
  intro E A σ
  dsimp only
  intro p
  rfl

run_cmd recordBoundary "LITERAL_ENERGY_FLUX_DATA_END"

private theorem mvfderiv_real_part (f : S4 → ℂ) (p : S4)
    (v : TangentSpace (𝓡 4) p) (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p) :
    mvfderiv (𝓡 4) (fun q : S4 => (f q).re) p v = (mvfderiv (𝓡 4) f p v).re := by
  have hSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ Complex.reCLM :=
    Complex.reCLM.contDiff.contMDiff
  have hre : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) Complex.reCLM (f p) :=
    hSmooth.mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply p hre hf v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

private theorem realInner_sum_left {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : Fin 5 → F) (b : F) :
    (inner ℂ (∑ i : Fin 5, a i) b).re = ∑ i : Fin 5, (inner ℂ (a i) b).re := by
  have h := sum_inner (𝕜 := ℂ) (Finset.univ : Finset (Fin 5)) a b
  exact (congrArg Complex.re h).trans (Complex.re_sum (s := Finset.univ) (fun i => inner ℂ (a i) b))

run_cmd recordBoundary "REAL_PART_CHAIN_END"

theorem twistedPlusEnergyFlux_exact :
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
  ∀ (σ : (q : S4) → TwistedPlus E q),
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let X := fun (i : Fin 5) (q : S4) =>
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
  let J := twistedPlusEnergyFlux E A σ;
  let L := S4NativeProjectedConnection.projectedConnection;
  ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun p : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (J p)) ∧
  (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
    S4StereographicMetric.roundInner p (J p) v = (inner ℂ (D σ p v) (σ p)).re) ∧
  (∀ (p : S4), S4RoundWeightedDivergence.roundDivergence J p =
    (inner ℂ (∑ i : Fin 5,
      (D (fun q : S4 => D σ q (X i q)) p (X i p) - D σ p (L (X i) p (X i p))))
      (σ p)).re + ∑ i : Fin 5, ‖D σ p (X i p)‖ ^ 2) := by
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
  intro hA hC hUnitary σ hσ
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let X := projectedDirection
  let J := twistedPlusEnergyFlux E A σ
  let L := S4NativeProjectedConnection.projectedConnection
  let η (i : Fin 5) (p : S4) := D σ p (X i p)
  let pairing (i : Fin 5) (p : S4) := inner ℂ (η i p) (σ p)
  let fluxTerm (i : Fin 5) (p : S4) := (pairing i p).re • X i p

  have hX (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (X i p)) :=
    S4TwistedDiracSmooth.projected_constant_field_smooth (EuclideanSpace.single i (1 : ℝ))
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) Set.univ := by
    simpa using hσ.contMDiffOn
  have hJet := contMDiffOn_univ.mp
    (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1 E A hA hC σ hσOn)
  have hη (i : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η i p)) :=
    hJet.clm_bundle_apply (hX i)
  have hPairing (i : Fin 5) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (pairing i) :=
    S4TwistedPlusHermitianPairingSmooth.twistedPlus_inner_smooth E (η i) σ (hη i) hσ
  have hFluxTerm (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (fluxTerm i p)) := by
    have hRe : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : S4 => (pairing i p).re) :=
      Complex.reCLM.contDiff.contMDiff.comp (hPairing i)
    exact hRe.smul_section (hX i)
  have hValue : J = (fun p : S4 => ∑ i : Fin 5, fluxTerm i p) :=
    funext fun p => twistedPlusEnergyFlux_value E A σ p
  have hSmooth : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (J p)) := by
    rw [hValue]
    exact ContMDiff.sum_section (s := Finset.univ) (fun i _ => hFluxTerm i)

  have hDual (p : S4) (v : TangentSpace (𝓡 4) p) :
      S4StereographicMetric.roundInner p (J p) v = (inner ℂ (D σ p v) (σ p)).re := by
    let co (i : Fin 5) := S4StereographicMetric.roundInner p (X i p) v
    have hResolution : (∑ i : Fin 5, co i • X i p) = v :=
      (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 v
    have hDerivative : D σ p v = ∑ i : Fin 5, co i • η i p := by
      have h := congrArg (fun u => D σ p u) hResolution
      simpa only [map_sum, map_smul] using h.symm
    let R := roundRow p v
    calc
      S4StereographicMetric.roundInner p (J p) v =
          R (∑ i : Fin 5, (pairing i p).re • X i p) := by
        rw [congrFun hValue p]
        exact roundInner_swap p _ v
      _ = ∑ i : Fin 5, (pairing i p).re • R (X i p) := by
        simp only [map_sum, map_smul]
      _ = ∑ i : Fin 5, (pairing i p).re * co i := by
        apply Finset.sum_congr rfl
        intro i _
        change (pairing i p).re * S4StereographicMetric.roundInner p v (X i p) =
          (pairing i p).re * S4StereographicMetric.roundInner p (X i p) v
        rw [roundInner_swap p v (X i p)]
      _ = ∑ i : Fin 5, (inner ℂ (co i • η i p) (σ p)).re := by
        apply Finset.sum_congr rfl
        intro i _
        have hScale : (co i : ℂ) • η i p = co i • η i p :=
          algebraMap_smul ℂ (co i) (η i p)
        have hInner : inner ℂ ((co i : ℂ) • η i p) (σ p) = co i • pairing i p :=
          inner_smul_real_left (𝕜 := ℂ) (η i p) (σ p) (co i)
        rw [← hScale, hInner]
        exact (mul_comm _ _).trans (RCLike.smul_re (K := ℂ) (co i) (pairing i p)).symm
      _ = (inner ℂ (∑ i : Fin 5, co i • η i p) (σ p)).re :=
        (realInner_sum_left (F := TwistedPlus E p) (fun i => co i • η i p) (σ p)).symm
      _ = (inner ℂ (D σ p v) (σ p)).re :=
        congrArg (fun z : TwistedPlus E p => (inner ℂ z (σ p)).re) hDerivative.symm

  let second (i : Fin 5) (p : S4) :=
    D (η i) p (X i p) - D σ p (L (X i) p (X i p))
  have hDiagonal (p : S4) (i : Fin 5) :
      S4StereographicMetric.roundInner p (L J p (X i p)) (X i p) =
        (inner ℂ (second i p) (σ p)).re + ‖η i p‖ ^ 2 := by
    have hRound := S4NativeProjectedConnection.round_metric_compatibility J (X i) p
      (hSmooth.mdifferentiableAt (by simp)) ((hX i).mdifferentiableAt (by simp)) (X i p)
    have hPairFunction : (fun q : S4 => S4StereographicMetric.roundInner q (J q) (X i q)) =
        (fun q : S4 => (pairing i q).re) :=
      funext fun q => hDual q (X i q)
    have hMet :
        mvfderiv (𝓡 4) (pairing i) p (X i p) =
          inner ℂ (D (η i) p (X i p)) (σ p) + inner ℂ (η i p) (η i p) :=
      S4TwistedCovariantDerivativeRegularity.tensor_connection_local_metric.1 E A hA hC hUnitary
        Set.univ isOpen_univ (η i) σ (hη i).contMDiffOn hσ.contMDiffOn p (Set.mem_univ p) (X i p)
    change mvfderiv (𝓡 4) (fun q : S4 => S4StereographicMetric.roundInner q (J q) (X i q)) p (X i p) =
      S4StereographicMetric.roundInner p (L J p (X i p)) (X i p) +
        S4StereographicMetric.roundInner p (J p) (L (X i) p (X i p)) at hRound
    rw [hPairFunction, mvfderiv_real_part (pairing i) p (X i p)
      ((hPairing i).mdifferentiableAt (by simp)), hMet,
      hDual p (L (X i) p (X i p))] at hRound
    have hNorm : (inner ℂ (η i p) (η i p)).re = ‖η i p‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (η i p)
    rw [Complex.add_re, hNorm] at hRound
    change S4StereographicMetric.roundInner p (L J p (X i p)) (X i p) =
      (inner ℂ (D (η i) p (X i p) - D σ p (L (X i) p (X i p))) (σ p)).re + ‖η i p‖ ^ 2
    have hSub : inner ℂ (D (η i) p (X i p) - D σ p (L (X i) p (X i p))) (σ p) =
        inner ℂ (D (η i) p (X i p)) (σ p) - inner ℂ (D σ p (L (X i) p (X i p))) (σ p) := by
      simpa only [sub_eq_add_neg] using
        (inner_sub_left (𝕜 := ℂ) (D (η i) p (X i p)) (D σ p (L (X i) p (X i p))) (σ p))
    rw [hSub, Complex.sub_re]
    linarith

  refine ⟨hSmooth, hDual, ?_⟩
  intro p
  have hTrace : S4RoundWeightedDivergence.roundDivergence J p =
      ∑ i : Fin 5, S4StereographicMetric.roundInner p (L J p (X i p)) (X i p) :=
    (S4RoundWeightedDivergence.roundDivergence_exact J).1 p
  change S4RoundWeightedDivergence.roundDivergence J p =
    (inner ℂ (∑ i : Fin 5, second i p) (σ p)).re + ∑ i : Fin 5, ‖η i p‖ ^ 2
  simp only [hTrace, hDiagonal, Finset.sum_add_distrib]
  exact congrArg (fun r : ℝ => r + ∑ i : Fin 5, ‖η i p‖ ^ 2)
    (realInner_sum_left (F := TwistedPlus E p) (fun i => second i p) (σ p)).symm

run_cmd recordBoundary "WHOLE_ENERGY_FLUX_IDENTITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedPlusEnergyFlux
