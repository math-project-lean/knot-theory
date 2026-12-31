import KnotHolonomy.ProofExecution20261113.S4SameNativeDiracGradedCoordinateHeatKernel
import KnotHolonomy.ProofExecution20261113.S4SameNativeCyclicDiracActionWithHeatReadout

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory KnotHolonomy.ProofExecution20261113.S4RoundVolume _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 70000
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameGradedNativeHeatHasItsActualRotatingGenerator
universe u v

set_option linter.unusedVariables false in
def ExpectedWholeB2450 : Prop :=
  let S4 := S4StereographicMetric.S4;
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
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
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  ∀ (order : ℕ), 0 < order →
  let θ : ℝ := 2 * Real.pi / (order : ℝ);
  let Rotate := RoundS4CyclicGeometry.sphereRotate θ;
  let RotateInv := RoundS4CyclicGeometry.sphereRotate (-θ);
  let SmoothFund := fun t : (p : S4) → E.Fiber p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (t p));
  ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Rotate p))
    (liftPlus : (p : S4) → TwistedPlus E p ≃ₗᵢ[ℂ] TwistedPlus E (Rotate p))
    (liftMinus : (p : S4) → TwistedMinus E p ≃ₗᵢ[ℂ] TwistedMinus E (Rotate p)),
    let F0 := ASDSectors.SU2Model;
    let TPᵣ := fun z : Bundle.TotalSpace TensorModel (TwistedPlus E) =>
      Bundle.TotalSpace.mk' TensorModel (Rotate z.proj) (liftPlus z.proj z.snd);
    let TMᵣ := fun z : Bundle.TotalSpace TensorModel (TwistedMinus E) =>
      Bundle.TotalSpace.mk' TensorModel (Rotate z.proj) (liftMinus z.proj z.snd);
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,F0)) ((𝓡 4).prod 𝓘(ℝ,F0)) ∞
      (fun z : Bundle.TotalSpace F0 E.Fiber => Bundle.TotalSpace.mk' F0 (Rotate z.proj) (d z.proj z.snd)) →
    (∀ s : (p : S4) → E.Fiber p, SmoothFund s →
      ∃ t : (p : S4) → E.Fiber p, SmoothFund t ∧
        (∀ p, t (Rotate p) = d p (s p)) ∧
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A t (Rotate p) (mfderiv (𝓡 4) (𝓡 4) Rotate p v) = d p (A s p v)) →
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      liftPlus p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      liftMinus p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ z, TPᵣ^[order] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
    (∀ z, TMᵣ^[order] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
    TPᵣ^[2 * order] = id → TMᵣ^[2 * order] = id →
  let ν := S4RoundVolume.roundVolume;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  let RP := RoundL2Raw VP;
  let RM := RoundL2Raw VM;
  let sP := roundL2SectionSetoid VP;
  let sM := roundL2SectionSetoid VM;
  let SP := Quotient sP;
  let SM := Quotient sM;
  let qp := Quotient.mk sP;
  let qm := Quotient.mk sM;
  let WeakP := fun (s : RP) (t : RM) =>
    ∀ η : (y : S4) → VM y,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (η y)) →
      Integrable (fun y : S4 => inner ℂ (η y) (t.1 y)) ν ∧
      Integrable (fun y : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η y) (s.1 y)) ν ∧
      (∫ y : S4, inner ℂ (η y) (t.1 y) ∂ν) =
        ∫ y : S4, inner ℂ (S4TwistedDirac.diracMinus E A η y) (s.1 y) ∂ν;
  let WeakM := fun (s : RM) (t : RP) =>
    ∀ η : (y : S4) → VP y,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (η y)) →
      Integrable (fun y : S4 => inner ℂ (η y) (t.1 y)) ν ∧
      Integrable (fun y : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η y) (s.1 y)) ν ∧
      (∫ y : S4, inner ℂ (η y) (t.1 y) ∂ν) =
        ∫ y : S4, inner ℂ (S4TwistedDirac.diracPlus E A η y) (s.1 y) ∂ν;
  let MaxP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM), x = (qp s,qm t) ∧ WeakP s t};
  let MaxM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP), x = (qm s,qp t) ∧ WeakM s t};
  ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
      letI : InnerProductSpace ℂ SP := iSP;
      letI : InnerProductSpace ℂ SM := iSM;
      let H := WithLp 2 (SP × SM);
      ∀ (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP) (D : H →ₗ.[ℂ] H),
        MaxP = (TP.graph : Set (SP × SM)) →
        MaxM = (TM.graph : Set (SM × SP)) →
        (∀ x y : H, (x,y) ∈ D.graph ↔
          ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
          ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) →
        (∀ s : RP, ‖qp s‖ ^ 2 = ∫ y : S4, ‖s.1 y‖ ^ 2 ∂ν) →
        (∀ t : RM, ‖qm t‖ ^ 2 = ∫ y : S4, ‖t.1 y‖ ^ 2 ∂ν) →
        (∀ s t : RP, inner ℂ (qp s) (qp t) = ∫ y : S4, inner ℂ (s.1 y) (t.1 y) ∂ν) →
        (∀ s t : RM, inner ℂ (qm s) (qm t) = ∫ y : S4, inner ℂ (s.1 y) (t.1 y) ∂ν) →
        let coreP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
          (∀ᵐ p ∂ν, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qp s,qm t)};
        let coreM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
          (∀ᵐ p ∂ν, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qm s,qp t)};
        let core : Set (H × H) := {z |
          ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ coreP ∧
          ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ coreM};
        closure core = (D.graph : Set (H × H)) →
        ∀ (hComplete : CompleteSpace H),
          letI : CompleteSpace H := hComplete;
          ∀ (ι : Type v) [Countable ι] (b : HilbertBasis ι ℂ H) (ev : ι → ℝ)
            (Ccount : ℝ) (HT : NNReal → H →L[ℂ] H) (Γ : H ≃ₗᵢ[ℂ] H),
            (∀ z : H, WithLp.ofLp (Γ z) = ((WithLp.ofLp z).1, -(WithLp.ofLp z).2)) →
            (∀ j, (b j,(ev j : ℂ) • b j) ∈ D.graph) →
            0 ≤ Ccount →
            (∀ Λ : ℝ, 0 ≤ Λ →
              let band : Set ι := {j | |ev j| ≤ Λ};
              band.Finite ∧ (band.ncard : ℝ) ≤ Ccount * (1 + Λ) ^ 4) →
            (∀ (t : NNReal) (f : H) (j : ι),
              b.repr (HT t f) j = (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr f j) →
            ∃ n : ℕ,
              let C := EuclideanSpace ℂ (Fin n);
              let F := EuclideanSpace ℂ (Fin (n+n));
              ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
                (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
                (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
                (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
                (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
                let QP := roundL2FieldOperator n PP cP bP;
                let QM := roundL2FieldOperator n PM cM bM;
                let UP := LinearMap.range QP.toLinearMap;
                let UM := LinearMap.range QM.toLinearMap;
                ∃ (eP : SP ≃ UP) (eM : SM ≃ UM),
                  let encP : SP → Lp C 2 ν := fun s => (eP s).1;
                  let encM : SM → Lp C 2 ν := fun s => (eM s).1;
                  ∃ (LP : SP →ₗᵢ[ℂ] Lp C 2 ν) (LM : SM →ₗᵢ[ℂ] Lp C 2 ν)
                    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] Lp F 2 ν)
                    (P : S4 → F →L[ℂ] F),
                    (∀ p (z : VP p), JP p (IP p z) = z) ∧
                    (∀ p (z : VM p), JM p (IM p z) = z) ∧
                    (∀ p y, PP p y = IP p (JP p y)) ∧
                    (∀ p y, PM p y = IM p (JM p y)) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                      (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                      (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) ∧
                    (∀ s : RP, (fun p : S4 => encP (qp s) p) =ᵐ[ν] fun p : S4 => IP p (s.1 p)) ∧
                    (∀ s : RM, (fun p : S4 => encM (qm s) p) =ᵐ[ν] fun p : S4 => IM p (s.1 p)) ∧
                    (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z))) ∧
                    (∀ p (y z : F), inner ℂ (P p y) z = inner ℂ y (P p z)) ∧
                    (∀ p (y : F), P p (P p y) = P p y) ∧
                    (∀ p (s : VP p) (t : VM p),
                      P p (Xi (WithLp.toLp 2 (IP p s,IM p t))) = Xi (WithLp.toLp 2 (IP p s,IM p t))) ∧
                    (∀ x, LP x = encP x) ∧ (∀ x, LM x = encM x) ∧
                    (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.castAdd n i) = x i) ∧
                    (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.natAdd n i) = y i) ∧
                    (∀ x : H, (fun p : S4 => J x p) =ᵐ[ν]
                      fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p, LM (WithLp.ofLp x).2 p))) ∧
                    (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qp s, qm t) : H) p) =ᵐ[ν]
                      fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) ∧
                    (∀ s t : RP, ∃ r : RP, qp r = qp s + qp t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                    (∀ (a : ℂ) (s : RP), ∃ r : RP, qp r = a • qp s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                    (∀ s t : RM, ∃ r : RM, qm r = qm s + qm t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                    (∀ (a : ℂ) (s : RM), ∃ r : RM, qm r = a • qm s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                    (∃ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM)
                      (U : H ≃ₗᵢ[ℂ] H) (T : S4 → F →L[ℂ] F),
                      (∀ s : RP, ∃ t : RP, UP (qp s) = qp t ∧ ∀ p, t.1 (Rotate p) = liftPlus p (s.1 p)) ∧
                      (∀ s : RP, ∃ t : RP, UP.symm (qp s) = qp t ∧ ∀ p, t.1 p = (liftPlus p).symm (s.1 (Rotate p))) ∧
                      (∀ s : RM, ∃ t : RM, UM (qm s) = qm t ∧ ∀ p, t.1 (Rotate p) = liftMinus p (s.1 p)) ∧
                      (∀ s : RM, ∃ t : RM, UM.symm (qm s) = qm t ∧ ∀ p, t.1 p = (liftMinus p).symm (s.1 (Rotate p))) ∧
                      (∀ x : H, WithLp.ofLp (U x) = (UP (WithLp.ofLp x).1, UM (WithLp.ofLp x).2)) ∧
                      (∀ x : H, U (Γ x) = Γ (U x)) ∧
                      (∀ x : H, (fun z : H => U z)^[order] x = -x) ∧
                      (fun z : H => U z)^[2 * order] = id ∧
                      (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) ∧
                      (∀ x y : H, (x,y) ∈ D.graph ↔ (U x,U y) ∈ D.graph) ∧
                      Continuous Rotate ∧ Continuous RotateInv ∧
                      (∀ p, RotateInv (Rotate p) = p) ∧ MeasurePreserving Rotate ν ν ∧ Continuous T ∧
                      (∀ (p : S4) (y z : C),
                        T (Rotate p) (Xi (WithLp.toLp 2 (y,z))) =
                          Xi (WithLp.toLp 2
                            (IP (Rotate p) (liftPlus p (JP p y)), IM (Rotate p) (liftMinus p (JM p z))))) ∧
                      (∀ f : H, (fun p : S4 => J (U f) p) =ᵐ[ν]
                        fun p : S4 => T p (J f (RotateInv p)))) ∧
                    ∃ (σP : ι → (y : S4) → VP y) (σM : ι → (y : S4) → VM y)
                      (C₀ : ℝ) (m : ℕ),
                      let e : ι → S4 → F := fun j y =>
                        Xi (WithLp.toLp 2 (IP y (σP j y),IM y (σM j y)));
                      let w := fun (t : ℝ) (j : ι) => Real.exp (-t * (ev j) ^ 2);
                      let k := fun (t : ℝ) (x y : S4) (j : ι) =>
                        ((w t j : ℂ)) • (innerSL ℂ (e j y)).smulRight (e j x);
                      let K := fun (t : ℝ) (x y : S4) => ∑' j, k t x y j;
                      letI : BorelSpace S4 := S4RoundVolume.borelSpace;
                      letI : IsFiniteMeasure ν := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
                      0 ≤ C₀ ∧
                      (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σP j y))) ∧
                      (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σM j y))) ∧
                      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (e j)) ∧
                      (∀ j, Continuous (e j)) ∧
                      (∀ j, (fun y : S4 => J (b j) y) =ᵐ[ν] e j) ∧
                      (∀ j y, ‖e j y‖ ≤ C₀ * (1 + |ev j|) ^ m) ∧
                      (∀ j y, P y (e j y) = e j y) ∧
                      (∀ τ : ℝ, 0 < τ →
                        Summable (fun j : ι => C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                        ∀ (t : ℝ) (x y : S4), τ ≤ t →
                          (∀ j, ‖k t x y j‖ ≤ C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                          Summable (k t x y) ∧
                          ‖K t x y‖ ≤ ∑' j, C₀ ^ 2 * (1 + |ev j|) ^ (2 * m) * w τ j) ∧
                      ContinuousOn (fun z : ℝ × (S4 × S4) => K z.1 z.2.1 z.2.2)
                        {z : ℝ × (S4 × S4) | 0 < z.1} ∧
                      (∀ (t : ℝ), 0 < t → ∀ (x y : S4),
                        (P x).comp ((K t x y).comp (P y)) = K t x y) ∧
                      (∀ (t : ℝ), 0 < t → ∀ f : H,
                        ∃ U : ContinuousMap S4 F,
                          (∀ x : S4,
                            Integrable (fun y : S4 => K t x y (J f y)) ν ∧
                            U x = (∫ y : S4, K t x y (J f y) ∂ν) ∧
                            U x = ∑' j, (((w t j : ℂ)) * inner ℂ (b j) f) • e j x) ∧
                          ContinuousMap.toLp 2 ν ℂ U = J (HT t.toNNReal f)) ∧
                      ∃ G : F ≃ₗᵢ[ℂ] F,
                        (∀ (a b : C), G (Xi (WithLp.toLp 2 (a,b))) = Xi (WithLp.toLp 2 (a,-b))) ∧
                        (∀ z : F, G (G z) = z) ∧
                        (∀ (p : S4) (z : F), G (P p z) = P p (G z)) ∧
                        (∀ z : H, (fun p : S4 => J (Γ z) p) =ᵐ[ν] fun p : S4 => G (J z p))

/-- The original graded heat coordinates carry their geometric rotating generator on the same Dirac graph. -/
theorem the_same_graded_native_heat_has_its_actual_rotating_generator : ExpectedWholeB2450.{u,v} := by
  let S4 := S4StereographicMetric.S4
  intro E A
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeibniz hHermitian order hOrder θ Rotate RotateInv SmoothFund d liftPlus liftMinus
    F0 TPᵣ TMᵣ hTotal hCovariance hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
    ν VP VM RP RM sP sM SP SM qp qm WeakP WeakM MaxP MaxM gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H TP TM D hMaxP hMaxM hSplit hNormP hNormM hInnerP hInnerM coreP coreM core hClosed hComplete
  letI : CompleteSpace H := hComplete
  intro ι hCountable b ev Ccount HT Γ hΓ hEigen hCountNonneg hCounting hHeatCoeff
  letI : Countable ι := hCountable
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  letI : IsFiniteMeasure ν := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hGradedHeat :=
    S4SameNativeDiracGradedCoordinateHeatKernel.same_native_dirac_heat_kernel_has_literal_coordinate_grading.{u,v}
      E A hA hLeibniz hHermitian gSP gSM iSP iSM TP TM D hMaxP hMaxM hSplit
      hNormP hNormM hInnerP hInnerM hComplete ι b ev Ccount HT Γ hΓ hEigen hCountNonneg hCounting hHeatCoeff
  obtain ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P, hCoordinates⟩ :=
    hGradedHeat
  obtain ⟨hJP, hJM, hPP, hPM, hIP, hIM, hSmoothJP, hSmoothJM,
    hEncP, hEncM, hBlock, hSelf, hIdem, hFixed, hLP, hLM, hXiP, hXiM, hJ, hJRaw,
    hAddP, hScalarP, hAddM, hScalarM, hHeatGrade⟩ := hCoordinates
  let C := EuclideanSpace ℂ (Fin n)
  let encP : SP → Lp C 2 ν := fun s => (eP s).1
  let encM : SM → Lp C 2 ν := fun s => (eM s).1
  have hRotation :=
    S4SameNativeCyclicDiracActionWithHeatReadout.the_same_native_geometric_cyclic_action_preserves_the_dirac_graph_and_has_the_original_heat_readout.{u}
      E A θ d liftPlus liftMinus hLeibniz hTotal hCovariance hPurePlus hPureMinus
      gSP gSM iSP iSM n IP IM JP JM Xi J encP encM hEncP hEncM
      hInnerP hInnerM hNormP hNormM hJP hJM hIP.continuous hIM.continuous
      hSmoothJP.continuous hSmoothJM.continuous hJRaw
      order hOrder hHalfPlus hHalfMinus hFullPlus hFullMinus Γ D hΓ hClosed
  obtain ⟨_, _, UP, UM, hForwardP, hBackwardP, hForwardM, hBackwardM, U, hU, hUGrade, hUHalf, hUFull,
    hCore, hGraph, T, hRotate, hRotateInv, hInverse, hMeasure, hT, hTValues, hReadout⟩ := hRotation
  exact ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P,
    hJP, hJM, hPP, hPM, hIP, hIM, hSmoothJP, hSmoothJM, hEncP, hEncM, hBlock, hSelf, hIdem,
    hFixed, hLP, hLM, hXiP, hXiM, hJ, hJRaw, hAddP, hScalarP, hAddM, hScalarM,
    ⟨UP, UM, U, T, hForwardP, hBackwardP, hForwardM, hBackwardM, hU, hUGrade,
      hUHalf, hUFull, hCore, hGraph, hRotate, hRotateInv, hInverse, hMeasure, hT, hTValues, hReadout⟩,
    hHeatGrade⟩

end KnotHolonomy.ProofExecution20261113.S4SameGradedNativeHeatHasItsActualRotatingGenerator
