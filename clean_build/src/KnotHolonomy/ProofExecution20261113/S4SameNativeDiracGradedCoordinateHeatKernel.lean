import KnotHolonomy.ProofExecution20261113.S4SameNativeDiracContinuousSpectralHeatKernel
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.L2Space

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

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeDiracGradedCoordinateHeatKernel
universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B612:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_129db5efa0c8_B612_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B612" then
    IO.FS.withFile "B612_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Half (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Joined (n : ℕ) := EuclideanSpace ℂ (Fin (n + n))

private def coordinateGrade (n : ℕ)
    (Xi : WithLp 2 (Half n × Half n) ≃ₗᵢ[ℂ] Joined n) : Joined n ≃ₗᵢ[ℂ] Joined n :=
  (Xi.symm.trans (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℂ (Half n))
    (LinearIsometryEquiv.neg ℂ))).trans Xi

private theorem coordinateGrade_apply (n : ℕ)
    (Xi : WithLp 2 (Half n × Half n) ≃ₗᵢ[ℂ] Joined n) (a b : Half n) :
    coordinateGrade n Xi (Xi (WithLp.toLp 2 (a, b))) = Xi (WithLp.toLp 2 (a, -b)) := by
  simp only [coordinateGrade, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] <;> rfl

private theorem exists_pair_coordinates (n : ℕ)
    (Xi : WithLp 2 (Half n × Half n) ≃ₗᵢ[ℂ] Joined n) (z : Joined n) :
    ∃ a b : Half n, z = Xi (WithLp.toLp 2 (a, b)) := by
  refine ⟨(WithLp.ofLp (Xi.symm z)).1, (WithLp.ofLp (Xi.symm z)).2, ?_⟩
  exact (Xi.apply_symm_apply z).symm

private theorem coordinateGrade_involutive (n : ℕ)
    (Xi : WithLp 2 (Half n × Half n) ≃ₗᵢ[ℂ] Joined n) (z : Joined n) :
    coordinateGrade n Xi (coordinateGrade n Xi z) = z := by
  obtain ⟨a, b, rfl⟩ := exists_pair_coordinates n Xi z
  rw [coordinateGrade_apply, coordinateGrade_apply, neg_neg]

private theorem coordinateGrade_commutes (n : ℕ)
    (Xi : WithLp 2 (Half n × Half n) ≃ₗᵢ[ℂ] Joined n)
    (P : Joined n →L[ℂ] Joined n) (PP PM : Half n →L[ℂ] Half n)
    (hBlock : ∀ a b : Half n,
      P (Xi (WithLp.toLp 2 (a, b))) = Xi (WithLp.toLp 2 (PP a, PM b))) (z : Joined n) :
    coordinateGrade n Xi (P z) = P (coordinateGrade n Xi z) := by
  obtain ⟨a, b, rfl⟩ := exists_pair_coordinates n Xi z
  rw [hBlock a b, coordinateGrade_apply n Xi (PP a) (PM b), coordinateGrade_apply n Xi a b,
    hBlock a (-b), (PM.map_neg b)]

private theorem coordinateGrade_readout {B : Type*} [MeasurableSpace B] (μ : Measure B)
    {SP SM : Type*} [NormedAddCommGroup SP] [NormedAddCommGroup SM]
    [NormedSpace ℂ SP] [NormedSpace ℂ SM]
    (n : ℕ) (Xi : WithLp 2 (Half n × Half n) ≃ₗᵢ[ℂ] Joined n)
    (LP : SP →ₗᵢ[ℂ] Lp (Half n) 2 μ) (LM : SM →ₗᵢ[ℂ] Lp (Half n) 2 μ)
    (J : WithLp 2 (SP × SM) →ₗᵢ[ℂ] Lp (Joined n) 2 μ)
    (Γ : WithLp 2 (SP × SM) ≃ₗᵢ[ℂ] WithLp 2 (SP × SM))
    (hΓ : ∀ z, WithLp.ofLp (Γ z) = ((WithLp.ofLp z).1, -(WithLp.ofLp z).2))
    (hRead : ∀ z : WithLp 2 (SP × SM), (fun p : B => J z p) =ᵐ[μ]
      fun p : B => Xi (WithLp.toLp 2 (LP (WithLp.ofLp z).1 p, LM (WithLp.ofLp z).2 p)))
    (z : WithLp 2 (SP × SM)) :
    (fun p : B => J (Γ z) p) =ᵐ[μ] fun p : B => coordinateGrade n Xi (J z p) := by
  filter_upwards [hRead (Γ z), hRead z, Lp.coeFn_neg (LM (WithLp.ofLp z).2)] with p hLeft hRight hp
  have hNeg : (-(LM (WithLp.ofLp z).2) : Lp (Half n) 2 μ) p =
      -(LM (WithLp.ofLp z).2 p) := hp
  calc
    J (Γ z) p =
        Xi (WithLp.toLp 2 (LP (WithLp.ofLp (Γ z)).1 p, LM (WithLp.ofLp (Γ z)).2 p)) := hLeft
    _ = Xi (WithLp.toLp 2 (LP (WithLp.ofLp z).1 p, -(LM (WithLp.ofLp z).2 p))) := by
      rw [hΓ z]
      change Xi (WithLp.toLp 2 (LP (WithLp.ofLp z).1 p, LM (-(WithLp.ofLp z).2) p)) = _
      rw [LM.map_neg, hNeg]
    _ = coordinateGrade n Xi (J z p) := by rw [hRight, coordinateGrade_apply]

run_cmd recordBoundary "FINITE_GRADE_AND_L2_NEGATION_READY"

theorem same_native_dirac_heat_kernel_has_literal_coordinate_grading :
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
 := by
  intro S4 E A
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian ν VP VM RP RM sP sM SP SM qp qm WeakP WeakM MaxP MaxM gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H TP TM D hMaxP hMaxM hSplit hNormP hNormM hInnerP hInnerM hComplete
  letI : CompleteSpace H := hComplete
  intro ι iCountable b ev Ccount HT Γ hΓ hGraph hCcount hCount hHeatCoeff
  letI : Countable ι := iCountable
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  letI : IsFiniteMeasure ν := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  classical
  run_tac do liftM (recordBoundary "ORIGINAL_NATIVE_GRADED_INPUTS_READY")
  have hOriginal :=
    S4SameNativeDiracContinuousSpectralHeatKernel.same_native_dirac_heat_has_continuous_pointwise_range_kernel
      E A hA hC hHermitian gSP gSM iSP iSM TP TM D hMaxP hMaxM hSplit
      hNormP hNormM hInnerP hInnerM hComplete ι b ev Ccount HT hGraph hCcount hCount hHeatCoeff
  run_tac do liftM (recordBoundary "ACTUAL_B606_SAME_HEAT_WITNESS_READY")
  obtain ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P, hCoordinates⟩ :=
    hOriginal
  obtain ⟨hJP, hJM, hPP, hPM, hIP, hIM, hSmoothJP, hSmoothJM,
      hEncP, hEncM, hBlock, hSelf, hIdem, hFixed, hLP, hLM, hXiP, hXiM,
      hJ, hJRaw, hAddP, hScalarP, hAddM, hScalarM, hBasisHeat⟩ := hCoordinates
  obtain ⟨σP, σM, C₀, m, hC₀, hσP, hσM, hSmooth, hContinuous, hAE, hSize, hBasisFixed,
      hMajorant, hKernelContinuous, hRange, hIntegral⟩ := hBasisHeat
  run_tac do liftM (recordBoundary "ACTUAL_B606_COORDINATE_AND_KERNEL_FIELDS_READY")
  have hGradeRead := coordinateGrade_readout ν n Xi LP LM J Γ hΓ hJ
  exact ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P,
    hJP, hJM, hPP, hPM, hIP, hIM, hSmoothJP, hSmoothJM, hEncP, hEncM, hBlock, hSelf,
    hIdem, hFixed, hLP, hLM, hXiP, hXiM, hJ, hJRaw, hAddP, hScalarP, hAddM, hScalarM,
    σP, σM, C₀, m, hC₀, hσP, hσM, hSmooth, hContinuous, hAE, hSize, hBasisFixed,
    hMajorant, hKernelContinuous, hRange, hIntegral, coordinateGrade n Xi,
    coordinateGrade_apply n Xi, coordinateGrade_involutive n Xi,
    fun p => coordinateGrade_commutes n Xi (P p) (PP p) (PM p) (hBlock p),
    hGradeRead⟩

run_cmd recordBoundary "SAME_NATIVE_HEAT_AND_LITERAL_GRADING_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeDiracGradedCoordinateHeatKernel
