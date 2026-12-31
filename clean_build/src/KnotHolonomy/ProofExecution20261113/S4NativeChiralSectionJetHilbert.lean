import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Hilbert
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetHilbert
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume

noncomputable section

open Set Bundle Manifold Module Function MeasureTheory Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4RoundL2Projection S4NativeRoundL2Quotient S4NativeMeasuredJetQuotient S4NativeRoundL2Hilbert
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal Topology Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeChiralSectionJetHilbert

universe u

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev μ := S4RoundVolume.roundVolume

private abbrev Blocks (n : ℕ) := PiLp 2 (fun _ : Fin 5 => Coordinates n)
private abbrev nativeDirection (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev radialCoefficient (p : S4) (i : Fin 5) :=
  inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ))
private abbrev fieldRange (n : ℕ) (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P) (hNorm : ∀ p y, ‖P p y‖ ≤ ‖y‖) :=
  LinearMap.range (roundL2FieldOperator n P hP hNorm).toLinearMap

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B247:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_beb0d8d1bac4_B247_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B247" then
    IO.FS.withFile "B247_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

set_option linter.style.haveILetI false in
private theorem attach_jet_to_original_sections
    {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
    [VectorBundle ℝ TensorModel V]
    [∀ p, InnerProductSpace ℂ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
    (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (J : (p : S4) → Coordinates n →ₗ[ℂ] V p)
    (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P)
    (hPn : ∀ (p : S4) (y : Coordinates n), ‖P p y‖ ≤ ‖y‖)
    (es : Quotient (roundL2SectionSetoid V) ≃
      LinearMap.range (roundL2FieldOperator n P hP hPn).toLinearMap)
    (hI : Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (hJ : Continuous (fun y : S4 × Coordinates n =>
      Bundle.TotalSpace.mk' TensorModel (E := V) y.1 (J y.1 y.2)))
    (hLeft : ∀ (p : S4) (z : V p), J p (I p z) = z)
    (hPValue : ∀ (p : S4) (y : Coordinates n), P p y = I p (J p y))
    (hSectionForward : ∀ s : RoundL2Raw V,
      (fun p : S4 => (es (Quotient.mk (roundL2SectionSetoid V) s)).1 p) =ᵐ[μ]
        (fun p : S4 => I p (s.1 p)))
    (hSectionInverse : ∀ f : LinearMap.range (roundL2FieldOperator n P hP hPn).toLinearMap,
      ∃ s : RoundL2Raw V, es.symm f = Quotient.mk (roundL2SectionSetoid V) s ∧
        ∀ p : S4, s.1 p = J p (f.1 p)) :

    ∃ (e : (Blocks n) ≃ₗᵢ[ℂ] (Coordinates (5 * n)))
      (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] (TangentSpace (𝓡 4) p →L[ℝ] V p))
      (K : S4 → (Coordinates (5 * n)) →L[ℂ] (Coordinates (5 * n))),
      (∀ (y : (Blocks n)) (i : Fin 5) (j : Fin n), e y (finProdFinEquiv (i, j)) = y i j) ∧
      (∀ (p : S4) (y : Fin 5 → V p) (v : TangentSpace (𝓡 4) p),
        D p y v = ∑ i : Fin 5, S4StereographicMetric.roundInner p (nativeDirection p i) v • y i) ∧
      ∃ (hK : Continuous K) (hKn : ∀ p (y : (Coordinates (5 * n))), ‖K p y‖ ≤ ‖y‖),
        (∀ p (y : (Blocks n)) (i : Fin 5), e.symm (K p (e y)) i =
          P p (y i - (radialCoefficient p i : ℂ) • (∑ j : Fin 5, (radialCoefficient p j : ℂ) • y j))) ∧

        IsClosed ((fieldRange (5 * n) K hK hKn) : Set (Lp (Coordinates (5 * n)) 2 S4RoundVolume.roundVolume)) ∧
        (∀ f : Lp (Coordinates (5 * n)) 2 S4RoundVolume.roundVolume, f ∈ (fieldRange (5 * n) K hK hKn) ↔
          ∀ᵐ p ∂S4RoundVolume.roundVolume,
            (∀ i : Fin 5, P p (e.symm (f p) i) = e.symm (f p) i) ∧
              (∑ i : Fin 5, (radialCoefficient p i : ℂ) • e.symm (f p) i) = 0) ∧
        ∃ E : Quotient (roundJetSetoid V TensorModel) ≃ (fieldRange (5 * n) K hK hKn),
          (∀ s : RoundJetRaw V TensorModel,
            (fun p : S4 => (E (Quotient.mk (roundJetSetoid V TensorModel) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
              (fun p : S4 => e ((WithLp.toLp 2 (fun i : Fin 5 => I p (s.1 p (nativeDirection p i)))) : (Blocks n)))) ∧
          (∀ f : (fieldRange (5 * n) K hK hKn), ∃ s : RoundJetRaw V TensorModel,
            E.symm f = Quotient.mk (roundJetSetoid V TensorModel) s ∧
              ∀ p : S4, s.1 p = D p (fun i : Fin 5 => J p (e.symm (f.1 p) i))) ∧
          (∀ s t : RoundJetRaw V TensorModel,
            inner ℂ (E (Quotient.mk (roundJetSetoid V TensorModel) s)).1
              (E (Quotient.mk (roundJetSetoid V TensorModel) t)).1 =
            ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (nativeDirection p i)) (t.1 p (nativeDirection p i))
              ∂S4RoundVolume.roundVolume) ∧
          (∀ s : RoundJetRaw V TensorModel,
            ‖(E (Quotient.mk (roundJetSetoid V TensorModel) s)).1‖ ^ 2 =
            ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (nativeDirection p i)‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
          (let QJet := Quotient (roundJetSetoid V TensorModel);
           letI := E.normedAddCommGroup;
           letI : TopologicalSpace QJet :=
             (E.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
           letI := S4NativeRoundL2Hilbert.quotientInnerProductSpace E;
           CompleteSpace QJet ∧
           (∃ r : RoundJetRaw V TensorModel,
             Quotient.mk (roundJetSetoid V TensorModel) r = (0 : QJet) ∧
             ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = 0) ∧
           (∀ s t : RoundJetRaw V TensorModel,
             ∃ r : RoundJetRaw V TensorModel,
               Quotient.mk (roundJetSetoid V TensorModel) r =
                 Quotient.mk (roundJetSetoid V TensorModel) s + Quotient.mk (roundJetSetoid V TensorModel) t ∧
               ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = s.1 p v + t.1 p v) ∧
           (∀ (a : ℂ) (s : RoundJetRaw V TensorModel),
             ∃ r : RoundJetRaw V TensorModel,
               Quotient.mk (roundJetSetoid V TensorModel) r = a • Quotient.mk (roundJetSetoid V TensorModel) s ∧
               ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = a • s.1 p v) ∧
           (∀ s t : RoundJetRaw V TensorModel,
             inner ℂ (Quotient.mk (roundJetSetoid V TensorModel) s) (Quotient.mk (roundJetSetoid V TensorModel) t) =
               ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (nativeDirection p i)) (t.1 p (nativeDirection p i)) ∂μ) ∧
           (∀ s : RoundJetRaw V TensorModel,
             ‖(Quotient.mk (roundJetSetoid V TensorModel) s)‖ ^ 2 =
               ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (nativeDirection p i)‖ ^ 2 ∂μ) ∧
           ∃ eval : Fin 5 → QJet →L[ℂ] (fieldRange n P hP hPn),
             (∀ (i : Fin 5) (s : RoundJetRaw V TensorModel),
               (fun p : S4 => (eval i (Quotient.mk (roundJetSetoid V TensorModel) s)).1 p) =ᵐ[μ]
                 (fun p : S4 => I p (s.1 p (nativeDirection p i)))) ∧
             (∀ (i : Fin 5) (f : QJet), ‖eval i f‖ ≤ ‖f‖) ∧
             (∀ f g : QJet, inner ℂ f g = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1) ∧
             (∀ f : QJet, ‖f‖ ^ 2 = ∑ i : Fin 5, ‖eval i f‖ ^ 2) ∧
             (let QSec := Quotient (roundL2SectionSetoid V);
              letI := es.normedAddCommGroup;
              letI : TopologicalSpace QSec :=
                (es.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
              letI := quotientInnerProductSpace es;
              ∃ evalSection : Fin 5 → QJet →L[ℂ] QSec,
                (∀ (i : Fin 5) (q : QJet), es (evalSection i q) = eval i q) ∧
                (∀ (i : Fin 5) (r : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
                  evalSection i (Quotient.mk (roundJetSetoid V TensorModel) r) =
                    Quotient.mk (roundL2SectionSetoid V) s ∧
                  ∀ᵐ p ∂μ, s.1 p = r.1 p (nativeDirection p i)) ∧
                (∀ (i : Fin 5) (q : QJet), ‖evalSection i q‖ ≤ ‖q‖) ∧
                (∀ q r : QJet, inner ℂ q r = ∑ i : Fin 5, inner ℂ (evalSection i q) (evalSection i r)) ∧
                (∀ q : QJet, ‖q‖ ^ 2 = ∑ i : Fin 5, ‖evalSection i q‖ ^ 2))) := by
  have hIdem (p : S4) (y : Coordinates n) : P p (P p y) = P p y := by
    calc
      P p (P p y) = I p (J p (P p y)) := hPValue p (P p y)
      _ = I p (J p y) := by rw [hPValue p y, hLeft]
      _ = P p y := (hPValue p y).symm
  have hNativeJet :=
    S4NativeMeasuredJetHilbert.exists_native_measured_jet_hilbert V TensorModel n I J P
      hI hJ hLeft hPValue hP hPn hIdem
  refine Exists.elim hNativeJet (fun e hDecoderExists => ?_)
  refine Exists.elim hDecoderExists (fun D hProjectorExists => ?_)
  refine Exists.elim hProjectorExists (fun K hFlattening => ?_)
  refine Exists.elim hFlattening.2.2 (fun hK hNormExists => ?_)
  refine Exists.elim hNormExists (fun hKn hProjectorData => ?_)
  refine Exists.elim hProjectorData.2.2.2 (fun ej hJetData => ?_)
  refine ⟨e, D, K, hFlattening.1, hFlattening.2.1, hK, hKn, hProjectorData.1,
    hProjectorData.2.1, hProjectorData.2.2.1, ej, hJetData.1, hJetData.2.1,
    hJetData.2.2.1, hJetData.2.2.2.1, ?_⟩
  let QJet := Quotient (roundJetSetoid V TensorModel)
  letI := ej.normedAddCommGroup
  letI : TopologicalSpace QJet := ej.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI := quotientInnerProductSpace ej
  have hJet := hJetData.2.2.2.2
  refine Exists.elim hJet.2.2.2.2.2.2 (fun eval hEvalData => ?_)
  have hEval := hEvalData.1
  have hEvalNorm := hEvalData.2.1
  have hEvalInner := hEvalData.2.2.1
  have hEvalEnergy := hEvalData.2.2.2
  refine ⟨hJet.1, hJet.2.1, hJet.2.2.1, hJet.2.2.2.1, hJet.2.2.2.2.1,
    hJet.2.2.2.2.2.1, eval, hEval, hEvalNorm, hEvalInner, hEvalEnergy, ?_⟩
  let QSec := Quotient (roundL2SectionSetoid V)
  let RSec := LinearMap.range (roundL2FieldOperator n P hP hPn).toLinearMap
  letI := es.normedAddCommGroup
  letI : TopologicalSpace QSec := es.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI := quotientInnerProductSpace es
  let eAdd : QSec ≃+ RSec := es.addEquiv
  let eLin : QSec ≃ₗ[ℂ] RSec := eAdd.linearEquiv ℂ
  let eIso : QSec ≃ₗᵢ[ℂ] RSec :=
    { toLinearEquiv := eLin
      norm_map' := fun _ => rfl }
  let evalSection (i : Fin 5) : QJet →L[ℂ] QSec :=
    eIso.symm.toLinearIsometry.toContinuousLinearMap.comp (eval i)
  have hCoupled (i : Fin 5) (q : QJet) : es (evalSection i q) = eval i q := by
    change es (es.symm (eval i q)) = eval i q
    exact es.apply_symm_apply _
  refine ⟨evalSection, hCoupled, ?_, ?_, ?_, ?_⟩
  · intro i r
    let qr : QJet := Quotient.mk (roundJetSetoid V TensorModel) r
    obtain ⟨s, hs, _⟩ := hSectionInverse (eval i qr)
    have hClass : evalSection i qr = Quotient.mk (roundL2SectionSetoid V) s := hs
    refine ⟨s, hClass, ?_⟩
    have hImage : es (Quotient.mk (roundL2SectionSetoid V) s) = eval i qr :=
      (congrArg (fun x : QSec => es x) hClass.symm).trans (hCoupled i qr)
    have hSection := hSectionForward s
    rw [hImage] at hSection
    filter_upwards [hSection, hEval i r] with p hp hq
    exact (I p).injective (hp.symm.trans hq)
  · intro i q
    calc
      ‖evalSection i q‖ = ‖es (evalSection i q)‖ := rfl
      _ = ‖eval i q‖ := congrArg (fun z : RSec => ‖z‖) (hCoupled i q)
      _ ≤ ‖q‖ := hEvalNorm i q
  · intro q r
    calc
      inner ℂ q r = ∑ i : Fin 5, inner ℂ (eval i q).1 (eval i r).1 := hEvalInner q r
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change inner ℂ (eval i q) (eval i r) = inner ℂ (evalSection i q) (evalSection i r)
        rw [quotientInnerProductSpace_value es, hCoupled i q, hCoupled i r]
  · intro q
    calc
      ‖q‖ ^ 2 = ∑ i : Fin 5, ‖eval i q‖ ^ 2 := hEvalEnergy q
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change ‖eval i q‖ ^ 2 = ‖es (evalSection i q)‖ ^ 2
        rw [hCoupled i q]

run_cmd recordBoundary "SAME_SECTION_HILBERT_TRANSPORT_END"


set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem exists_native_chiral_section_jet_hilbert :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∃ n : ℕ,
      let model := EuclideanSpace ℂ (Fin n);
      ∃ (Iplus : (p : S4) → TwistedPlus E p →ₗᵢ[ℂ] model)
        (Jplus : (p : S4) → model →ₗ[ℂ] TwistedPlus E p)
        (Iminus : (p : S4) → TwistedMinus E p →ₗᵢ[ℂ] model)
        (Jminus : (p : S4) → model →ₗ[ℂ] TwistedMinus E p)
        (Pplus Pminus : S4 → model →L[ℂ] model)
        (cPlus : Continuous Pplus)
        (bPlus : ∀ (p : S4) (y : model), ‖Pplus p y‖ ≤ ‖y‖)
        (cMinus : Continuous Pminus)
        (bMinus : ∀ (p : S4) (y : model), ‖Pminus p y‖ ≤ ‖y‖),
        let Qplus := roundL2FieldOperator n Pplus cPlus bPlus;
        let Qminus := roundL2FieldOperator n Pminus cMinus bMinus;
        let Rplus := LinearMap.range Qplus.toLinearMap;
        let Rminus := LinearMap.range Qminus.toLinearMap;
        ∃ (eplus : Quotient (roundL2SectionSetoid (TwistedPlus E)) ≃ Rplus)
          (eminus : Quotient (roundL2SectionSetoid (TwistedMinus E)) ≃ Rminus),
        IsClosed (Rplus : Set (Lp model 2 S4RoundVolume.roundVolume)) ∧
        (∀ (p : S4) (z : TwistedPlus E p), Jplus p (Iplus p z) = z) ∧
        (∀ (p : S4) (y : model), Pplus p y = Iplus p (Jplus p y)) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
          (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => Iplus q.proj q.snd) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jplus y.1 y.2)) ∧
        (∀ s : RoundL2Raw (TwistedPlus E),
          (fun p : S4 => (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
            (fun p : S4 => Iplus p (s.1 p))) ∧
        (∀ f : Rplus, ∃ s : RoundL2Raw (TwistedPlus E),
          eplus.symm f = Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s ∧
          ∀ p : S4, s.1 p = Jplus p (f.1 p)) ∧
        (∀ (s t : RoundL2Raw (TwistedPlus E)),
          inner ℂ (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1
            (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) t)).1 =
              ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
        (∀ s : RoundL2Raw (TwistedPlus E),
          ‖(eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1‖ ^ 2 =
            ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
        IsClosed (Rminus : Set (Lp model 2 S4RoundVolume.roundVolume)) ∧
        (∀ (p : S4) (z : TwistedMinus E p), Jminus p (Iminus p z) = z) ∧
        (∀ (p : S4) (y : model), Pminus p y = Iminus p (Jminus p y)) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
          (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => Iminus q.proj q.snd) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jminus y.1 y.2)) ∧
        (∀ s : RoundL2Raw (TwistedMinus E),
          (fun p : S4 => (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
            (fun p : S4 => Iminus p (s.1 p))) ∧
        (∀ f : Rminus, ∃ s : RoundL2Raw (TwistedMinus E),
          eminus.symm f = Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s ∧
          ∀ p : S4, s.1 p = Jminus p (f.1 p)) ∧
        (∀ (s t : RoundL2Raw (TwistedMinus E)),
          inner ℂ (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1
            (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) t)).1 =
              ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
        (∀ s : RoundL2Raw (TwistedMinus E),
          ‖(eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1‖ ^ 2 =
            ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
        Dense {x : Rplus | ∃ s : RoundL2Raw (TwistedPlus E),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (s.1 p)) ∧
          eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s) = x} ∧
        Dense {x : Rminus | ∃ s : RoundL2Raw (TwistedMinus E),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (s.1 p)) ∧
          eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s) = x} ∧
        (let H := Quotient (roundL2SectionSetoid (TwistedPlus E));
         letI := eplus.normedAddCommGroup;
         letI : TopologicalSpace H := (eplus.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
         letI := quotientInnerProductSpace eplus;
         CompleteSpace H ∧
         (∃ r : RoundL2Raw (TwistedPlus E),
           Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) r = (0 : H) ∧
           ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = 0) ∧
         (∀ s t : RoundL2Raw (TwistedPlus E),
           ∃ r : RoundL2Raw (TwistedPlus E),
             Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) r = Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s + Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) t ∧
             ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = s.1 p + t.1 p) ∧
         (∀ (a : ℂ) (s : RoundL2Raw (TwistedPlus E)),
           ∃ r : RoundL2Raw (TwistedPlus E),
             Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) r = a • Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s ∧
             ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = a • s.1 p) ∧
         (∀ s t : RoundL2Raw (TwistedPlus E),
           inner ℂ (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s) (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) t) =
             ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
         (∀ s : RoundL2Raw (TwistedPlus E),
           ‖(Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
         Dense {x : H | ∃ s : RoundL2Raw (TwistedPlus E),
           ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
             (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (s.1 p)) ∧
           Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s = x}) ∧
        (let H := Quotient (roundL2SectionSetoid (TwistedMinus E));
         letI := eminus.normedAddCommGroup;
         letI : TopologicalSpace H := (eminus.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
         letI := quotientInnerProductSpace eminus;
         CompleteSpace H ∧
         (∃ r : RoundL2Raw (TwistedMinus E),
           Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) r = (0 : H) ∧
           ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = 0) ∧
         (∀ s t : RoundL2Raw (TwistedMinus E),
           ∃ r : RoundL2Raw (TwistedMinus E),
             Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) r = Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s + Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) t ∧
             ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = s.1 p + t.1 p) ∧
         (∀ (a : ℂ) (s : RoundL2Raw (TwistedMinus E)),
           ∃ r : RoundL2Raw (TwistedMinus E),
             Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) r = a • Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s ∧
             ∀ᵐ p ∂S4RoundVolume.roundVolume, r.1 p = a • s.1 p) ∧
         (∀ s t : RoundL2Raw (TwistedMinus E),
           inner ℂ (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s) (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) t) =
             ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
         (∀ s : RoundL2Raw (TwistedMinus E),
           ‖(Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
         Dense {x : H | ∃ s : RoundL2Raw (TwistedMinus E),
           ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
             (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (s.1 p)) ∧
           Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s = x}) ∧
        (let V := TwistedPlus E;
         let F := TensorModel;
         let I := Iplus;
         let J := Jplus;
         let P := Pplus;
         let hP := cPlus;
         let hPn := bPlus;
         let es := eplus;
         let S4 := S4StereographicMetric.S4;
         let H := fun p : S4 => TangentSpace (𝓡 4) p →L[ℝ] V p;
         let M := S4StereographicMetric.E4 →L[ℝ] F;
         let X := fun (p : S4) (i : Fin 5) =>
           S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
         let C := EuclideanSpace ℂ (Fin n);
         let B := PiLp 2 (fun _ : Fin 5 => C);
         let W := EuclideanSpace ℂ (Fin (5 * n));
         let c := fun (p : S4) (i : Fin 5) =>
           inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
         let μ := S4RoundVolume.roundVolume;
         let Qsection := S4RoundL2Projection.roundL2FieldOperator n P hP hPn;
         let Rsection := LinearMap.range Qsection.toLinearMap;
         ∃ (e : B ≃ₗᵢ[ℂ] W)
           (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] H p)
           (K : S4 → W →L[ℂ] W),
           (∀ (y : B) (i : Fin 5) (j : Fin n), e y (finProdFinEquiv (i, j)) = y i j) ∧
           (∀ (p : S4) (y : Fin 5 → V p) (v : TangentSpace (𝓡 4) p),
             D p y v = ∑ i : Fin 5, S4StereographicMetric.roundInner p (X p i) v • y i) ∧
           ∃ (hK : Continuous K) (hKn : ∀ p (y : W), ‖K p y‖ ≤ ‖y‖),
             (∀ p (y : B) (i : Fin 5), e.symm (K p (e y)) i =
               P p (y i - (c p i : ℂ) • (∑ j : Fin 5, (c p j : ℂ) • y j))) ∧
             let Q := S4RoundL2Projection.roundL2FieldOperator (5 * n) K hK hKn;
             let R := LinearMap.range Q.toLinearMap;
             IsClosed (R : Set (Lp W 2 S4RoundVolume.roundVolume)) ∧
             (∀ f : Lp W 2 S4RoundVolume.roundVolume, f ∈ R ↔
               ∀ᵐ p ∂S4RoundVolume.roundVolume,
                 (∀ i : Fin 5, P p (e.symm (f p) i) = e.symm (f p) i) ∧
                   (∑ i : Fin 5, (c p i : ℂ) • e.symm (f p) i) = 0) ∧
             ∃ E : Quotient (roundJetSetoid V F) ≃ R,
               (∀ s : RoundJetRaw V F,
                 (fun p : S4 => (E (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
                   (fun p : S4 => e ((WithLp.toLp 2 (fun i : Fin 5 => I p (s.1 p (X p i)))) : B))) ∧
               (∀ f : R, ∃ s : RoundJetRaw V F,
                 E.symm f = Quotient.mk (roundJetSetoid V F) s ∧
                   ∀ p : S4, s.1 p = D p (fun i : Fin 5 => J p (e.symm (f.1 p) i))) ∧
               (∀ s t : RoundJetRaw V F,
                 inner ℂ (E (Quotient.mk (roundJetSetoid V F) s)).1
                   (E (Quotient.mk (roundJetSetoid V F) t)).1 =
                 ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i))
                   ∂S4RoundVolume.roundVolume) ∧
               (∀ s : RoundJetRaw V F,
                 ‖(E (Quotient.mk (roundJetSetoid V F) s)).1‖ ^ 2 =
                 ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
               (let QJet := Quotient (roundJetSetoid V F);
                letI := E.normedAddCommGroup;
                letI : TopologicalSpace QJet :=
                  (E.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
                letI := S4NativeRoundL2Hilbert.quotientInnerProductSpace E;
                CompleteSpace QJet ∧
                (∃ r : RoundJetRaw V F,
                  Quotient.mk (roundJetSetoid V F) r = (0 : QJet) ∧
                  ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = 0) ∧
                (∀ s t : RoundJetRaw V F,
                  ∃ r : RoundJetRaw V F,
                    Quotient.mk (roundJetSetoid V F) r =
                      Quotient.mk (roundJetSetoid V F) s + Quotient.mk (roundJetSetoid V F) t ∧
                    ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = s.1 p v + t.1 p v) ∧
                (∀ (a : ℂ) (s : RoundJetRaw V F),
                  ∃ r : RoundJetRaw V F,
                    Quotient.mk (roundJetSetoid V F) r = a • Quotient.mk (roundJetSetoid V F) s ∧
                    ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = a • s.1 p v) ∧
                (∀ s t : RoundJetRaw V F,
                  inner ℂ (Quotient.mk (roundJetSetoid V F) s) (Quotient.mk (roundJetSetoid V F) t) =
                    ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ) ∧
                (∀ s : RoundJetRaw V F,
                  ‖(Quotient.mk (roundJetSetoid V F) s)‖ ^ 2 =
                    ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂μ) ∧
                ∃ eval : Fin 5 → QJet →L[ℂ] Rsection,
                  (∀ (i : Fin 5) (s : RoundJetRaw V F),
                    (fun p : S4 => (eval i (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[μ]
                      (fun p : S4 => I p (s.1 p (X p i)))) ∧
                  (∀ (i : Fin 5) (f : QJet), ‖eval i f‖ ≤ ‖f‖) ∧
                  (∀ f g : QJet, inner ℂ f g = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1) ∧
                  (∀ f : QJet, ‖f‖ ^ 2 = ∑ i : Fin 5, ‖eval i f‖ ^ 2) ∧
                  (let QSec := Quotient (roundL2SectionSetoid V);
                   letI := es.normedAddCommGroup;
                   letI : TopologicalSpace QSec :=
                     (es.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
                   letI := quotientInnerProductSpace es;
                   ∃ evalSection : Fin 5 → QJet →L[ℂ] QSec,
                     (∀ (i : Fin 5) (q : QJet), es (evalSection i q) = eval i q) ∧
                     (∀ (i : Fin 5) (r : RoundJetRaw V F), ∃ s : RoundL2Raw V,
                       evalSection i (Quotient.mk (roundJetSetoid V F) r) =
                         Quotient.mk (roundL2SectionSetoid V) s ∧
                       ∀ᵐ p ∂μ, s.1 p = r.1 p (X p i)) ∧
                     (∀ (i : Fin 5) (q : QJet), ‖evalSection i q‖ ≤ ‖q‖) ∧
                     (∀ q r : QJet, inner ℂ q r = ∑ i : Fin 5, inner ℂ (evalSection i q) (evalSection i r)) ∧
                     (∀ q : QJet, ‖q‖ ^ 2 = ∑ i : Fin 5, ‖evalSection i q‖ ^ 2)))) ∧
        (let V := TwistedMinus E;
         let F := TensorModel;
         let I := Iminus;
         let J := Jminus;
         let P := Pminus;
         let hP := cMinus;
         let hPn := bMinus;
         let es := eminus;
         let S4 := S4StereographicMetric.S4;
         let H := fun p : S4 => TangentSpace (𝓡 4) p →L[ℝ] V p;
         let M := S4StereographicMetric.E4 →L[ℝ] F;
         let X := fun (p : S4) (i : Fin 5) =>
           S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
         let C := EuclideanSpace ℂ (Fin n);
         let B := PiLp 2 (fun _ : Fin 5 => C);
         let W := EuclideanSpace ℂ (Fin (5 * n));
         let c := fun (p : S4) (i : Fin 5) =>
           inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
         let μ := S4RoundVolume.roundVolume;
         let Qsection := S4RoundL2Projection.roundL2FieldOperator n P hP hPn;
         let Rsection := LinearMap.range Qsection.toLinearMap;
         ∃ (e : B ≃ₗᵢ[ℂ] W)
           (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] H p)
           (K : S4 → W →L[ℂ] W),
           (∀ (y : B) (i : Fin 5) (j : Fin n), e y (finProdFinEquiv (i, j)) = y i j) ∧
           (∀ (p : S4) (y : Fin 5 → V p) (v : TangentSpace (𝓡 4) p),
             D p y v = ∑ i : Fin 5, S4StereographicMetric.roundInner p (X p i) v • y i) ∧
           ∃ (hK : Continuous K) (hKn : ∀ p (y : W), ‖K p y‖ ≤ ‖y‖),
             (∀ p (y : B) (i : Fin 5), e.symm (K p (e y)) i =
               P p (y i - (c p i : ℂ) • (∑ j : Fin 5, (c p j : ℂ) • y j))) ∧
             let Q := S4RoundL2Projection.roundL2FieldOperator (5 * n) K hK hKn;
             let R := LinearMap.range Q.toLinearMap;
             IsClosed (R : Set (Lp W 2 S4RoundVolume.roundVolume)) ∧
             (∀ f : Lp W 2 S4RoundVolume.roundVolume, f ∈ R ↔
               ∀ᵐ p ∂S4RoundVolume.roundVolume,
                 (∀ i : Fin 5, P p (e.symm (f p) i) = e.symm (f p) i) ∧
                   (∑ i : Fin 5, (c p i : ℂ) • e.symm (f p) i) = 0) ∧
             ∃ E : Quotient (roundJetSetoid V F) ≃ R,
               (∀ s : RoundJetRaw V F,
                 (fun p : S4 => (E (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
                   (fun p : S4 => e ((WithLp.toLp 2 (fun i : Fin 5 => I p (s.1 p (X p i)))) : B))) ∧
               (∀ f : R, ∃ s : RoundJetRaw V F,
                 E.symm f = Quotient.mk (roundJetSetoid V F) s ∧
                   ∀ p : S4, s.1 p = D p (fun i : Fin 5 => J p (e.symm (f.1 p) i))) ∧
               (∀ s t : RoundJetRaw V F,
                 inner ℂ (E (Quotient.mk (roundJetSetoid V F) s)).1
                   (E (Quotient.mk (roundJetSetoid V F) t)).1 =
                 ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i))
                   ∂S4RoundVolume.roundVolume) ∧
               (∀ s : RoundJetRaw V F,
                 ‖(E (Quotient.mk (roundJetSetoid V F) s)).1‖ ^ 2 =
                 ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
               (let QJet := Quotient (roundJetSetoid V F);
                letI := E.normedAddCommGroup;
                letI : TopologicalSpace QJet :=
                  (E.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
                letI := S4NativeRoundL2Hilbert.quotientInnerProductSpace E;
                CompleteSpace QJet ∧
                (∃ r : RoundJetRaw V F,
                  Quotient.mk (roundJetSetoid V F) r = (0 : QJet) ∧
                  ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = 0) ∧
                (∀ s t : RoundJetRaw V F,
                  ∃ r : RoundJetRaw V F,
                    Quotient.mk (roundJetSetoid V F) r =
                      Quotient.mk (roundJetSetoid V F) s + Quotient.mk (roundJetSetoid V F) t ∧
                    ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = s.1 p v + t.1 p v) ∧
                (∀ (a : ℂ) (s : RoundJetRaw V F),
                  ∃ r : RoundJetRaw V F,
                    Quotient.mk (roundJetSetoid V F) r = a • Quotient.mk (roundJetSetoid V F) s ∧
                    ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, r.1 p v = a • s.1 p v) ∧
                (∀ s t : RoundJetRaw V F,
                  inner ℂ (Quotient.mk (roundJetSetoid V F) s) (Quotient.mk (roundJetSetoid V F) t) =
                    ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ) ∧
                (∀ s : RoundJetRaw V F,
                  ‖(Quotient.mk (roundJetSetoid V F) s)‖ ^ 2 =
                    ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂μ) ∧
                ∃ eval : Fin 5 → QJet →L[ℂ] Rsection,
                  (∀ (i : Fin 5) (s : RoundJetRaw V F),
                    (fun p : S4 => (eval i (Quotient.mk (roundJetSetoid V F) s)).1 p) =ᵐ[μ]
                      (fun p : S4 => I p (s.1 p (X p i)))) ∧
                  (∀ (i : Fin 5) (f : QJet), ‖eval i f‖ ≤ ‖f‖) ∧
                  (∀ f g : QJet, inner ℂ f g = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1) ∧
                  (∀ f : QJet, ‖f‖ ^ 2 = ∑ i : Fin 5, ‖eval i f‖ ^ 2) ∧
                  (let QSec := Quotient (roundL2SectionSetoid V);
                   letI := es.normedAddCommGroup;
                   letI : TopologicalSpace QSec :=
                     (es.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
                   letI := quotientInnerProductSpace es;
                   ∃ evalSection : Fin 5 → QJet →L[ℂ] QSec,
                     (∀ (i : Fin 5) (q : QJet), es (evalSection i q) = eval i q) ∧
                     (∀ (i : Fin 5) (r : RoundJetRaw V F), ∃ s : RoundL2Raw V,
                       evalSection i (Quotient.mk (roundJetSetoid V F) r) =
                         Quotient.mk (roundL2SectionSetoid V) s ∧
                       ∀ᵐ p ∂μ, s.1 p = r.1 p (X p i)) ∧
                     (∀ (i : Fin 5) (q : QJet), ‖evalSection i q‖ ≤ ‖q‖) ∧
                     (∀ q r : QJet, inner ℂ q r = ∑ i : Fin 5, inner ℂ (evalSection i q) (evalSection i r)) ∧
                     (∀ q : QJet, ‖q‖ ^ 2 = ∑ i : Fin 5, ‖evalSection i q‖ ^ 2)))) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  have hNative := S4NativeRoundL2Hilbert.exists_native_roundL2_hilbert E
  rcases hNative with ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
    eplus, eminus, hCp, hLp, hVp, hSmIp, hSmJp, hFp, hIp, hInnp, hNp,
    hCm, hLm, hVm, hSmIm, hSmJm, hFm, hIm, hInnm, hNm, hDensePlus, hDenseMinus,
    hHilbertPlus, hHilbertMinus⟩
  refine ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
    eplus, eminus, hCp, hLp, hVp, hSmIp, hSmJp, hFp, hIp, hInnp, hNp,
    hCm, hLm, hVm, hSmIm, hSmJm, hFm, hIm, hInnm, hNm, hDensePlus, hDenseMinus,
    hHilbertPlus, hHilbertMinus, ?_, ?_⟩
  · exact attach_jet_to_original_sections (V := TwistedPlus E)
      n Iplus Jplus Pplus cPlus bPlus eplus hSmIp.continuous hSmJp.continuous hLp hVp hFp hIp
  · exact attach_jet_to_original_sections (V := TwistedMinus E)
      n Iminus Jminus Pminus cMinus bMinus eminus hSmIm.continuous hSmJm.continuous hLm hVm hFm hIm

run_cmd recordBoundary "BOTH_ORIGINAL_CHIRAL_WITNESSES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeChiralSectionJetHilbert

-- The generated contract opens Topology again in a descendant of KnotHolonomy.
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false

