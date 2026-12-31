import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Hilbert
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4TwistedProjectedCovariantIntegrationByParts
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeChiralSectionJetHilbert
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph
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

namespace KnotHolonomy.ProofExecution20261113.S4NativeChiralWeakCovariantDerivative

universe u

private abbrev μ := S4RoundVolume.roundVolume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B249:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_49051929a92b_B249_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B249" then
    IO.FS.withFile "B249_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev T (p : S4) := TangentSpace (𝓡 4) p
private abbrev X (p : S4) (i : Fin 5) : T p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev c (p : S4) (i : Fin 5) : ℝ :=
  inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ))

section Graph
variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
variable [VectorBundle ℝ TensorModel V]

private abbrev SmoothSection (s : (p : S4) → V p) :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (s p))

private abbrev adjointSection
    (Dorig : CovariantDerivative (𝓡 4) TensorModel V)
    (i : Fin 5) (t : (p : S4) → V p) (p : S4) : V p :=
  (4 * c p i) • t p - Dorig t p (X p i)

variable [∀ p, InnerProductSpace ℂ (V p)]

private abbrev OriginalRawWitnesses
    (Dorig : CovariantDerivative (𝓡 4) TensorModel V) : Prop :=
  ∀ (s : (p : S4) → V p), SmoothSection s →
    ∃ (r : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      (∀ p : S4, r.1 p = s p) ∧ (∀ p : S4, j.1 p = Dorig s p)

private abbrev OriginalIntegrationByParts
    (Dorig : CovariantDerivative (𝓡 4) TensorModel V) : Prop :=
  ∀ (i : Fin 5) (s t : (p : S4) → V p), SmoothSection s → SmoothSection t →
    SmoothSection (adjointSection Dorig i t) ∧
      (∫ p : S4, inner ℂ (Dorig s p (X p i)) (t p) ∂μ) =
        ∫ p : S4, inner ℂ (s p) (adjointSection Dorig i t p) ∂μ

set_option linter.style.haveILetI false in
private theorem physical_weak_graph
    {S J : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (es : Quotient (roundL2SectionSetoid V) ≃ S)
    (ej : Quotient (roundJetSetoid V TensorModel) ≃ J)
    (Dorig : CovariantDerivative (𝓡 4) TensorModel V)
    (hRaw : OriginalRawWitnesses Dorig)
    (hIBP : OriginalIntegrationByParts Dorig) :
    let QSec := Quotient (roundL2SectionSetoid V)
    let QJet := Quotient (roundJetSetoid V TensorModel)
    letI := es.normedAddCommGroup
    letI : TopologicalSpace QSec := es.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI := quotientInnerProductSpace es
    letI := ej.normedAddCommGroup
    letI : TopologicalSpace QJet := ej.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI := quotientInnerProductSpace ej
    CompleteSpace QSec → CompleteSpace QJet →
    ∀ (ev : Fin 5 → QJet →L[ℂ] QSec),
    (∀ (s t : RoundL2Raw V),
      inner ℂ (Quotient.mk (roundL2SectionSetoid V) s) (Quotient.mk (roundL2SectionSetoid V) t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
    Dense {x : QSec | ∃ s : RoundL2Raw V,
      SmoothSection s.1 ∧ Quotient.mk (roundL2SectionSetoid V) s = x} →
    (∀ (i : Fin 5) (r : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
      ev i (Quotient.mk (roundJetSetoid V TensorModel) r) =
        Quotient.mk (roundL2SectionSetoid V) s ∧
      ∀ᵐ p ∂μ, s.1 p = r.1 p (X p i)) →
    (∀ q : QJet, ‖q‖ ^ 2 = ∑ i : Fin 5, ‖ev i q‖ ^ 2) →
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig ev
    IsClosed (G : Set (QSec × QJet)) ∧ CompleteSpace G ∧
      (∀ (x : QSec) (j k : QJet), (x, j) ∈ G → (x, k) ∈ G → j = k) ∧
      Dense {x : QSec | ∃ j : QJet, (x, j) ∈ G} ∧
      (∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel), SmoothSection s.1 →
        (∀ p : S4, j.1 p = Dorig s.1 p) →
        (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G) := by
  let QSec := Quotient (roundL2SectionSetoid V)
  let QJet := Quotient (roundJetSetoid V TensorModel)
  letI := es.normedAddCommGroup
  letI : TopologicalSpace QSec := es.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI := quotientInnerProductSpace es
  letI := ej.normedAddCommGroup
  letI : TopologicalSpace QJet := ej.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI := quotientInnerProductSpace ej
  dsimp only
  intro hCompleteSec hCompleteJet ev hInner hDense hEvalRaw hEnergy
  letI : CompleteSpace QSec := hCompleteSec
  letI : CompleteSpace QJet := hCompleteJet
  let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig ev
  let sClass : RoundL2Raw V → QSec := Quotient.mk (roundL2SectionSetoid V)
  let jClass : RoundJetRaw V TensorModel → QJet := Quotient.mk (roundJetSetoid V TensorModel)
  have hAdjoints (i : Fin 5) (t : RoundL2Raw V) (ht : SmoothSection t.1) :
      ∃ a : RoundL2Raw V, ∀ p : S4, a.1 p = adjointSection Dorig i t.1 p := by
    obtain ⟨a, _, ha, _⟩ :=
      hRaw (adjointSection Dorig i t.1) (hIBP i t.1 t.1 ht ht).1
    exact ⟨a, ha⟩
  have hGraph := S4NativeWeakCovariantGraph.roundWeakCovariantGraph_closed_complete_singleValued
    V Dorig ev hAdjoints hDense hEnergy
  have hSmooth (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel) (hs : SmoothSection s.1)
      (hj : ∀ p : S4, j.1 p = Dorig s.1 p) : (sClass s, jClass j) ∈ G := by
    apply (S4NativeWeakCovariantGraph.roundWeakCovariantGraph_value V Dorig ev
      (sClass s) (jClass j)).2
    intro i t a ht ha
    obtain ⟨r, hClass, hEval⟩ := hEvalRaw i j
    calc
      inner ℂ (ev i (jClass j)) (sClass t) =
          ∫ p : S4, inner ℂ (r.1 p) (t.1 p) ∂μ := by
        change inner ℂ (ev i (Quotient.mk (roundJetSetoid V TensorModel) j)) (sClass t) = _
        rw [hClass]
        exact hInner r t
      _ = ∫ p : S4, inner ℂ (Dorig s.1 p (X p i)) (t.1 p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hEval] with p hp
        rw [hp, hj p]
      _ = ∫ p : S4, inner ℂ (s.1 p) (adjointSection Dorig i t.1 p) ∂μ :=
        (hIBP i s.1 t.1 hs ht).2
      _ = inner ℂ (sClass s) (sClass a) := by
        change _ = inner ℂ (Quotient.mk (roundL2SectionSetoid V) s)
          (Quotient.mk (roundL2SectionSetoid V) a)
        rw [hInner s a]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun p =>
          congrArg (fun z : V p => inner ℂ (s.1 p) z) (ha p).symm)
  have hDomain : Dense {x : QSec | ∃ j : QJet, (x, j) ∈ G} := by
    apply hDense.mono
    rintro x ⟨s, hs, hxs⟩
    obtain ⟨_, j, _, hj⟩ := hRaw s.1 hs
    exact ⟨jClass j, hxs ▸ hSmooth s j hs hj⟩
  exact ⟨hGraph.1, hGraph.2.1, hGraph.2.2, hDomain, hSmooth⟩

end Graph

run_cmd recordBoundary "ACTUAL_WEAK_GRAPH_AND_DENSE_DOMAIN_END"

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev CoordinateBlocks (n : ℕ) := PiLp 2 (fun _ : Fin 5 => Coordinates n)

private abbrev CoordinateRange (n : ℕ) (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P) (hPn : ∀ p y, ‖P p y‖ ≤ ‖y‖) :=
  LinearMap.range (roundL2FieldOperator n P hP hPn).toLinearMap

set_option linter.style.haveILetI false in
private theorem extend_chiral_witness
    {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
    [VectorBundle ℝ TensorModel V] [∀ p, InnerProductSpace ℂ (V p)]
    (Dorig : CovariantDerivative (𝓡 4) TensorModel V)
    (hRaw : OriginalRawWitnesses Dorig)
    (hIBP : OriginalIntegrationByParts Dorig)
    (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (J : (p : S4) → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] V p)
    (P : S4 → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hP : Continuous P)
    (hPn : ∀ (p : S4) (y : EuclideanSpace ℂ (Fin n)), ‖P p y‖ ≤ ‖y‖)
    (es : Quotient (roundL2SectionSetoid V) ≃
      LinearMap.range (roundL2FieldOperator n P hP hPn).toLinearMap)
    (hSec : let QSec := Quotient (roundL2SectionSetoid V)
      letI := es.normedAddCommGroup
      CompleteSpace QSec)
    (hPair : let QSec := Quotient (roundL2SectionSetoid V)
      letI := es.normedAddCommGroup
      letI : TopologicalSpace QSec := es.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
      letI := quotientInnerProductSpace es
      ∀ (s t : RoundL2Raw V),
        inner ℂ (Quotient.mk (roundL2SectionSetoid V) s) (Quotient.mk (roundL2SectionSetoid V) t) =
          ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ)
    (hDense : let QSec := Quotient (roundL2SectionSetoid V)
      letI := es.normedAddCommGroup
      letI : TopologicalSpace QSec := es.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
      Dense {x : QSec | ∃ t : RoundL2Raw V, SmoothSection t.1 ∧
        Quotient.mk (roundL2SectionSetoid V) t = x})
    (hParent :
      ∃ (e : (CoordinateBlocks n) ≃ₗᵢ[ℂ] (Coordinates (5 * n)))
        (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] (T p →L[ℝ] V p))
        (K : S4 → (Coordinates (5 * n)) →L[ℂ] (Coordinates (5 * n))),
        (∀ (y : (CoordinateBlocks n)) (i : Fin 5) (j : Fin n), e y (finProdFinEquiv (i, j)) = y i j) ∧
        (∀ (p : S4) (y : Fin 5 → V p) (v : TangentSpace (𝓡 4) p),
          D p y v = ∑ i : Fin 5, S4StereographicMetric.roundInner p (X p i) v • y i) ∧
        ∃ (hK : Continuous K) (hKn : ∀ p (y : (Coordinates (5 * n))), ‖K p y‖ ≤ ‖y‖),
          (∀ p (y : (CoordinateBlocks n)) (i : Fin 5), e.symm (K p (e y)) i =
            P p (y i - (c p i : ℂ) • (∑ j : Fin 5, (c p j : ℂ) • y j))) ∧
          IsClosed ((CoordinateRange (5 * n) K hK hKn) : Set (Lp (Coordinates (5 * n)) 2 S4RoundVolume.roundVolume)) ∧
          (∀ f : Lp (Coordinates (5 * n)) 2 S4RoundVolume.roundVolume, f ∈ (CoordinateRange (5 * n) K hK hKn) ↔
            ∀ᵐ p ∂S4RoundVolume.roundVolume,
              (∀ i : Fin 5, P p (e.symm (f p) i) = e.symm (f p) i) ∧
                (∑ i : Fin 5, (c p i : ℂ) • e.symm (f p) i) = 0) ∧
          ∃ E : Quotient (roundJetSetoid V TensorModel) ≃ (CoordinateRange (5 * n) K hK hKn),
            (∀ s : RoundJetRaw V TensorModel,
              (fun p : S4 => (E (Quotient.mk (roundJetSetoid V TensorModel) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
                (fun p : S4 => e ((WithLp.toLp 2 (fun i : Fin 5 => I p (s.1 p (X p i)))) : (CoordinateBlocks n)))) ∧
            (∀ f : (CoordinateRange (5 * n) K hK hKn), ∃ s : RoundJetRaw V TensorModel,
              E.symm f = Quotient.mk (roundJetSetoid V TensorModel) s ∧
                ∀ p : S4, s.1 p = D p (fun i : Fin 5 => J p (e.symm (f.1 p) i))) ∧
            (∀ s t : RoundJetRaw V TensorModel,
              inner ℂ (E (Quotient.mk (roundJetSetoid V TensorModel) s)).1
                (E (Quotient.mk (roundJetSetoid V TensorModel) t)).1 =
              ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i))
                ∂S4RoundVolume.roundVolume) ∧
            (∀ s : RoundJetRaw V TensorModel,
              ‖(E (Quotient.mk (roundJetSetoid V TensorModel) s)).1‖ ^ 2 =
              ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
            (letI := E.normedAddCommGroup;
             letI : TopologicalSpace (Quotient (roundJetSetoid V TensorModel)) :=
               (E.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
             letI := S4NativeRoundL2Hilbert.quotientInnerProductSpace E;
             CompleteSpace (Quotient (roundJetSetoid V TensorModel)) ∧
             (∃ r : RoundJetRaw V TensorModel,
               Quotient.mk (roundJetSetoid V TensorModel) r = (0 : (Quotient (roundJetSetoid V TensorModel))) ∧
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
                 ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ) ∧
             (∀ s : RoundJetRaw V TensorModel,
               ‖(Quotient.mk (roundJetSetoid V TensorModel) s)‖ ^ 2 =
                 ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂μ) ∧
             ∃ eval : Fin 5 → (Quotient (roundJetSetoid V TensorModel)) →L[ℂ] (CoordinateRange n P hP hPn),
               (∀ (i : Fin 5) (s : RoundJetRaw V TensorModel),
                 (fun p : S4 => (eval i (Quotient.mk (roundJetSetoid V TensorModel) s)).1 p) =ᵐ[μ]
                   (fun p : S4 => I p (s.1 p (X p i)))) ∧
               (∀ (i : Fin 5) (f : (Quotient (roundJetSetoid V TensorModel))), ‖eval i f‖ ≤ ‖f‖) ∧
               (∀ f g : (Quotient (roundJetSetoid V TensorModel)), inner ℂ f g = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1) ∧
               (∀ f : (Quotient (roundJetSetoid V TensorModel)), ‖f‖ ^ 2 = ∑ i : Fin 5, ‖eval i f‖ ^ 2) ∧
               (letI := es.normedAddCommGroup;
                letI : TopologicalSpace (Quotient (roundL2SectionSetoid V)) :=
                  (es.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
                letI := quotientInnerProductSpace es;
                ∃ evalSection : Fin 5 → (Quotient (roundJetSetoid V TensorModel)) →L[ℂ] (Quotient (roundL2SectionSetoid V)),
                  (∀ (i : Fin 5) (q : (Quotient (roundJetSetoid V TensorModel))), es (evalSection i q) = eval i q) ∧
                  (∀ (i : Fin 5) (r : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
                    evalSection i (Quotient.mk (roundJetSetoid V TensorModel) r) =
                      Quotient.mk (roundL2SectionSetoid V) s ∧
                    ∀ᵐ p ∂μ, s.1 p = r.1 p (X p i)) ∧
                  (∀ (i : Fin 5) (q : (Quotient (roundJetSetoid V TensorModel))), ‖evalSection i q‖ ≤ ‖q‖) ∧
                  (∀ q r : (Quotient (roundJetSetoid V TensorModel)), inner ℂ q r = ∑ i : Fin 5, inner ℂ (evalSection i q) (evalSection i r)) ∧
                  (∀ q : (Quotient (roundJetSetoid V TensorModel)), ‖q‖ ^ 2 = ∑ i : Fin 5, ‖evalSection i q‖ ^ 2)))) :
    ∃ (e : (CoordinateBlocks n) ≃ₗᵢ[ℂ] (Coordinates (5 * n)))
      (D : (p : S4) → (Fin 5 → V p) →ₗ[ℝ] (T p →L[ℝ] V p))
      (K : S4 → (Coordinates (5 * n)) →L[ℂ] (Coordinates (5 * n))),
      (∀ (y : (CoordinateBlocks n)) (i : Fin 5) (j : Fin n), e y (finProdFinEquiv (i, j)) = y i j) ∧
      (∀ (p : S4) (y : Fin 5 → V p) (v : TangentSpace (𝓡 4) p),
        D p y v = ∑ i : Fin 5, S4StereographicMetric.roundInner p (X p i) v • y i) ∧
      ∃ (hK : Continuous K) (hKn : ∀ p (y : (Coordinates (5 * n))), ‖K p y‖ ≤ ‖y‖),
        (∀ p (y : (CoordinateBlocks n)) (i : Fin 5), e.symm (K p (e y)) i =
          P p (y i - (c p i : ℂ) • (∑ j : Fin 5, (c p j : ℂ) • y j))) ∧
        IsClosed ((CoordinateRange (5 * n) K hK hKn) : Set (Lp (Coordinates (5 * n)) 2 S4RoundVolume.roundVolume)) ∧
        (∀ f : Lp (Coordinates (5 * n)) 2 S4RoundVolume.roundVolume, f ∈ (CoordinateRange (5 * n) K hK hKn) ↔
          ∀ᵐ p ∂S4RoundVolume.roundVolume,
            (∀ i : Fin 5, P p (e.symm (f p) i) = e.symm (f p) i) ∧
              (∑ i : Fin 5, (c p i : ℂ) • e.symm (f p) i) = 0) ∧
        ∃ E : Quotient (roundJetSetoid V TensorModel) ≃ (CoordinateRange (5 * n) K hK hKn),
          (∀ s : RoundJetRaw V TensorModel,
            (fun p : S4 => (E (Quotient.mk (roundJetSetoid V TensorModel) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
              (fun p : S4 => e ((WithLp.toLp 2 (fun i : Fin 5 => I p (s.1 p (X p i)))) : (CoordinateBlocks n)))) ∧
          (∀ f : (CoordinateRange (5 * n) K hK hKn), ∃ s : RoundJetRaw V TensorModel,
            E.symm f = Quotient.mk (roundJetSetoid V TensorModel) s ∧
              ∀ p : S4, s.1 p = D p (fun i : Fin 5 => J p (e.symm (f.1 p) i))) ∧
          (∀ s t : RoundJetRaw V TensorModel,
            inner ℂ (E (Quotient.mk (roundJetSetoid V TensorModel) s)).1
              (E (Quotient.mk (roundJetSetoid V TensorModel) t)).1 =
            ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i))
              ∂S4RoundVolume.roundVolume) ∧
          (∀ s : RoundJetRaw V TensorModel,
            ‖(E (Quotient.mk (roundJetSetoid V TensorModel) s)).1‖ ^ 2 =
            ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
          (letI := E.normedAddCommGroup;
           letI : TopologicalSpace (Quotient (roundJetSetoid V TensorModel)) :=
             (E.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
           letI := S4NativeRoundL2Hilbert.quotientInnerProductSpace E;
           CompleteSpace (Quotient (roundJetSetoid V TensorModel)) ∧
           (∃ r : RoundJetRaw V TensorModel,
             Quotient.mk (roundJetSetoid V TensorModel) r = (0 : (Quotient (roundJetSetoid V TensorModel))) ∧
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
               ∫ p : S4, ∑ i : Fin 5, inner ℂ (s.1 p (X p i)) (t.1 p (X p i)) ∂μ) ∧
           (∀ s : RoundJetRaw V TensorModel,
             ‖(Quotient.mk (roundJetSetoid V TensorModel) s)‖ ^ 2 =
               ∫ p : S4, ∑ i : Fin 5, ‖s.1 p (X p i)‖ ^ 2 ∂μ) ∧
           ∃ eval : Fin 5 → (Quotient (roundJetSetoid V TensorModel)) →L[ℂ] (CoordinateRange n P hP hPn),
             (∀ (i : Fin 5) (s : RoundJetRaw V TensorModel),
               (fun p : S4 => (eval i (Quotient.mk (roundJetSetoid V TensorModel) s)).1 p) =ᵐ[μ]
                 (fun p : S4 => I p (s.1 p (X p i)))) ∧
             (∀ (i : Fin 5) (f : (Quotient (roundJetSetoid V TensorModel))), ‖eval i f‖ ≤ ‖f‖) ∧
             (∀ f g : (Quotient (roundJetSetoid V TensorModel)), inner ℂ f g = ∑ i : Fin 5, inner ℂ (eval i f).1 (eval i g).1) ∧
             (∀ f : (Quotient (roundJetSetoid V TensorModel)), ‖f‖ ^ 2 = ∑ i : Fin 5, ‖eval i f‖ ^ 2) ∧
             (letI := es.normedAddCommGroup;
              letI : TopologicalSpace (Quotient (roundL2SectionSetoid V)) :=
                (es.normedAddCommGroup).toMetricSpace.toUniformSpace.toTopologicalSpace;
              letI := quotientInnerProductSpace es;
              ∃ evalSection : Fin 5 → (Quotient (roundJetSetoid V TensorModel)) →L[ℂ] (Quotient (roundL2SectionSetoid V)),
                (∀ (i : Fin 5) (q : (Quotient (roundJetSetoid V TensorModel))), es (evalSection i q) = eval i q) ∧
                (∀ (i : Fin 5) (r : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
                  evalSection i (Quotient.mk (roundJetSetoid V TensorModel) r) =
                    Quotient.mk (roundL2SectionSetoid V) s ∧
                  ∀ᵐ p ∂μ, s.1 p = r.1 p (X p i)) ∧
                (∀ (i : Fin 5) (q : (Quotient (roundJetSetoid V TensorModel))), ‖evalSection i q‖ ≤ ‖q‖) ∧
                (∀ q r : (Quotient (roundJetSetoid V TensorModel)), inner ℂ q r = ∑ i : Fin 5, inner ℂ (evalSection i q) (evalSection i r)) ∧
                (∀ q : (Quotient (roundJetSetoid V TensorModel)), ‖q‖ ^ 2 = ∑ i : Fin 5, ‖evalSection i q‖ ^ 2) ∧
             (IsClosed ((S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig evalSection) : Set ((Quotient (roundL2SectionSetoid V)) × (Quotient (roundJetSetoid V TensorModel)))) ∧ CompleteSpace (S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig evalSection) ∧
              (∀ (x : (Quotient (roundL2SectionSetoid V))) (j k : (Quotient (roundJetSetoid V TensorModel))), (x, j) ∈ (S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig evalSection) → (x, k) ∈ (S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig evalSection) → j = k) ∧
              Dense {x : (Quotient (roundL2SectionSetoid V)) | ∃ j : (Quotient (roundJetSetoid V TensorModel)), (x, j) ∈ (S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig evalSection)} ∧
              (∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
                ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                  (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) →
                (∀ p : S4, j.1 p = Dorig s.1 p) →
                (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ (S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig evalSection))))) := by
  dsimp only at hParent ⊢
  refine Exists.elim hParent (fun e hDecoderExists => ?_)
  refine Exists.elim hDecoderExists (fun D hProjectorExists => ?_)
  refine Exists.elim hProjectorExists (fun K hFlattening => ?_)
  refine Exists.elim hFlattening.2.2 (fun hK hNormExists => ?_)
  refine Exists.elim hNormExists (fun hKn hProjectorData => ?_)
  refine Exists.elim hProjectorData.2.2.2 (fun ej hJetData => ?_)
  refine ⟨e, D, K, hFlattening.1, hFlattening.2.1, hK, hKn, hProjectorData.1,
    hProjectorData.2.1, hProjectorData.2.2.1, ej,
    hJetData.1, hJetData.2.1, hJetData.2.2.1, hJetData.2.2.2.1, ?_⟩
  let QJet := Quotient (roundJetSetoid V TensorModel)
  letI := ej.normedAddCommGroup
  letI : TopologicalSpace QJet := ej.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI := quotientInnerProductSpace ej
  have hJet := hJetData.2.2.2.2
  refine Exists.elim hJet.2.2.2.2.2.2 (fun eval hEvalData => ?_)
  refine ⟨hJet.1, hJet.2.1, hJet.2.2.1, hJet.2.2.2.1, hJet.2.2.2.2.1,
    hJet.2.2.2.2.2.1, eval,
    hEvalData.1, hEvalData.2.1, hEvalData.2.2.1, hEvalData.2.2.2.1, ?_⟩
  let QSec := Quotient (roundL2SectionSetoid V)
  letI := es.normedAddCommGroup
  letI : TopologicalSpace QSec := es.normedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI := quotientInnerProductSpace es
  refine Exists.elim hEvalData.2.2.2.2 (fun ev hSectionEval => ?_)
  refine ⟨ev, hSectionEval.1, hSectionEval.2.1, hSectionEval.2.2.1, hSectionEval.2.2.2.1,
    hSectionEval.2.2.2.2, ?_⟩
  exact physical_weak_graph es ej Dorig hRaw hIBP hSec hJet.1 ev
    hPair hDense hSectionEval.2.1 hSectionEval.2.2.2.2

run_cmd recordBoundary "SAME_CHIRAL_WITNESSES_EXTENDED_END"

set_option linter.style.haveILetI false in
theorem exists_closed_original_chiral_weak_covariant_graphs :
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
       let Dorig := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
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
                   (∀ q : QJet, ‖q‖ ^ 2 = ∑ i : Fin 5, ‖evalSection i q‖ ^ 2) ∧
                (let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig evalSection;
                 IsClosed (G : Set (QSec × QJet)) ∧ CompleteSpace G ∧
                 (∀ (x : QSec) (j k : QJet), (x, j) ∈ G → (x, k) ∈ G → j = k) ∧
                 Dense {x : QSec | ∃ j : QJet, (x, j) ∈ G} ∧
                 (∀ (s : RoundL2Raw V) (j : RoundJetRaw V F),
                   ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                     (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) →
                   (∀ p : S4, j.1 p = Dorig s.1 p) →
                   (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V F) j) ∈ G))))) ∧
      (let V := TwistedMinus E;
       let Dorig := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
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
                   (∀ q : QJet, ‖q‖ ^ 2 = ∑ i : Fin 5, ‖evalSection i q‖ ^ 2) ∧
                (let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V Dorig evalSection;
                 IsClosed (G : Set (QSec × QJet)) ∧ CompleteSpace G ∧
                 (∀ (x : QSec) (j k : QJet), (x, j) ∈ G → (x, k) ∈ G → j = k) ∧
                 Dense {x : QSec | ∃ j : QJet, (x, j) ∈ G} ∧
                 (∀ (s : RoundL2Raw V) (j : RoundJetRaw V F),
                   ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                     (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) →
                   (∀ p : S4, j.1 p = Dorig s.1 p) →
                   (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V F) j) ∈ G))))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian
  let Dplus := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let Dminus := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  have hRaw := S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
    E A hA hC
  have hRawPlus : OriginalRawWitnesses Dplus := hRaw.1
  have hRawMinus : OriginalRawWitnesses Dminus := hRaw.2
  have hIBP := S4TwistedProjectedCovariantIntegrationByParts.round_twisted_projected_covariant_integration_by_parts
    E A hA hC hHermitian
  have hIBPplus : OriginalIntegrationByParts Dplus := by
    intro i s t hs ht
    have h := (hIBP i).1 s t hs ht
    exact ⟨h.1, h.2.2.2⟩
  have hIBPminus : OriginalIntegrationByParts Dminus := by
    intro i s t hs ht
    have h := (hIBP i).2 s t hs ht
    exact ⟨h.1, h.2.2.2⟩
  have hNative := S4NativeChiralSectionJetHilbert.exists_native_chiral_section_jet_hilbert E
  rcases hNative with ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
    eplus, eminus, hCp, hLp, hVp, hSmIp, hSmJp, hFp, hIp, hInnp, hNp,
    hCm, hLm, hVm, hSmIm, hSmJm, hFm, hIm, hInnm, hNm, hDensePlus, hDenseMinus,
    hHilbertPlus, hHilbertMinus, hJetPlus, hJetMinus⟩
  refine ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
    eplus, eminus, hCp, hLp, hVp, hSmIp, hSmJp, hFp, hIp, hInnp, hNp,
    hCm, hLm, hVm, hSmIm, hSmJm, hFm, hIm, hInnm, hNm, hDensePlus, hDenseMinus,
    hHilbertPlus, hHilbertMinus, ?_, ?_⟩
  · exact extend_chiral_witness (V := TwistedPlus E) Dplus hRawPlus hIBPplus
      n Iplus Jplus Pplus cPlus bPlus eplus hHilbertPlus.1
      hHilbertPlus.2.2.2.2.1 hHilbertPlus.2.2.2.2.2.2 hJetPlus
  · exact extend_chiral_witness (V := TwistedMinus E) Dminus hRawMinus hIBPminus
      n Iminus Jminus Pminus cMinus bMinus eminus hHilbertMinus.1
      hHilbertMinus.2.2.2.2.1 hHilbertMinus.2.2.2.2.2.2 hJetMinus

run_cmd recordBoundary "BOTH_ACTUAL_CHIRAL_GRAPHS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeChiralWeakCovariantDerivative

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
