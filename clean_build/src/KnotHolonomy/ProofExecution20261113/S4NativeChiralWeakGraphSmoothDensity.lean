import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeChiralWeakCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4NativeSobolevGraphHilbert
import KnotHolonomy.ProofExecution20261113.S4NativeGlobalSmoothH1Approximation
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section

open Set Bundle Manifold Module Function MeasureTheory Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4RoundL2Projection S4NativeRoundL2Quotient S4NativeMeasuredJetQuotient S4NativeRoundL2Hilbert
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal Bundle
open scoped _root_.Topology
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeChiralWeakGraphSmoothDensity

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B282:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2cbed66d835d_B282_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B282" then
    IO.FS.withFile "B282_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

section OneChirality

variable (V : S4 → Type u)
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
variable [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]

private abbrev SectionQ := Quotient (roundL2SectionSetoid V)
private abbrev JetQ := Quotient (roundJetSetoid V TensorModel)

private abbrev sectionClass (s : RoundL2Raw V) : SectionQ V :=
  Quotient.mk (roundL2SectionSetoid V) s

private abbrev jetClass (j : RoundJetRaw V TensorModel) : JetQ V :=
  Quotient.mk (roundJetSetoid V TensorModel) j

private abbrev SectionSmooth (s : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p))

private abbrev smoothGraphSet (D : CovariantDerivative (𝓡 4) TensorModel V) :
    Set (SectionQ V × JetQ V) :=
  {x | ∃ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
    SectionSmooth V s.1 ∧ (∀ p : S4, j.1 p = D s.1 p) ∧
    x = (sectionClass V s, jetClass V j)}

set_option linter.style.haveILetI false in
private theorem core_density_of_smooth_approximation
    [gS : NormedAddCommGroup (SectionQ V)] [gJ : NormedAddCommGroup (JetQ V)]
    [InnerProductSpace ℂ (SectionQ V)] [InnerProductSpace ℂ (JetQ V)] :
    letI : TopologicalSpace (SectionQ V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace (JetQ V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (D : CovariantDerivative (𝓡 4) TensorModel V)
      (ev : Fin 5 → JetQ V →L[ℂ] SectionQ V),
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    IsClosed (G : Set (SectionQ V × JetQ V)) →
    (∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      SectionSmooth V s.1 → (∀ p : S4, j.1 p = D s.1 p) →
      (sectionClass V s, jetClass V j) ∈ G) →
    (∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      (sectionClass V s, jetClass V j) ∈ G →
      ∃ (σ : ℕ → (p : S4) → V p)
        (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
        (∀ n : ℕ, SectionSmooth V (σ n) ∧
          (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p)) ∧
        Tendsto (fun n => (sectionClass V (sₙ n), jetClass V (jₙ n))) atTop
          (𝓝 (sectionClass V s, jetClass V j))) →
    closure (smoothGraphSet V D) = (G : Set (SectionQ V × JetQ V)) ∧
    let H₁ := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V D ev;
    Dense {x : H₁ | WithLp.ofLp x.1 ∈ smoothGraphSet V D} := by
  letI : TopologicalSpace (SectionQ V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (JetQ V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro D ev G hClosed hSmooth hApprox
  let smoothGraph := smoothGraphSet V D
  have hIncl : smoothGraph ⊆ (G : Set (SectionQ V × JetQ V)) := by
    intro x hx
    obtain ⟨s, j, hs, hj, rfl⟩ := hx
    exact hSmooth s j hs hj
  have hApproxPoint (x : SectionQ V × JetQ V) (hx : x ∈ G) :
      ∃ f : ℕ → SectionQ V × JetQ V,
        (∀ n, f n ∈ smoothGraph) ∧ Tendsto f atTop (𝓝 x) := by
    obtain ⟨s, hs⟩ := Quotient.exists_rep x.1
    obtain ⟨j, hj⟩ := Quotient.exists_rep x.2
    have hPair : (sectionClass V s, jetClass V j) = x := Prod.ext hs hj
    obtain ⟨σ, sₙ, jₙ, hValues, hConv⟩ :=
      hApprox s j (show (sectionClass V s, jetClass V j) ∈ G by rw [hPair]; exact hx)
    refine ⟨fun n => (sectionClass V (sₙ n), jetClass V (jₙ n)), ?_, ?_⟩
    · intro n
      have hSection : (sₙ n).1 = σ n := funext fun p => ((hValues n).2 p).1
      refine ⟨sₙ n, jₙ n, ?_, ?_, rfl⟩
      · rw [hSection]
        exact (hValues n).1
      · intro p
        rw [hSection]
        exact ((hValues n).2 p).2
    · simpa only [hPair] using hConv
  constructor
  · refine le_antisymm (closure_minimal hIncl hClosed) ?_
    intro x hx
    obtain ⟨f, hf, hConv⟩ := hApproxPoint x hx
    exact mem_closure_of_tendsto hConv (Filter.Eventually.of_forall hf)
  · let H₁ := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V D ev
    change Dense {x : H₁ | WithLp.ofLp x.1 ∈ smoothGraph}
    intro x
    have hH := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph_value V D ev
    have hx : WithLp.ofLp x.1 ∈ G := (hH x.1).mp x.2
    obtain ⟨f, hf, hConv⟩ := hApproxPoint (WithLp.ofLp x.1) hx
    let lifted (n : ℕ) : H₁ :=
      ⟨WithLp.toLp 2 (f n), (hH (WithLp.toLp 2 (f n))).mpr (hIncl (hf n))⟩
    have hLifted : Tendsto lifted atTop (𝓝 x) := by
      apply tendsto_subtype_rng.mpr
      have hToLp := WithLp.prod_continuous_toLp 2 (SectionQ V) (JetQ V)
      have hMapped := (hToLp.tendsto (WithLp.ofLp x.1)).comp hConv
      change Tendsto (fun n => WithLp.toLp 2 (f n)) atTop (𝓝 x.1)
      simpa only [Function.comp_def, WithLp.toLp_ofLp] using hMapped
    exact mem_closure_of_tendsto hLifted (Filter.Eventually.of_forall hf)

end OneChirality

run_cmd recordBoundary "ORIGINAL_GRAPH_CLOSURE_AND_WITHLP_SUBTYPE_DENSITY_END"

set_option linter.style.haveILetI false in
theorem exists_closed_original_chiral_weak_covariant_graphs_with_smooth_core :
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
                   (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V F) j) ∈ G) ∧
                 (let smoothGraph : Set (QSec × QJet) := {x | ∃ (s : RoundL2Raw V) (j : RoundJetRaw V F),
                    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun p => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
                    (∀ p : S4, j.1 p = Dorig s.1 p) ∧
                    x = (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V F) j)};
                  closure smoothGraph = (G : Set (QSec × QJet)) ∧
                  let H₁ := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V Dorig evalSection;
                  Dense {x : H₁ | WithLp.ofLp x.1 ∈ smoothGraph}))))) ∧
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
                   (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V F) j) ∈ G) ∧
                 (let smoothGraph : Set (QSec × QJet) := {x | ∃ (s : RoundL2Raw V) (j : RoundJetRaw V F),
                    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun p => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
                    (∀ p : S4, j.1 p = Dorig s.1 p) ∧
                    x = (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V F) j)};
                  closure smoothGraph = (G : Set (QSec × QJet)) ∧
                  let H₁ := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V Dorig evalSection;
                  Dense {x : H₁ | WithLp.ofLp x.1 ∈ smoothGraph}))))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hHermitian
  have hNative :=
    S4NativeChiralWeakCovariantDerivative.exists_closed_original_chiral_weak_covariant_graphs
      E A hA hComplex hHermitian
  refine Exists.elim hNative (fun n hCoordinates => ?_)
  obtain ⟨IP, JP, IM, JM, PP, PM, cP, bP, cM, bM, hEquivs⟩ := hCoordinates
  obtain ⟨eP, eM, hFacts⟩ := hEquivs
  rcases hFacts with ⟨hClosedP, hLeftP, hProjP, hSmoothIP, hSmoothJP, hEncP, hInvP, hInnerP, hNormP,
    hClosedM, hLeftM, hProjM, hSmoothIM, hSmoothJM, hEncM, hInvM, hInnerM, hNormM,
    hDenseP, hDenseM, hSecP, hSecM, hJetsP, hJetsM⟩
  trace "B282:ACTUAL_B249_WITNESSES_LOCATED:NOT_PASS"
  refine ⟨n, IP, JP, IM, JM, PP, PM, cP, bP, cM, bM, eP, eM, ?_⟩
  refine ⟨hClosedP, hLeftP, hProjP, hSmoothIP, hSmoothJP, hEncP, hInvP, hInnerP, hNormP,
    hClosedM, hLeftM, hProjM, hSmoothIM, hSmoothJM, hEncM, hInvM, hInnerM, hNormM,
    hDenseP, hDenseM, hSecP, hSecM, ?_, ?_⟩
  · let V := TwistedPlus E
    let Dorig := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    letI gS : NormedAddCommGroup (SectionQ V) := eP.normedAddCommGroup
    letI : TopologicalSpace (SectionQ V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI iS : InnerProductSpace ℂ (SectionQ V) := quotientInnerProductSpace eP
    refine Exists.elim hJetsP (fun e hDecoder => ?_)
    refine Exists.elim hDecoder (fun D hProjector => ?_)
    refine Exists.elim hProjector (fun K hFields => ?_)
    obtain ⟨hFlat, hDecode, hContinuity⟩ := hFields
    refine Exists.elim hContinuity (fun hK hContraction => ?_)
    refine Exists.elim hContraction (fun hKn hRangeData => ?_)
    obtain ⟨hKValue, hRangeClosed, hRangeValue, hJetEquiv⟩ := hRangeData
    refine Exists.elim hJetEquiv (fun ej hJetData => ?_)
    obtain ⟨hJEncode, hJDecode, hJInner, hJNorm, hJetLaws⟩ := hJetData
    letI gJ : NormedAddCommGroup (JetQ V) := ej.normedAddCommGroup
    letI : TopologicalSpace (JetQ V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI iJ : InnerProductSpace ℂ (JetQ V) := quotientInnerProductSpace ej
    obtain ⟨hJComplete, hJZero, hJAdd, hJSMul, hJInnerClass, hJNormClass, hEvalChoice⟩ := hJetLaws
    refine Exists.elim hEvalChoice (fun eval hEvalData => ?_)
    obtain ⟨hEvalEnc, hEvalBound, hEvalInner, hEvalNorm, hSectionEvalChoice⟩ := hEvalData
    refine Exists.elim hSectionEvalChoice (fun ev hSectionEvalData => ?_)
    obtain ⟨hEvalValue, hRawEval, hBound, hInner, hNorm, hGraph⟩ := hSectionEvalData
    obtain ⟨hGraphClosed, hGraphComplete, hGraphSingle, hGraphDense, hSmoothPair⟩ := hGraph
    let encode (s : SectionQ V) : Lp (EuclideanSpace ℂ (Fin n)) 2 S4RoundVolume.roundVolume :=
      (eP s).1
    have hApprox :=
      @S4NativeGlobalSmoothH1Approximation.twistedPlus_weak_graph_has_global_smooth_approximation
        E A hA hComplex hHermitian gS gJ iS iJ n IP encode ev JP
        hLeftP hSmoothIP.continuous hSmoothJP.continuous hEncP
        hSecP.2.2.2.2.1 hRawEval hSecP.2.2.1 hSecP.2.2.2.1 hSecP.2.2.2.2.2.1
        hJAdd hJSMul hJNormClass
    have hCore := core_density_of_smooth_approximation V Dorig ev hGraphClosed hSmoothPair hApprox
    trace "B282:ACTUAL_PLUS_APPROXIMATION_CONNECTED:NOT_PASS"
    refine ⟨e, D, K, hFlat, hDecode, hK, hKn, hKValue, hRangeClosed, hRangeValue, ej, ?_⟩
    refine ⟨hJEncode, hJDecode, hJInner, hJNorm, hJComplete, hJZero, hJAdd, hJSMul,
      hJInnerClass, hJNormClass, eval, hEvalEnc, hEvalBound, hEvalInner, hEvalNorm, ?_⟩
    exact ⟨ev, hEvalValue, hRawEval, hBound, hInner, hNorm, hGraphClosed, hGraphComplete,
      hGraphSingle, hGraphDense, hSmoothPair, hCore⟩
  · let V := TwistedMinus E
    let Dorig := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    letI gS : NormedAddCommGroup (SectionQ V) := eM.normedAddCommGroup
    letI : TopologicalSpace (SectionQ V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI iS : InnerProductSpace ℂ (SectionQ V) := quotientInnerProductSpace eM
    refine Exists.elim hJetsM (fun e hDecoder => ?_)
    refine Exists.elim hDecoder (fun D hProjector => ?_)
    refine Exists.elim hProjector (fun K hFields => ?_)
    obtain ⟨hFlat, hDecode, hContinuity⟩ := hFields
    refine Exists.elim hContinuity (fun hK hContraction => ?_)
    refine Exists.elim hContraction (fun hKn hRangeData => ?_)
    obtain ⟨hKValue, hRangeClosed, hRangeValue, hJetEquiv⟩ := hRangeData
    refine Exists.elim hJetEquiv (fun ej hJetData => ?_)
    obtain ⟨hJEncode, hJDecode, hJInner, hJNorm, hJetLaws⟩ := hJetData
    letI gJ : NormedAddCommGroup (JetQ V) := ej.normedAddCommGroup
    letI : TopologicalSpace (JetQ V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI iJ : InnerProductSpace ℂ (JetQ V) := quotientInnerProductSpace ej
    obtain ⟨hJComplete, hJZero, hJAdd, hJSMul, hJInnerClass, hJNormClass, hEvalChoice⟩ := hJetLaws
    refine Exists.elim hEvalChoice (fun eval hEvalData => ?_)
    obtain ⟨hEvalEnc, hEvalBound, hEvalInner, hEvalNorm, hSectionEvalChoice⟩ := hEvalData
    refine Exists.elim hSectionEvalChoice (fun ev hSectionEvalData => ?_)
    obtain ⟨hEvalValue, hRawEval, hBound, hInner, hNorm, hGraph⟩ := hSectionEvalData
    obtain ⟨hGraphClosed, hGraphComplete, hGraphSingle, hGraphDense, hSmoothPair⟩ := hGraph
    let encode (s : SectionQ V) : Lp (EuclideanSpace ℂ (Fin n)) 2 S4RoundVolume.roundVolume :=
      (eM s).1
    have hApprox :=
      @S4NativeGlobalSmoothH1Approximation.twistedMinus_weak_graph_has_global_smooth_approximation
        E A hA hComplex hHermitian gS gJ iS iJ n IM encode ev JM
        hLeftM hSmoothIM.continuous hSmoothJM.continuous hEncM
        hSecM.2.2.2.2.1 hRawEval hSecM.2.2.1 hSecM.2.2.2.1 hSecM.2.2.2.2.2.1
        hJAdd hJSMul hJNormClass
    have hCore := core_density_of_smooth_approximation V Dorig ev hGraphClosed hSmoothPair hApprox
    trace "B282:ACTUAL_MINUS_APPROXIMATION_CONNECTED:NOT_PASS"
    refine ⟨e, D, K, hFlat, hDecode, hK, hKn, hKValue, hRangeClosed, hRangeValue, ej, ?_⟩
    refine ⟨hJEncode, hJDecode, hJInner, hJNorm, hJComplete, hJZero, hJAdd, hJSMul,
      hJInnerClass, hJNormClass, eval, hEvalEnc, hEvalBound, hEvalInner, hEvalNorm, ?_⟩
    exact ⟨ev, hEvalValue, hRawEval, hBound, hInner, hNorm, hGraphClosed, hGraphComplete,
      hGraphSingle, hGraphDense, hSmoothPair, hCore⟩

run_cmd recordBoundary "BOTH_ACTUAL_B249_GRAPHS_HAVE_THEIR_ORIGINAL_SMOOTH_CORES_END"

end KnotHolonomy.ProofExecution20261113.S4NativeChiralWeakGraphSmoothDensity

run_cmd IO.eprintln "B282:SOURCE_EOF:NOT_PASS"
