import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph
import KnotHolonomy.ProofExecution20261113.S4NativeWeakDiracLocalH1
import KnotHolonomy.ProofExecution20261113.S4NativeRegularityBallSquaredPartition
import KnotHolonomy.ProofExecution20261113.S4NativeLocalCutoffGraphLimit

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

open Set Bundle Manifold Module Function MeasureTheory Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4NativeRoundL2Quotient S4NativeMeasuredJetQuotient
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal
open scoped _root_.Topology Bundle Filter
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4NativeMaximalDiracCovariantDomain

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B363:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev volume4 : Measure E4 := volume
private abbrev volumeS := S4RoundVolume.roundVolume

private def HasLocalPartials (f : E4 → Coordinates) (O : Set E4) : Prop :=
  ∃ w : Fin 4 → Lp Coordinates 2 volume4,
    (∀ (i : Fin 4) (K : Set E4), IsCompact K → K ⊆ O →
      MemLp f 2 (volume4.restrict K) ∧ MemLp (w i) 2 (volume4.restrict K)) ∧
    (∀ (i : Fin 4) (φ : E4 → Coordinates), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) volume4 ∧
      Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) volume4 ∧
      (∫ x : E4, inner ℂ (w i x) (φ x) ∂volume4) =
        -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂volume4))

section Gluing

variable {V : S4 → Type u} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]

private abbrev Sec (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] :=
  Quotient (roundL2SectionSetoid V)

private abbrev Jet (V : S4 → Type u) [∀ p, NormedAddCommGroup (V p)]
    [∀ p, NormedSpace ℝ (V p)] [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V] :=
  Quotient (roundJetSetoid V TensorModel)

private abbrev sectionClass (s : RoundL2Raw V) : Sec V :=
  Quotient.mk (roundL2SectionSetoid V) s

private theorem glue_cutoff_domain [AddCommGroup (Sec V)] [Module ℂ (Sec V)]
    [AddCommGroup (Jet V)] [Module ℂ (Jet V)]
    (G : Submodule ℂ (Sec V × Jet V)) (s : RoundL2Raw V)
    (hAdd : ∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V,
      sectionClass a = sectionClass r + sectionClass t ∧
        ∀ᵐ p ∂volumeS, a.1 p = r.1 p + t.1 p)
    (hZero : ∃ z : RoundL2Raw V, sectionClass z = 0 ∧ ∀ᵐ p ∂volumeS, z.1 p = 0)
    {n : ℕ} (ψ : Fin n → S4 → ℝ)
    (hUnity : ∀ p : S4, ∑ i : Fin n, (ψ i p) ^ 2 = 1)
    (hPatch : ∀ i : Fin n, ∃ (r : RoundL2Raw V) (j : Jet V),
      (∀ p : S4, r.1 p = (ψ i p ^ 2) • s.1 p) ∧ (sectionClass r, j) ∈ G) :
    ∃ j : Jet V, (sectionClass s, j) ∈ G := by
  classical
  choose r j hValue hMember using hPatch
  have hSum (T : Finset (Fin n)) : ∃ a : RoundL2Raw V,
      (sectionClass a, ∑ i ∈ T, j i) ∈ G ∧
      ∀ᵐ p ∂volumeS, a.1 p = ∑ i ∈ T, (r i).1 p := by
    induction T using Finset.induction_on with
    | empty =>
        obtain ⟨z, hq, hz⟩ := hZero
        refine ⟨z, ?_, ?_⟩
        · simpa only [Finset.sum_empty, hq, Prod.mk_zero_zero] using G.zero_mem
        · simpa only [Finset.sum_empty] using hz
    | @insert i T hi ih =>
        obtain ⟨a, ha, hav⟩ := ih
        obtain ⟨b, hb, hbv⟩ := hAdd (r i) a
        refine ⟨b, ?_, ?_⟩
        · rw [Finset.sum_insert hi, hb]
          exact G.add_mem (hMember i) ha
        · filter_upwards [hbv, hav] with p hp hp'
          rw [Finset.sum_insert hi, hp, hp']
  obtain ⟨a, ha, hav⟩ := hSum Finset.univ
  have hq : sectionClass a = sectionClass s := by
    apply Quotient.sound
    apply (roundL2SectionSetoid_value V a s).2
    filter_upwards [hav] with p hp
    rw [hp]
    simp only [fun i => hValue i p, ← Finset.sum_smul, hUnity p, one_smul]
  exact ⟨∑ i : Fin n, j i, hq ▸ ha⟩

end Gluing

run_cmd recordBoundary "FINITE_RAW_GRAPH_SUM_END"

theorem twistedPlus_native_maximal_dirac_in_weak_covariant_domain :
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
let V := TwistedPlus E;
let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let μS := S4RoundVolume.roundVolume;
let Sec := Quotient (roundL2SectionSetoid V);
let Jet := Quotient (roundJetSetoid V TensorModel);
∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
  [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet] [CompleteSpace Jet],
letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
∀ (N : ℕ),
  let Ambient := EuclideanSpace ℂ (Fin N);
  ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] Ambient) (J : (p : S4) → Ambient →ₗ[ℂ] V p),
  (∀ (p : S4) (z : V p), J p (I p z) = z) →
  Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
  Continuous (fun y : S4 × Ambient => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
  let X := fun (p : S4) (i : Fin 5) =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
  let qS := fun s : RoundL2Raw V => Quotient.mk (roundL2SectionSetoid V) s;
  let qJ := fun j : RoundJetRaw V TensorModel => Quotient.mk (roundJetSetoid V TensorModel) j;
  (∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V,
    qS a = qS r + qS t ∧ ∀ᵐ p ∂μS, a.1 p = r.1 p + t.1 p) →
  (∀ (b : ℂ) (r : RoundL2Raw V), ∃ a : RoundL2Raw V,
    qS a = b • qS r ∧ ∀ᵐ p ∂μS, a.1 p = b • r.1 p) →
  (∀ r : RoundL2Raw V, ‖qS r‖ ^ 2 = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂μS) →
  (∀ r t : RoundJetRaw V TensorModel, ∃ a : RoundJetRaw V TensorModel,
    qJ a = qJ r + qJ t ∧ ∀ᵐ p ∂μS, ∀ v : TangentSpace (𝓡 4) p,
      a.1 p v = r.1 p v + t.1 p v) →
  (∀ (b : ℂ) (r : RoundJetRaw V TensorModel), ∃ a : RoundJetRaw V TensorModel,
    qJ a = b • qJ r ∧ ∀ᵐ p ∂μS, ∀ v : TangentSpace (𝓡 4) p, a.1 p v = b • r.1 p v) →
  (∀ r : RoundJetRaw V TensorModel, ‖qJ r‖ ^ 2 =
    ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i)‖ ^ 2 ∂μS) →
  ∀ (ev : Fin 5 → Jet →L[ℂ] Sec),
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    IsClosed (G : Set (Sec × Jet)) →
    (∀ (σ : (p : S4) → V p) (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ p)) →
      (∀ p : S4, s.1 p = σ p ∧ j.1 p = D σ p) → (qS s, qJ j) ∈ G) →
    ∀ (s : RoundL2Raw V) (t : RoundL2Raw (TwistedMinus E)),
      (∀ η : (p : S4) → TwistedMinus E p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μS ∧
        Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p)) μS ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μS) =
          ∫ p : S4, inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p) ∂μS) →
      ∃ j : Jet, (qS s, j) ∈ G := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric V D μS Sec Jet gS gJ instS instJ instComplete
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro N Ambient I J hJI hI hJ X qS qJ hSAdd hSScale hSNorm hJAdd hJScale hJNorm
    ev G hClosed hSmoothGraph s t hWeak
  classical
  let localCoordinates (a : S4) (c : Bool) (x : E4) : Coordinates :=
    WithLp.toLp 2 (fun k : Fin 2 × Fin 2 =>
      inner ℂ
        (((S4LocalTwistedCharts.plusChart a).symmL ℂ (sphereMap c x)
          (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E a k.2 (sphereMap c x)))
        (s.1 (sphereMap c x)))
  let Regular (a : S4) (c : Bool) (x₀ : E4) (r : ℝ) : Prop :=
    HasLocalPartials (localCoordinates a c) (Metric.ball x₀ r)
  have hRegular (a : S4) (c : Bool) (x₀ : E4)
      (hx : sphereMap c x₀ ∈ S4LocalTwistedCharts.plusBase E a a ∩
        S4LocalTwistedCharts.minusBase E a a) :
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ sphereMap c ⁻¹'
        (S4LocalTwistedCharts.plusBase E a a ∩ S4LocalTwistedCharts.minusBase E a a) ∧
        Regular a c x₀ r := by
    obtain ⟨P, Q, L, M, _, _, _, _, _, _, _, _, _, _, hRaw, hRadius⟩ :=
      S4NativeWeakDiracLocalH1.native_original_weak_dirac_local_h1_both_chiralities
        E A hA hComplex hMetric a a c
    obtain ⟨r, hr, hBall, hPlus, hMinus⟩ := hRadius x₀ hx
    obtain ⟨w, _, hw⟩ := hPlus s t hWeak
    have hInput := (hRaw.1 s t hWeak).1
    refine ⟨r, hr, hBall, w, ?_, hw⟩
    intro i K hK hKBall
    exact ⟨(hInput K hK (hKBall.trans (Metric.ball_subset_closedBall.trans hBall))).1,
      MemLp.mono_measure Measure.restrict_le_self (Lp.memLp (w i))⟩
  obtain ⟨n, a, c, x₀, r, ψ, hData, _, hUnity, _⟩ :=
    S4NativeRegularityBallSquaredPartition.exists_native_regular_ball_squared_partition E Regular hRegular
  have hPatch (i : Fin n) : ∃ (r₀ : RoundL2Raw V) (j₀ : Jet),
      (∀ p : S4, r₀.1 p = (ψ i p ^ 2) • s.1 p) ∧ (qS r₀, j₀) ∈ G := by
    obtain ⟨_, hBall, hReg, hψ, hSupp, _, hCompact, hPullback⟩ := hData i
    obtain ⟨w, hLocal, hPartials⟩ := hReg
    have hBase : Metric.ball (x₀ i) (r i) ⊆ sphereMap (c i) ⁻¹'
        S4LocalTwistedCharts.plusBase E (a i) (a i) := by
      intro x hx
      exact (hBall (Metric.ball_subset_closedBall hx)).1
    obtain ⟨s₀, j₀, σ, sn, jn, hValue, hSmooth, hLimit⟩ :=
      @S4NativeLocalCutoffGraphLimit.twistedPlus_native_local_cutoff_closed_graph_limit
        E A hA hComplex hMetric gS gJ instS instJ instComplete N I J hJI hI hJ
        hSAdd hSScale hSNorm hJAdd hJScale hJNorm (a i) (a i) (c i)
        (Metric.ball (x₀ i) (r i)) Metric.isOpen_ball hBase s (fun k x => w k x)
        hLocal hPartials (ψ i) hψ hSupp hCompact hPullback
    refine ⟨s₀, j₀, hValue, hClosed.mem_of_tendsto hLimit ?_⟩
    exact Filter.Eventually.of_forall fun m =>
      hSmoothGraph (σ m) (sn m) (jn m) (hSmooth m).1 (hSmooth m).2.1
  obtain ⟨zero, hZero, hZeroValue⟩ := hSScale 0 s
  exact glue_cutoff_domain G s hSAdd
    ⟨zero, by simpa only [zero_smul] using hZero,
      by simpa only [zero_smul] using hZeroValue⟩ ψ hUnity hPatch

run_cmd recordBoundary "PLUS_EXACT_MAXIMAL_DIRAC_DOMAIN_END"

theorem twistedMinus_native_maximal_dirac_in_weak_covariant_domain :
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
let V := TwistedMinus E;
let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let μS := S4RoundVolume.roundVolume;
let Sec := Quotient (roundL2SectionSetoid V);
let Jet := Quotient (roundJetSetoid V TensorModel);
∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
  [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet] [CompleteSpace Jet],
letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
∀ (N : ℕ),
  let Ambient := EuclideanSpace ℂ (Fin N);
  ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] Ambient) (J : (p : S4) → Ambient →ₗ[ℂ] V p),
  (∀ (p : S4) (z : V p), J p (I p z) = z) →
  Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
  Continuous (fun y : S4 × Ambient => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
  let X := fun (p : S4) (i : Fin 5) =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
  let qS := fun s : RoundL2Raw V => Quotient.mk (roundL2SectionSetoid V) s;
  let qJ := fun j : RoundJetRaw V TensorModel => Quotient.mk (roundJetSetoid V TensorModel) j;
  (∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V,
    qS a = qS r + qS t ∧ ∀ᵐ p ∂μS, a.1 p = r.1 p + t.1 p) →
  (∀ (b : ℂ) (r : RoundL2Raw V), ∃ a : RoundL2Raw V,
    qS a = b • qS r ∧ ∀ᵐ p ∂μS, a.1 p = b • r.1 p) →
  (∀ r : RoundL2Raw V, ‖qS r‖ ^ 2 = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂μS) →
  (∀ r t : RoundJetRaw V TensorModel, ∃ a : RoundJetRaw V TensorModel,
    qJ a = qJ r + qJ t ∧ ∀ᵐ p ∂μS, ∀ v : TangentSpace (𝓡 4) p,
      a.1 p v = r.1 p v + t.1 p v) →
  (∀ (b : ℂ) (r : RoundJetRaw V TensorModel), ∃ a : RoundJetRaw V TensorModel,
    qJ a = b • qJ r ∧ ∀ᵐ p ∂μS, ∀ v : TangentSpace (𝓡 4) p, a.1 p v = b • r.1 p v) →
  (∀ r : RoundJetRaw V TensorModel, ‖qJ r‖ ^ 2 =
    ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i)‖ ^ 2 ∂μS) →
  ∀ (ev : Fin 5 → Jet →L[ℂ] Sec),
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    IsClosed (G : Set (Sec × Jet)) →
    (∀ (σ : (p : S4) → V p) (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ p)) →
      (∀ p : S4, s.1 p = σ p ∧ j.1 p = D σ p) → (qS s, qJ j) ∈ G) →
    ∀ (s : RoundL2Raw V) (t : RoundL2Raw (TwistedPlus E)),
      (∀ η : (p : S4) → TwistedPlus E p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μS ∧
        Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p)) μS ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μS) =
          ∫ p : S4, inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p) ∂μS) →
      ∃ j : Jet, (qS s, j) ∈ G := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric V D μS Sec Jet gS gJ instS instJ instComplete
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro N Ambient I J hJI hI hJ X qS qJ hSAdd hSScale hSNorm hJAdd hJScale hJNorm
    ev G hClosed hSmoothGraph s t hWeak
  classical
  let localCoordinates (a : S4) (c : Bool) (x : E4) : Coordinates :=
    WithLp.toLp 2 (fun k : Fin 2 × Fin 2 =>
      inner ℂ
        (((S4LocalTwistedCharts.minusChart a).symmL ℂ (sphereMap c x)
          (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E a k.2 (sphereMap c x)))
        (s.1 (sphereMap c x)))
  let Regular (a : S4) (c : Bool) (x₀ : E4) (r : ℝ) : Prop :=
    HasLocalPartials (localCoordinates a c) (Metric.ball x₀ r)
  have hRegular (a : S4) (c : Bool) (x₀ : E4)
      (hx : sphereMap c x₀ ∈ S4LocalTwistedCharts.plusBase E a a ∩
        S4LocalTwistedCharts.minusBase E a a) :
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ sphereMap c ⁻¹'
        (S4LocalTwistedCharts.plusBase E a a ∩ S4LocalTwistedCharts.minusBase E a a) ∧
        Regular a c x₀ r := by
    obtain ⟨P, Q, L, M, _, _, _, _, _, _, _, _, _, _, hRaw, hRadius⟩ :=
      S4NativeWeakDiracLocalH1.native_original_weak_dirac_local_h1_both_chiralities
        E A hA hComplex hMetric a a c
    obtain ⟨r, hr, hBall, hPlus, hMinus⟩ := hRadius x₀ hx
    obtain ⟨w, _, hw⟩ := hMinus s t hWeak
    have hInput := (hRaw.2 s t hWeak).1
    refine ⟨r, hr, hBall, w, ?_, hw⟩
    intro i K hK hKBall
    exact ⟨(hInput K hK (hKBall.trans (Metric.ball_subset_closedBall.trans hBall))).1,
      MemLp.mono_measure Measure.restrict_le_self (Lp.memLp (w i))⟩
  obtain ⟨n, a, c, x₀, r, ψ, hData, _, hUnity, _⟩ :=
    S4NativeRegularityBallSquaredPartition.exists_native_regular_ball_squared_partition E Regular hRegular
  have hPatch (i : Fin n) : ∃ (r₀ : RoundL2Raw V) (j₀ : Jet),
      (∀ p : S4, r₀.1 p = (ψ i p ^ 2) • s.1 p) ∧ (qS r₀, j₀) ∈ G := by
    obtain ⟨_, hBall, hReg, hψ, hSupp, _, hCompact, hPullback⟩ := hData i
    obtain ⟨w, hLocal, hPartials⟩ := hReg
    have hBase : Metric.ball (x₀ i) (r i) ⊆ sphereMap (c i) ⁻¹'
        S4LocalTwistedCharts.minusBase E (a i) (a i) := by
      intro x hx
      exact (hBall (Metric.ball_subset_closedBall hx)).2
    obtain ⟨s₀, j₀, σ, sn, jn, hValue, hSmooth, hLimit⟩ :=
      @S4NativeLocalCutoffGraphLimit.twistedMinus_native_local_cutoff_closed_graph_limit
        E A hA hComplex hMetric gS gJ instS instJ instComplete N I J hJI hI hJ
        hSAdd hSScale hSNorm hJAdd hJScale hJNorm (a i) (a i) (c i)
        (Metric.ball (x₀ i) (r i)) Metric.isOpen_ball hBase s (fun k x => w k x)
        hLocal hPartials (ψ i) hψ hSupp hCompact hPullback
    refine ⟨s₀, j₀, hValue, hClosed.mem_of_tendsto hLimit ?_⟩
    exact Filter.Eventually.of_forall fun m =>
      hSmoothGraph (σ m) (sn m) (jn m) (hSmooth m).1 (hSmooth m).2.1
  obtain ⟨zero, hZero, hZeroValue⟩ := hSScale 0 s
  exact glue_cutoff_domain G s hSAdd
    ⟨zero, by simpa only [zero_smul] using hZero,
      by simpa only [zero_smul] using hZeroValue⟩ ψ hUnity hPatch

run_cmd recordBoundary "MINUS_EXACT_MAXIMAL_DIRAC_DOMAIN_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeMaximalDiracCovariantDomain
