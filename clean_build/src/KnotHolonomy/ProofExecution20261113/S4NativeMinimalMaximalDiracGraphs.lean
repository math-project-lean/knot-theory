import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph
import KnotHolonomy.ProofExecution20261113.S4TwistedComplexDiracGreen
import KnotHolonomy.ProofExecution20261113.S4NativeMaximalDiracCovariantDomain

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
open scoped _root_.Topology Bundle Filter ComplexConjugate
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4NativeMinimalMaximalDiracGraphs

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B368:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev volumeS : Measure S4 := S4RoundVolume.roundVolume

section RawTests

variable {V W : S4 → Type u}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedAddCommGroup (W p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel W)]

private abbrev Sec (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] :=
  Quotient (roundL2SectionSetoid V)

private abbrev sectionClass (s : RoundL2Raw V) : Sec V :=
  Quotient.mk (roundL2SectionSetoid V) s

private theorem integrable_raw_pair [∀ p, InnerProductSpace ℂ (V p)] {N : ℕ}
    (I : (p : S4) → V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (encode : Sec V → Lp (EuclideanSpace ℂ (Fin N)) 2 volumeS)
    (hEncode : ∀ s : RoundL2Raw V,
      (fun p : S4 => encode (sectionClass s) p) =ᵐ[volumeS] fun p : S4 => I p (s.1 p))
    (s t : RoundL2Raw V) :
    Integrable (fun p : S4 => inner ℂ (s.1 p) (t.1 p)) volumeS := by
  apply (L2.integrable_inner (𝕜 := ℂ) (encode (sectionClass s))
    (encode (sectionClass t))).congr
  filter_upwards [hEncode s, hEncode t] with p hp hq
  change inner ℂ (encode (sectionClass s) p) (encode (sectionClass t) p) = _
  rw [hp, hq]
  exact (I p).inner_map_map _ _

omit [TopologicalSpace (Bundle.TotalSpace TensorModel V)] in
private theorem swap_inner_integral [∀ p, InnerProductSpace ℂ (V p)]
    (s t : (p : S4) → V p) :
    (∫ p : S4, inner ℂ (t p) (s p) ∂volumeS) =
      star (∫ p : S4, inner ℂ (s p) (t p) ∂volumeS) := by
  calc
    _ = ∫ p : S4, star (inner ℂ (s p) (t p)) ∂volumeS := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => (inner_conj_symm (𝕜 := ℂ) (t p) (s p)).symm
    _ = _ := integral_conj

variable [gV : NormedAddCommGroup (Sec V)] [gW : NormedAddCommGroup (Sec W)]
  [InnerProductSpace ℂ (Sec V)] [InnerProductSpace ℂ (Sec W)]

private def hilbertTests (smooth : ((p : S4) → W p) → Prop)
    (opp : ((p : S4) → W p) → (p : S4) → V p) : Set (Sec V × Sec W) :=
  {x | ∀ (τ : RoundL2Raw W), smooth τ.1 → ∀ r : RoundL2Raw V,
    (∀ᵐ p ∂volumeS, r.1 p = opp τ.1 p) →
    inner ℂ (sectionClass τ) x.2 = inner ℂ (sectionClass r) x.1}

private theorem hilbertTests_closed (smooth : ((p : S4) → W p) → Prop)
    (opp : ((p : S4) → W p) → (p : S4) → V p) :
    letI : TopologicalSpace (Sec V) := gV.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace (Sec W) := gW.toMetricSpace.toUniformSpace.toTopologicalSpace;
    IsClosed (hilbertTests smooth opp) := by
  letI : TopologicalSpace (Sec V) := gV.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Sec W) := gW.toMetricSpace.toUniformSpace.toTopologicalSpace
  have hEq : hilbertTests smooth opp =
      ⋂ (τ : RoundL2Raw W), ⋂ (_ : smooth τ.1), ⋂ (r : RoundL2Raw V),
        ⋂ (_ : ∀ᵐ p ∂volumeS, r.1 p = opp τ.1 p),
          {x : Sec V × Sec W | inner ℂ (sectionClass τ) x.2 = inner ℂ (sectionClass r) x.1} := by
    ext x
    simp only [hilbertTests, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun τ => isClosed_iInter fun _ =>
    isClosed_iInter fun r => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)

private theorem hilbertTests_unique (smooth : ((p : S4) → W p) → Prop)
    (opp : ((p : S4) → W p) → (p : S4) → V p)
    (hDense : @Dense (Sec W) gW.toMetricSpace.toUniformSpace.toTopologicalSpace
      {y : Sec W | ∃ τ : RoundL2Raw W, smooth τ.1 ∧ y = sectionClass τ})
    (hRep : ∀ τ : RoundL2Raw W, smooth τ.1 → ∃ r : RoundL2Raw V,
      ∀ᵐ p ∂volumeS, r.1 p = opp τ.1 p)
    {x y : Sec V × Sec W} (hx : x ∈ hilbertTests smooth opp)
    (hy : y ∈ hilbertTests smooth opp) (hIn : x.1 = y.1) :
    x.2 = y.2 := by
  letI : TopologicalSpace (Sec W) := gW.toMetricSpace.toUniformSpace.toTopologicalSpace
  let eqSet : Set (Sec W) := {z | inner ℂ z x.2 = inner ℂ z y.2}
  have hClosed : IsClosed eqSet :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hSubset : {z : Sec W | ∃ τ : RoundL2Raw W, smooth τ.1 ∧ z = sectionClass τ} ⊆ eqSet := by
    rintro z ⟨τ, hτ, rfl⟩
    obtain ⟨r, hr⟩ := hRep τ hτ
    exact (hx τ hτ r hr).trans ((congrArg (inner ℂ (sectionClass r)) hIn).trans (hy τ hτ r hr).symm)
  apply ext_inner_left (𝕜 := ℂ)
  intro z
  exact closure_minimal hSubset hClosed (hDense z)

private theorem raw_tests_eq_hilbertTests
    [∀ p, InnerProductSpace ℂ (V p)] [∀ p, InnerProductSpace ℂ (W p)]
    (smooth : ((p : S4) → W p) → Prop)
    (opp : ((p : S4) → W p) → (p : S4) → V p)
    (hRaw : ∀ η : (p : S4) → W p, smooth η → ∃ τ : RoundL2Raw W, τ.1 = η)
    (hRep : ∀ τ : RoundL2Raw W, smooth τ.1 → ∃ r : RoundL2Raw V,
      ∀ᵐ p ∂volumeS, r.1 p = opp τ.1 p)
    (hIntS : ∀ r s : RoundL2Raw V, Integrable (fun p : S4 => inner ℂ (r.1 p) (s.1 p)) volumeS)
    (hIntO : ∀ τ t : RoundL2Raw W, Integrable (fun p : S4 => inner ℂ (τ.1 p) (t.1 p)) volumeS)
    (hInnerS : ∀ r s : RoundL2Raw V, inner ℂ (sectionClass r) (sectionClass s) =
      ∫ p : S4, inner ℂ (r.1 p) (s.1 p) ∂volumeS)
    (hInnerO : ∀ τ t : RoundL2Raw W, inner ℂ (sectionClass τ) (sectionClass t) =
      ∫ p : S4, inner ℂ (τ.1 p) (t.1 p) ∂volumeS) :
    {x : Sec V × Sec W | ∃ (s : RoundL2Raw V) (t : RoundL2Raw W),
      x = (sectionClass s, sectionClass t) ∧
      ∀ η : (p : S4) → W p, smooth η →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) volumeS ∧
        Integrable (fun p : S4 => inner ℂ (opp η p) (s.1 p)) volumeS ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂volumeS) =
          ∫ p : S4, inner ℂ (opp η p) (s.1 p) ∂volumeS} = hilbertTests smooth opp := by
  ext x
  constructor
  · rintro ⟨s, t, rfl, h⟩ τ hτ r hr
    rw [hInnerO, hInnerS]
    apply (h τ.1 hτ).2.2.trans
    apply integral_congr_ae
    filter_upwards [hr] with p hp
    rw [hp]
  · intro hx
    obtain ⟨s, hs⟩ := Quotient.exists_rep x.1
    obtain ⟨t, ht⟩ := Quotient.exists_rep x.2
    change sectionClass s = x.1 at hs
    change sectionClass t = x.2 at ht
    refine ⟨s, t, Prod.ext hs.symm ht.symm, ?_⟩
    intro η hη
    obtain ⟨τ, hτ⟩ := hRaw η hη
    rw [← hτ] at hη ⊢
    obtain ⟨r, hr⟩ := hRep τ hη
    have hPair : (fun p : S4 => inner ℂ (r.1 p) (s.1 p)) =ᵐ[volumeS]
        (fun p : S4 => inner ℂ (opp τ.1 p) (s.1 p)) := by
      filter_upwards [hr] with p hp
      rw [hp]
    have h := hx τ hη r hr
    rw [← hs, ← ht, hInnerO, hInnerS] at h
    exact ⟨hIntO τ t, (hIntS r s).congr hPair, h.trans (integral_congr_ae hPair)⟩

end RawTests

run_cmd recordBoundary "HILBERT_TESTS_AND_NATIVE_RAW_PAIRING_END"

private theorem close_graphs {H K L : Type*} [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace L] (core G : Set (H × L)) (smooth weak : Set (H × K))
    (C : L → K) (hC : Continuous C) (hCore : closure core = G)
    (hClosed : IsClosed weak) (hSmooth : smooth ⊆ weak)
    (hMap : ∀ z ∈ core, (z.1, C z.2) ∈ smooth)
    (hDomain : ∀ x ∈ weak, ∃ j : L, (x.1, j) ∈ G)
    (hUnique : ∀ x ∈ weak, ∀ y ∈ weak, x.1 = y.1 → x.2 = y.2) :
    let sobolev : Set (H × K) := {x | ∃ j : L, (x.1, j) ∈ G ∧ C j = x.2}
    closure smooth = sobolev ∧ weak = sobolev ∧ IsClosed sobolev := by
  intro sobolev
  have hClosureWeak : closure smooth ⊆ weak := closure_minimal hSmooth hClosed
  have hSobolevClosure : sobolev ⊆ closure smooth := by
    rintro x ⟨j, hj, hout⟩
    let F : H × L → H × K := fun z => (z.1, C z.2)
    have hF : Continuous F := continuous_fst.prodMk (hC.comp continuous_snd)
    have hj' : (x.1, j) ∈ closure core := by rwa [hCore]
    have hImage : F (x.1, j) ∈ closure (F '' core) :=
      image_closure_subset_closure_image hF ⟨(x.1, j), hj', rfl⟩
    have hRange : F '' core ⊆ smooth := by
      rintro _ ⟨z, hz, rfl⟩
      exact hMap z hz
    have hx : F (x.1, j) = x := Prod.ext rfl hout
    exact hx ▸ closure_mono hRange hImage
  have hWeakSobolev : weak ⊆ sobolev := by
    intro x hx
    obtain ⟨j, hj⟩ := hDomain x hx
    have hS : (x.1, C j) ∈ sobolev := ⟨j, hj, rfl⟩
    have hW : (x.1, C j) ∈ weak := hClosureWeak (hSobolevClosure hS)
    exact ⟨j, hj, (hUnique x hx (x.1, C j) hW rfl).symm⟩
  have hEq : weak = sobolev :=
    Subset.antisymm hWeakSobolev (hSobolevClosure.trans hClosureWeak)
  exact ⟨Subset.antisymm (hClosureWeak.trans hWeakSobolev) hSobolevClosure,
    hEq, hEq ▸ hClosed⟩

run_cmd recordBoundary "ABSTRACT_GRAPH_CLOSURE_END"

theorem twistedPlus_native_minimal_maximal_dirac_graphs :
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
let W := TwistedMinus E;
let Out := Quotient (roundL2SectionSetoid W);
let Jet := Quotient (roundJetSetoid V TensorModel);
∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet] [gO : NormedAddCommGroup Out]
  [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet] [InnerProductSpace ℂ Out] [CompleteSpace Jet],
letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
letI : TopologicalSpace Out := gO.toMetricSpace.toUniformSpace.toTopologicalSpace;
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
  ∀ (Iout : (p : S4) → W p →ₗᵢ[ℂ] Ambient)
    (encS : Sec → Lp Ambient 2 μS) (encO : Out → Lp Ambient 2 μS)
    (ev : Fin 5 → Jet →L[ℂ] Sec) (C : Jet →L[ℂ] Out),
    let qO := Quotient.mk (roundL2SectionSetoid W);
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    let smoothS := fun (s : RoundL2Raw V) =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p));
    let smoothO := fun (t : RoundL2Raw W) =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p));
    let smoothG : Set (Sec × Jet) := {x | ∃ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      smoothS s ∧ (∀ p : S4, j.1 p = D s.1 p) ∧ x = (qS s, qJ j)};
    (∀ s : RoundL2Raw V, (fun p : S4 => encS (qS s) p) =ᵐ[μS] (fun p : S4 => I p (s.1 p))) →
    (∀ t : RoundL2Raw W, (fun p : S4 => encO (qO t) p) =ᵐ[μS] (fun p : S4 => Iout p (t.1 p))) →
    (∀ s t : RoundL2Raw V, inner ℂ (qS s) (qS t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μS) →
    (∀ s t : RoundL2Raw W, inner ℂ (qO s) (qO t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μS) →
    closure smoothG = (G : Set (Sec × Jet)) →
    Dense {y : Out | ∃ τ : RoundL2Raw W, smoothO τ ∧ y = qO τ} →
    (∀ τ : RoundL2Raw W, smoothO τ → ∃ r : RoundL2Raw V,
      ∀ᵐ p ∂μS, r.1 p = S4TwistedDirac.diracMinus E A τ.1 p) →
    (∀ j : RoundJetRaw V TensorModel, ∃ t : RoundL2Raw W,
      C (qJ j) = qO t ∧
      ∀ᵐ p ∂μS, t.1 p = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p)) →
    let smoothDirac : Set (Sec × Out) := {x | ∃ (s : RoundL2Raw V) (t : RoundL2Raw W),
      smoothS s ∧ (∀ᵐ p ∂μS, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qS s, qO t)};
    let maximalDirac : Set (Sec × Out) := {x | ∃ (s : RoundL2Raw V) (t : RoundL2Raw W),
      x = (qS s, qO t) ∧
      ∀ η : (p : S4) → W p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μS ∧
        Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p)) μS ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μS) =
          ∫ p : S4, inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p) ∂μS};
    let sobolevDirac : Set (Sec × Out) := {x | ∃ j : Jet, (x.1, j) ∈ G ∧ C j = x.2};
    closure smoothDirac = sobolevDirac ∧
    maximalDirac = sobolevDirac ∧ IsClosed sobolevDirac := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric V D μS Sec W Out Jet gS gJ gO instS instJ instO instComplete
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Out := gO.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro N Ambient I J hJI hI hJ X qS qJ hSAdd hSScale hSNorm hJAdd hJScale hJNorm
    Iout encS encO ev C qO G smoothS smoothO smoothG hEncS hEncO hInnerS hInnerO
    hCore hDense hOppMeas hC smoothDirac maximalDirac sobolevDirac
  let smoothOpp (σ : (p : S4) → W p) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p))
  let opposite := S4TwistedDirac.diracMinus E A
  have hRaw (η : (p : S4) → W p) (hη : smoothOpp η) :
      ∃ τ : RoundL2Raw W, τ.1 = η := by
    obtain ⟨τ, _, hτ, _⟩ :=
      (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
        E A hA hComplex).2 η hη
    exact ⟨τ, funext hτ⟩
  have hTestEq : maximalDirac = hilbertTests smoothOpp opposite :=
    raw_tests_eq_hilbertTests smoothOpp opposite hRaw hOppMeas
      (integrable_raw_pair I encS hEncS) (integrable_raw_pair Iout encO hEncO)
      hInnerS hInnerO
  have hSmoothTest : smoothDirac ⊆ hilbertTests smoothOpp opposite := by
    rintro _ ⟨s, t, hSmoothS, ht, rfl⟩ τ hτ r hr
    change inner ℂ (qO τ) (qO t) = inner ℂ (qS r) (qS s)
    rw [hInnerO, hInnerS]
    have hGreen := (S4TwistedComplexDiracGreen.original_round_complex_chiral_dirac_green
      E A hA hComplex hMetric s.1 τ.1 hSmoothS hτ).2.2
    have hGreenOriented :
        (∫ p : S4, inner ℂ (τ.1 p) (S4TwistedDirac.diracPlus E A s.1 p) ∂μS) =
          ∫ p : S4, inner ℂ (opposite τ.1 p) (s.1 p) ∂μS := by
      calc
        _ = star (∫ p : S4, inner ℂ (S4TwistedDirac.diracPlus E A s.1 p) (τ.1 p) ∂μS) :=
          swap_inner_integral (V := W) (S4TwistedDirac.diracPlus E A s.1) τ.1
        _ = star (∫ p : S4, inner ℂ (s.1 p) (opposite τ.1 p) ∂μS) :=
          congrArg (star : ℂ → ℂ) hGreen
        _ = _ := (swap_inner_integral (V := V) s.1 (opposite τ.1)).symm
    calc
      _ = ∫ p : S4, inner ℂ (τ.1 p) (S4TwistedDirac.diracPlus E A s.1 p) ∂μS := by
        apply integral_congr_ae
        filter_upwards [ht] with p hp
        rw [hp]
      _ = ∫ p : S4, inner ℂ (opposite τ.1 p) (s.1 p) ∂μS := hGreenOriented
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hr] with p hp
        rw [hp]
  have hMap (z : Sec × Jet) (hz : z ∈ smoothG) : (z.1, C z.2) ∈ smoothDirac := by
    obtain ⟨s, j, hs, hj, rfl⟩ := hz
    obtain ⟨t, ht, hPointwise⟩ := hC j
    refine ⟨s, t, hs, ?_, Prod.ext rfl ht⟩
    filter_upwards [hPointwise] with p hp
    calc
      _ = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p) := hp
      _ = S4TwistedDiracContraction.cliffordContractPlus E p (D s.1 p) := by rw [hj p]
      _ = _ := (congrFun (congrFun (S4TwistedDirac.dirac_data_values.1 E A) s.1) p).symm
  have hClosedG : IsClosed (G : Set (Sec × Jet)) := hCore ▸ isClosed_closure
  have hSmoothG (σ : (p : S4) → V p) (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel)
      (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)))
      (hRep : ∀ p : S4, s.1 p = σ p ∧ j.1 p = D σ p) :
      (qS s, qJ j) ∈ G := by
    have hs : s.1 = σ := funext fun p => (hRep p).1
    have hSmoothPair : (qS s, qJ j) ∈ smoothG := by
      refine ⟨s, j, ?_, ?_, rfl⟩
      · change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p))
        rw [hs]
        exact hσ
      · intro p
        rw [hs]
        exact (hRep p).2
    have hClosurePair : (qS s, qJ j) ∈ closure smoothG := subset_closure hSmoothPair
    rw [hCore] at hClosurePair
    exact hClosurePair
  have hDomain (x : Sec × Out) (hx : x ∈ maximalDirac) : ∃ j : Jet, (x.1, j) ∈ G := by
    obtain ⟨s, t, rfl, hTest⟩ := hx
    exact @S4NativeMaximalDiracCovariantDomain.twistedPlus_native_maximal_dirac_in_weak_covariant_domain
      E A hA hComplex hMetric gS gJ instS instJ instComplete N I J hJI hI hJ
      hSAdd hSScale hSNorm hJAdd hJScale hJNorm ev hClosedG hSmoothG s t hTest
  have hClosed : IsClosed maximalDirac := hTestEq.symm ▸ hilbertTests_closed smoothOpp opposite
  have hSmoothWeak : smoothDirac ⊆ maximalDirac := hTestEq.symm ▸ hSmoothTest
  have hUnique (x : Sec × Out) (hx : x ∈ maximalDirac)
      (y : Sec × Out) (hy : y ∈ maximalDirac) (hin : x.1 = y.1) : x.2 = y.2 :=
    hilbertTests_unique smoothOpp opposite hDense hOppMeas (hTestEq ▸ hx) (hTestEq ▸ hy) hin
  exact close_graphs smoothG G smoothDirac maximalDirac C C.continuous hCore
    hClosed hSmoothWeak hMap hDomain hUnique

run_cmd recordBoundary "PLUS_EXACT_MINIMAL_MAXIMAL_GRAPH_END"

theorem twistedMinus_native_minimal_maximal_dirac_graphs :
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
let W := TwistedPlus E;
let Out := Quotient (roundL2SectionSetoid W);
let Jet := Quotient (roundJetSetoid V TensorModel);
∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet] [gO : NormedAddCommGroup Out]
  [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet] [InnerProductSpace ℂ Out] [CompleteSpace Jet],
letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
letI : TopologicalSpace Out := gO.toMetricSpace.toUniformSpace.toTopologicalSpace;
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
  ∀ (Iout : (p : S4) → W p →ₗᵢ[ℂ] Ambient)
    (encS : Sec → Lp Ambient 2 μS) (encO : Out → Lp Ambient 2 μS)
    (ev : Fin 5 → Jet →L[ℂ] Sec) (C : Jet →L[ℂ] Out),
    let qO := Quotient.mk (roundL2SectionSetoid W);
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    let smoothS := fun (s : RoundL2Raw V) =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p));
    let smoothO := fun (t : RoundL2Raw W) =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p));
    let smoothG : Set (Sec × Jet) := {x | ∃ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      smoothS s ∧ (∀ p : S4, j.1 p = D s.1 p) ∧ x = (qS s, qJ j)};
    (∀ s : RoundL2Raw V, (fun p : S4 => encS (qS s) p) =ᵐ[μS] (fun p : S4 => I p (s.1 p))) →
    (∀ t : RoundL2Raw W, (fun p : S4 => encO (qO t) p) =ᵐ[μS] (fun p : S4 => Iout p (t.1 p))) →
    (∀ s t : RoundL2Raw V, inner ℂ (qS s) (qS t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μS) →
    (∀ s t : RoundL2Raw W, inner ℂ (qO s) (qO t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μS) →
    closure smoothG = (G : Set (Sec × Jet)) →
    Dense {y : Out | ∃ τ : RoundL2Raw W, smoothO τ ∧ y = qO τ} →
    (∀ τ : RoundL2Raw W, smoothO τ → ∃ r : RoundL2Raw V,
      ∀ᵐ p ∂μS, r.1 p = S4TwistedDirac.diracPlus E A τ.1 p) →
    (∀ j : RoundJetRaw V TensorModel, ∃ t : RoundL2Raw W,
      C (qJ j) = qO t ∧
      ∀ᵐ p ∂μS, t.1 p = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p)) →
    let smoothDirac : Set (Sec × Out) := {x | ∃ (s : RoundL2Raw V) (t : RoundL2Raw W),
      smoothS s ∧ (∀ᵐ p ∂μS, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qS s, qO t)};
    let maximalDirac : Set (Sec × Out) := {x | ∃ (s : RoundL2Raw V) (t : RoundL2Raw W),
      x = (qS s, qO t) ∧
      ∀ η : (p : S4) → W p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μS ∧
        Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p)) μS ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μS) =
          ∫ p : S4, inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p) ∂μS};
    let sobolevDirac : Set (Sec × Out) := {x | ∃ j : Jet, (x.1, j) ∈ G ∧ C j = x.2};
    closure smoothDirac = sobolevDirac ∧
    maximalDirac = sobolevDirac ∧ IsClosed sobolevDirac := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric V D μS Sec W Out Jet gS gJ gO instS instJ instO instComplete
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Out := gO.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro N Ambient I J hJI hI hJ X qS qJ hSAdd hSScale hSNorm hJAdd hJScale hJNorm
    Iout encS encO ev C qO G smoothS smoothO smoothG hEncS hEncO hInnerS hInnerO
    hCore hDense hOppMeas hC smoothDirac maximalDirac sobolevDirac
  let smoothOpp (σ : (p : S4) → W p) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p))
  let opposite := S4TwistedDirac.diracPlus E A
  have hRaw (η : (p : S4) → W p) (hη : smoothOpp η) :
      ∃ τ : RoundL2Raw W, τ.1 = η := by
    obtain ⟨τ, _, hτ, _⟩ :=
      (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
        E A hA hComplex).1 η hη
    exact ⟨τ, funext hτ⟩
  have hTestEq : maximalDirac = hilbertTests smoothOpp opposite :=
    raw_tests_eq_hilbertTests smoothOpp opposite hRaw hOppMeas
      (integrable_raw_pair I encS hEncS) (integrable_raw_pair Iout encO hEncO)
      hInnerS hInnerO
  have hSmoothTest : smoothDirac ⊆ hilbertTests smoothOpp opposite := by
    rintro _ ⟨s, t, hSmoothS, ht, rfl⟩ τ hτ r hr
    change inner ℂ (qO τ) (qO t) = inner ℂ (qS r) (qS s)
    rw [hInnerO, hInnerS]
    have hGreen := (S4TwistedComplexDiracGreen.original_round_complex_chiral_dirac_green
      E A hA hComplex hMetric τ.1 s.1 hτ hSmoothS).2.2
    have hGreenOriented :
        (∫ p : S4, inner ℂ (τ.1 p) (S4TwistedDirac.diracMinus E A s.1 p) ∂μS) =
          ∫ p : S4, inner ℂ (opposite τ.1 p) (s.1 p) ∂μS := by
      exact hGreen.symm
    calc
      _ = ∫ p : S4, inner ℂ (τ.1 p) (S4TwistedDirac.diracMinus E A s.1 p) ∂μS := by
        apply integral_congr_ae
        filter_upwards [ht] with p hp
        rw [hp]
      _ = ∫ p : S4, inner ℂ (opposite τ.1 p) (s.1 p) ∂μS := hGreenOriented
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hr] with p hp
        rw [hp]
  have hMap (z : Sec × Jet) (hz : z ∈ smoothG) : (z.1, C z.2) ∈ smoothDirac := by
    obtain ⟨s, j, hs, hj, rfl⟩ := hz
    obtain ⟨t, ht, hPointwise⟩ := hC j
    refine ⟨s, t, hs, ?_, Prod.ext rfl ht⟩
    filter_upwards [hPointwise] with p hp
    calc
      _ = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p) := hp
      _ = S4TwistedDiracContraction.cliffordContractMinus E p (D s.1 p) := by rw [hj p]
      _ = _ := (congrFun (congrFun (S4TwistedDirac.dirac_data_values.2 E A) s.1) p).symm
  have hClosedG : IsClosed (G : Set (Sec × Jet)) := hCore ▸ isClosed_closure
  have hSmoothG (σ : (p : S4) → V p) (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel)
      (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)))
      (hRep : ∀ p : S4, s.1 p = σ p ∧ j.1 p = D σ p) :
      (qS s, qJ j) ∈ G := by
    have hs : s.1 = σ := funext fun p => (hRep p).1
    have hSmoothPair : (qS s, qJ j) ∈ smoothG := by
      refine ⟨s, j, ?_, ?_, rfl⟩
      · change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p))
        rw [hs]
        exact hσ
      · intro p
        rw [hs]
        exact (hRep p).2
    have hClosurePair : (qS s, qJ j) ∈ closure smoothG := subset_closure hSmoothPair
    rw [hCore] at hClosurePair
    exact hClosurePair
  have hDomain (x : Sec × Out) (hx : x ∈ maximalDirac) : ∃ j : Jet, (x.1, j) ∈ G := by
    obtain ⟨s, t, rfl, hTest⟩ := hx
    exact @S4NativeMaximalDiracCovariantDomain.twistedMinus_native_maximal_dirac_in_weak_covariant_domain
      E A hA hComplex hMetric gS gJ instS instJ instComplete N I J hJI hI hJ
      hSAdd hSScale hSNorm hJAdd hJScale hJNorm ev hClosedG hSmoothG s t hTest
  have hClosed : IsClosed maximalDirac := hTestEq.symm ▸ hilbertTests_closed smoothOpp opposite
  have hSmoothWeak : smoothDirac ⊆ maximalDirac := hTestEq.symm ▸ hSmoothTest
  have hUnique (x : Sec × Out) (hx : x ∈ maximalDirac)
      (y : Sec × Out) (hy : y ∈ maximalDirac) (hin : x.1 = y.1) : x.2 = y.2 :=
    hilbertTests_unique smoothOpp opposite hDense hOppMeas (hTestEq ▸ hx) (hTestEq ▸ hy) hin
  exact close_graphs smoothG G smoothDirac maximalDirac C C.continuous hCore
    hClosed hSmoothWeak hMap hDomain hUnique

run_cmd recordBoundary "MINUS_EXACT_MINIMAL_MAXIMAL_GRAPH_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeMinimalMaximalDiracGraphs
