import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4TwistedProjectedCovariantIntegrationByParts
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph
import KnotHolonomy.ProofExecution20261113.S4RoundDivergenceOfProjectedCoefficients
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Bundle Manifold Module Function MeasureTheory Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4NativeRoundL2Quotient S4NativeMeasuredJetQuotient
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

namespace KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantArbitraryTests

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B258:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_455cf4b80806_B258_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B258" then
    IO.FS.withFile "B258_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev T (p : S4) := TangentSpace (𝓡 4) p
private abbrev μ := S4RoundVolume.roundVolume

private abbrev X (p : S4) (i : Fin 5) : T p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private abbrev radial (p : S4) (i : Fin 5) : ℝ :=
  inner ℝ (p : E5) (EuclideanSpace.single i (1 : ℝ))

private abbrev coeff (Y : (p : S4) → T p) (i : Fin 5) (p : S4) : ℝ :=
  roundInner p (X p i) (Y p)

private abbrev coeffDerivative (Y : (p : S4) → T p) (i : Fin 5) (p : S4) : ℝ :=
  mvfderiv (𝓡 4) (coeff Y i) p (X p i)

section Fiberwise

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
variable [VectorBundle ℝ TensorModel V]

private abbrev SmoothSection (s : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (s p))

private abbrev SmoothTangent (Y : (p : S4) → T p) : Prop :=
  ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun p : S4 => Bundle.TotalSpace.mk' E4 p (Y p))

private abbrev componentAdjoint (D : CovariantDerivative (𝓡 4) TensorModel V)
    (i : Fin 5) (t : (p : S4) → V p) (p : S4) : V p :=
  (4 * radial p i) • t p - D t p (X p i)

private abbrev arbitraryAdjoint (D : CovariantDerivative (𝓡 4) TensorModel V)
    (Y : (p : S4) → T p) (t : (p : S4) → V p) (p : S4) : V p :=
  (-S4RoundWeightedDivergence.roundDivergence Y p) • t p - D t p (Y p)

private abbrev weighted (Y : (p : S4) → T p) (t : (p : S4) → V p)
    (i : Fin 5) (p : S4) : V p :=
  coeff Y i p • t p

private theorem sum_component_adjoints (D : CovariantDerivative (𝓡 4) TensorModel V)
    (Y : (p : S4) → T p) (t : (p : S4) → V p) (ht : SmoothSection t)
    (hf : ∀ i : Fin 5, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coeff Y i))
    (p : S4) (hRecon : (∑ i : Fin 5, coeff Y i p • X p i) = Y p)
    (hDiv : S4RoundWeightedDivergence.roundDivergence Y p =
      ∑ i : Fin 5, (coeffDerivative Y i p - 4 * radial p i * coeff Y i p)) :
    (∑ i : Fin 5, componentAdjoint D i (weighted Y t i) p) =
      arbitraryAdjoint D Y t p := by
  have hLeibniz (i : Fin 5) :
      D (weighted Y t i) p (X p i) =
        coeff Y i p • D t p (X p i) + coeffDerivative Y i p • t p := by
    have hd := D.isCovariantDerivativeOnUniv.leibniz (σ := t) (g := coeff Y i) (x := p)
      ((ht.mdifferentiable (by simp)) p) (((hf i).mdifferentiable (by simp)) p)
    exact congrArg (fun L : T p →L[ℝ] V p => L (X p i)) hd
  have hSumD : (∑ i : Fin 5, coeff Y i p • D t p (X p i)) = D t p (Y p) := by
    calc
      (∑ i : Fin 5, coeff Y i p • D t p (X p i)) =
          D t p (∑ i : Fin 5, coeff Y i p • X p i) := by
        simp only [map_sum, map_smul]
      _ = _ := congrArg (fun z : T p => D t p z) hRecon
  have hSumCoeff : (∑ i : Fin 5, (4 * radial p i * coeff Y i p - coeffDerivative Y i p)) =
      -S4RoundWeightedDivergence.roundDivergence Y p := by
    rw [hDiv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun _ _ => (neg_sub _ _).symm)
  calc
    (∑ i : Fin 5, componentAdjoint D i (weighted Y t i) p) =
      ∑ i : Fin 5, ((4 * radial p i * coeff Y i p - coeffDerivative Y i p) • t p -
        coeff Y i p • D t p (X p i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change (4 * radial p i) • (coeff Y i p • t p) - D (weighted Y t i) p (X p i) = _
      rw [hLeibniz i, smul_smul, sub_smul]
      abel
    _ = arbitraryAdjoint D Y t p := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hSumCoeff, hSumD] <;> rfl

variable [∀ p, InnerProductSpace ℂ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]

private theorem sum_component_pairings
    (Y : (p : S4) → T p) (t : (p : S4) → V p) (p : S4)
    (L : T p →L[ℝ] V p) (hRecon : (∑ i : Fin 5, coeff Y i p • X p i) = Y p) :
    inner ℂ (L (Y p)) (t p) =
      ∑ i : Fin 5, inner ℂ (L (X p i)) (weighted Y t i p) := by
  calc
    inner ℂ (L (Y p)) (t p) =
        ∑ i : Fin 5, inner ℂ (coeff Y i p • L (X p i)) (t p) := by
      rw [← hRecon]
      simp only [map_sum, map_smul, sum_inner]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change inner ℂ (coeff Y i p • L (X p i)) (t p) =
        inner ℂ (L (X p i)) (coeff Y i p • t p)
      rw [← algebraMap_smul ℂ (coeff Y i p) (L (X p i)), ← algebraMap_smul ℂ (coeff Y i p) (t p)]
      exact (inner_smul_real_left (𝕜 := ℂ) (L (X p i)) (t p) (coeff Y i p)).trans
        (inner_smul_real_right (𝕜 := ℂ) (L (X p i)) (t p) (coeff Y i p)).symm

run_cmd recordBoundary "POINTWISE_ADJOINT_AND_PAIRING_SUMS_END"

private abbrev Sec (V : S4 → Type u)
    [∀ p, Norm (V p)] [TopologicalSpace (Bundle.TotalSpace TensorModel V)] :=
  Quotient (roundL2SectionSetoid V)

private abbrev Jet (V : S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
    [VectorBundle ℝ TensorModel V] := Quotient (roundJetSetoid V TensorModel)
private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev RawWitnesses (V : S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] : Prop :=
  ∀ (t : (p : S4) → V p), SmoothSection t →
    ∃ tRaw : RoundL2Raw V, ∀ p : S4, tRaw.1 p = t p

private abbrev SmoothComponentAdjoints
    (D : CovariantDerivative (𝓡 4) TensorModel V) : Prop :=
  ∀ (i : Fin 5) (t : (p : S4) → V p), SmoothSection t →
    SmoothSection (componentAdjoint D i t)

private theorem integrable_raw_pair {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (encode : Sec V → Lp (Coordinates n) 2 μ)
    (hEncode : ∀ s : RoundL2Raw V,
      (fun p : S4 => encode (Quotient.mk (roundL2SectionSetoid V) s) p) =ᵐ[μ]
        fun p : S4 => I p (s.1 p))
    (s t : RoundL2Raw V) :
    Integrable (fun p : S4 => inner ℂ (s.1 p) (t.1 p)) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ)
    (encode (Quotient.mk (roundL2SectionSetoid V) s))
    (encode (Quotient.mk (roundL2SectionSetoid V) t))).congr
  filter_upwards [hEncode s, hEncode t] with p hp hq
  change inner ℂ (encode (Quotient.mk (roundL2SectionSetoid V) s) p)
    (encode (Quotient.mk (roundL2SectionSetoid V) t) p) = _
  rw [hp, hq]
  exact (I p).inner_map_map _ _

run_cmd recordBoundary "ENCODED_NATIVE_PAIR_INTEGRABLE_END"

set_option linter.style.haveILetI false in
private theorem arbitrary_tests
    (D : CovariantDerivative (𝓡 4) TensorModel V)
    (hRaw : RawWitnesses V) (hAdjoint : SmoothComponentAdjoints D) :
    ∀ [gS : NormedAddCommGroup (Sec V)] [gJ : NormedAddCommGroup (Jet V)]
      [InnerProductSpace ℂ (Sec V)] [InnerProductSpace ℂ (Jet V)],
    letI : TopologicalSpace (Sec V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (Jet V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
    ∀ (n : ℕ) (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
      (encode : Sec V → Lp (Coordinates n) 2 μ)
      (ev : Fin 5 → Jet V →L[ℂ] Sec V),
    (∀ s : RoundL2Raw V,
      (fun p : S4 => encode (Quotient.mk (roundL2SectionSetoid V) s) p) =ᵐ[μ]
        fun p : S4 => I p (s.1 p)) →
    (∀ s t : RoundL2Raw V,
      inner ℂ (Quotient.mk (roundL2SectionSetoid V) s)
        (Quotient.mk (roundL2SectionSetoid V) t) =
          ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
    (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
      ev i (Quotient.mk (roundJetSetoid V TensorModel) j) =
        Quotient.mk (roundL2SectionSetoid V) s ∧
      ∀ᵐ p ∂μ, s.1 p = j.1 p (X p i)) →
    ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈
        S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev →
    ∀ (Y : (p : S4) → T p) (t : (p : S4) → V p), SmoothTangent Y → SmoothSection t →
      Integrable (fun p : S4 => inner ℂ (j.1 p (Y p)) (t p)) μ ∧
      Integrable (fun p : S4 => inner ℂ (s.1 p) (arbitraryAdjoint D Y t p)) μ ∧
      (∫ p : S4, inner ℂ (j.1 p (Y p)) (t p) ∂μ) =
        ∫ p : S4, inner ℂ (s.1 p) (arbitraryAdjoint D Y t p) ∂μ := by
  intro gS gJ _ _
  letI : TopologicalSpace (Sec V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Jet V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro n I encode ev hEncode hPair hEval s j hGraph Y t hY ht
  have hCoeffs := S4RoundDivergenceOfProjectedCoefficients.round_divergence_projected_coefficient_laws Y hY
  have hf : ∀ i : Fin 5, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coeff Y i) := hCoeffs.1
  have hRecon (p : S4) : (∑ i : Fin 5, coeff Y i p • X p i) = Y p := (hCoeffs.2.1 p).1
  have hDiv (p : S4) : S4RoundWeightedDivergence.roundDivergence Y p =
      ∑ i : Fin 5, (coeffDerivative Y i p - 4 * radial p i * coeff Y i p) :=
    hCoeffs.2.2.2 p
  have htWeighted (i : Fin 5) : SmoothSection (weighted Y t i) :=
    (hf i).smul_section ht
  let left (i : Fin 5) (p : S4) : ℂ := inner ℂ (j.1 p (X p i)) (weighted Y t i p)
  let right (i : Fin 5) (p : S4) : ℂ :=
    inner ℂ (s.1 p) (componentAdjoint D i (weighted Y t i) p)
  have hComponent (i : Fin 5) :
      Integrable (left i) μ ∧ Integrable (right i) μ ∧
        (∫ p : S4, left i p ∂μ) = ∫ p : S4, right i p ∂μ := by
    obtain ⟨test, hTest⟩ := hRaw (weighted Y t i) (htWeighted i)
    obtain ⟨adj, hAdj⟩ :=
      hRaw (componentAdjoint D i (weighted Y t i)) (hAdjoint i (weighted Y t i) (htWeighted i))
    obtain ⟨r, hClass, hRep⟩ := hEval i j
    have hTestEq : test.1 = weighted Y t i := funext hTest
    have hAdjEq : adj.1 = componentAdjoint D i (weighted Y t i) := funext hAdj
    have hSmoothTest : SmoothSection test.1 := hTestEq.symm ▸ htWeighted i
    have hExactAdj : ∀ p : S4,
        adj.1 p = (4 * radial p i) • test.1 p - D test.1 p (X p i) := by
      intro p
      rw [hTestEq, hAdjEq] <;> rfl
    have hWeak := (S4NativeWeakCovariantGraph.roundWeakCovariantGraph_value V D ev
      (Quotient.mk (roundL2SectionSetoid V) s)
      (Quotient.mk (roundJetSetoid V TensorModel) j)).1 hGraph i test adj hSmoothTest hExactAdj
    rw [hClass, hPair r test, hPair s adj] at hWeak
    have hLeftAE : (fun p : S4 => inner ℂ (r.1 p) (test.1 p)) =ᵐ[μ] left i := by
      filter_upwards [hRep] with p hp
      change inner ℂ (r.1 p) (test.1 p) = inner ℂ (j.1 p (X p i)) (weighted Y t i p)
      rw [hp, hTest p]
    have hRightAE : (fun p : S4 => inner ℂ (s.1 p) (adj.1 p)) =ᵐ[μ] right i :=
      Filter.Eventually.of_forall (fun p => congrArg (fun z : V p => inner ℂ (s.1 p) z) (hAdj p))
    exact ⟨(integrable_raw_pair I encode hEncode r test).congr hLeftAE,
      (integrable_raw_pair I encode hEncode s adj).congr hRightAE,
      (integral_congr_ae hLeftAE).symm.trans (hWeak.trans (integral_congr_ae hRightAE))⟩
  have hLeft : (fun p : S4 => inner ℂ (j.1 p (Y p)) (t p)) =
      fun p : S4 => ∑ i : Fin 5, left i p :=
    funext (fun p => sum_component_pairings Y t p (j.1 p) (hRecon p))
  have hRight : (fun p : S4 => inner ℂ (s.1 p) (arbitraryAdjoint D Y t p)) =
      fun p : S4 => ∑ i : Fin 5, right i p := by
    funext p
    rw [← sum_component_adjoints D Y t ht hf p (hRecon p) (hDiv p), inner_sum] <;> rfl
  rw [hLeft, hRight]
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => (hComponent i).1),
    integrable_finsetSum Finset.univ (fun i _ => (hComponent i).2.1), ?_⟩
  calc
    (∫ p : S4, ∑ i : Fin 5, left i p ∂μ) =
        ∑ i : Fin 5, ∫ p : S4, left i p ∂μ :=
      integral_finsetSum Finset.univ (fun i _ => (hComponent i).1)
    _ = ∑ i : Fin 5, ∫ p : S4, right i p ∂μ :=
      Finset.sum_congr rfl (fun i _ => (hComponent i).2.2)
    _ = ∫ p : S4, ∑ i : Fin 5, right i p ∂μ :=
      (integral_finsetSum Finset.univ (fun i _ => (hComponent i).2.1)).symm

end Fiberwise

run_cmd recordBoundary "ACTUAL_ARBITRARY_WEAK_TESTS_END"

set_option linter.style.haveILetI false in
theorem native_weak_covariantPlus_arbitrary_smooth_tests :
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
  let Sec := Quotient (roundL2SectionSetoid V);
  let Jet := Quotient (roundJetSetoid V TensorModel);
  let μ := S4RoundVolume.roundVolume;
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let X := fun (p : S4) (i : Fin 5) =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
  ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
    [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
  ∀ (n : ℕ),
    let C := EuclideanSpace ℂ (Fin n);
    ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] C) (encode : Sec → Lp C 2 μ)
      (ev : Fin 5 → Jet →L[ℂ] Sec),
    (∀ s : RoundL2Raw V,
      (fun p : S4 => encode (Quotient.mk (roundL2SectionSetoid V) s) p) =ᵐ[μ]
        fun p : S4 => I p (s.1 p)) →
    (∀ s t : RoundL2Raw V,
      inner ℂ (Quotient.mk (roundL2SectionSetoid V) s)
        (Quotient.mk (roundL2SectionSetoid V) t) =
          ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
    (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
      ev i (Quotient.mk (roundJetSetoid V TensorModel) j) =
        Quotient.mk (roundL2SectionSetoid V) s ∧
      ∀ᵐ p ∂μ, s.1 p = j.1 p (X p i)) →
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G →
    ∀ (Y : (p : S4) → TangentSpace (𝓡 4) p) (τ : (p : S4) → V p),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p : S4 => Bundle.TotalSpace.mk' E4 p (Y p)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) →
      let adj := fun p : S4 =>
        (-S4RoundWeightedDivergence.roundDivergence Y p) • τ p - D τ p (Y p);
      Integrable (fun p : S4 => inner ℂ (j.1 p (Y p)) (τ p)) μ ∧
      Integrable (fun p : S4 => inner ℂ (s.1 p) (adj p)) μ ∧
      (∫ p : S4, inner ℂ (j.1 p (Y p)) (τ p) ∂μ) =
        ∫ p : S4, inner ℂ (s.1 p) (adj p) ∂μ := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  have hRawBoth :=
    S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2 E A hA hC
  have hRaw : RawWitnesses (TwistedPlus E) := by
    intro t ht
    obtain ⟨s, _, hs, _⟩ := hRawBoth.1 t ht
    exact ⟨s, hs⟩
  have hIBP :=
    S4TwistedProjectedCovariantIntegrationByParts.round_twisted_projected_covariant_integration_by_parts
      E A hA hC hMetric
  have hAdj : SmoothComponentAdjoints D := by
    intro i t ht
    exact ((hIBP i).1 t t ht ht).1
  dsimp only
  intro gS gJ _ _
  letI : TopologicalSpace (Sec (TwistedPlus E)) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Jet (TwistedPlus E)) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  exact arbitrary_tests (V := TwistedPlus E) D hRaw hAdj

run_cmd recordBoundary "ORIGINAL_PLUS_ARBITRARY_SMOOTH_TESTS_END"

set_option linter.style.haveILetI false in
theorem native_weak_covariantMinus_arbitrary_smooth_tests :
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
  let Sec := Quotient (roundL2SectionSetoid V);
  let Jet := Quotient (roundJetSetoid V TensorModel);
  let μ := S4RoundVolume.roundVolume;
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let X := fun (p : S4) (i : Fin 5) =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
  ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
    [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
  ∀ (n : ℕ),
    let C := EuclideanSpace ℂ (Fin n);
    ∀ (I : (p : S4) → V p →ₗᵢ[ℂ] C) (encode : Sec → Lp C 2 μ)
      (ev : Fin 5 → Jet →L[ℂ] Sec),
    (∀ s : RoundL2Raw V,
      (fun p : S4 => encode (Quotient.mk (roundL2SectionSetoid V) s) p) =ᵐ[μ]
        fun p : S4 => I p (s.1 p)) →
    (∀ s t : RoundL2Raw V,
      inner ℂ (Quotient.mk (roundL2SectionSetoid V) s)
        (Quotient.mk (roundL2SectionSetoid V) t) =
          ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
    (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ s : RoundL2Raw V,
      ev i (Quotient.mk (roundJetSetoid V TensorModel) j) =
        Quotient.mk (roundL2SectionSetoid V) s ∧
      ∀ᵐ p ∂μ, s.1 p = j.1 p (X p i)) →
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G →
    ∀ (Y : (p : S4) → TangentSpace (𝓡 4) p) (τ : (p : S4) → V p),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p : S4 => Bundle.TotalSpace.mk' E4 p (Y p)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) →
      let adj := fun p : S4 =>
        (-S4RoundWeightedDivergence.roundDivergence Y p) • τ p - D τ p (Y p);
      Integrable (fun p : S4 => inner ℂ (j.1 p (Y p)) (τ p)) μ ∧
      Integrable (fun p : S4 => inner ℂ (s.1 p) (adj p)) μ ∧
      (∫ p : S4, inner ℂ (j.1 p (Y p)) (τ p) ∂μ) =
        ∫ p : S4, inner ℂ (s.1 p) (adj p) ∂μ := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  have hRawBoth :=
    S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2 E A hA hC
  have hRaw : RawWitnesses (TwistedMinus E) := by
    intro t ht
    obtain ⟨s, _, hs, _⟩ := hRawBoth.2 t ht
    exact ⟨s, hs⟩
  have hIBP :=
    S4TwistedProjectedCovariantIntegrationByParts.round_twisted_projected_covariant_integration_by_parts
      E A hA hC hMetric
  have hAdj : SmoothComponentAdjoints D := by
    intro i t ht
    exact ((hIBP i).2 t t ht ht).1
  dsimp only
  intro gS gJ _ _
  letI : TopologicalSpace (Sec (TwistedMinus E)) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Jet (TwistedMinus E)) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  exact arbitrary_tests (V := TwistedMinus E) D hRaw hAdj

run_cmd recordBoundary "ORIGINAL_MINUS_ARBITRARY_SMOOTH_TESTS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantArbitraryTests

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
