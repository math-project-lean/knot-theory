import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4SquaredPartitionInNativeCoordinateFrames
import KnotHolonomy.ProofExecution20261113.S4NativeSquaredCutoffGraphApproximation
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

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
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal Topology Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4NativeGlobalSmoothH1Approximation

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B280:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a952fb944546_B280_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B280" then
    IO.FS.withFile "B280_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ := S4RoundVolume.roundVolume

private abbrev X (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private abbrev cutoff (ψ : S4 → ℝ) (p : S4) : ℝ := (ψ p) ^ 2

private theorem cutoff_derivative (ψ : S4 → ℝ)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (p : S4) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (cutoff ψ) p v = 2 * ψ p * mvfderiv (𝓡 4) ψ p v := by
  have h : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) ψ p := hψ.mdifferentiableAt (by simp)
  have hCutoff : cutoff ψ = ψ * ψ := by
    funext q
    exact pow_two (ψ q)
  rw [hCutoff, mvfderiv_mul h h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem of_norm_sq_tendsto {H : Type*} [NormedAddCommGroup H]
    (f : ℕ → H) (a : H)
    (h : Tendsto (fun n : ℕ => ‖f n - a‖ ^ 2) atTop (𝓝 (0 : ℝ))) :
    Tendsto f atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hr := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hr

private theorem raw_sum {R H : Type*} [AddCommGroup H] {W : S4 → Type*}
    [∀ p, AddCommGroup (W p)] (q : R → H) (value : R → (p : S4) → W p)
    (zero : R) (hz : q zero = 0) (hvz : ∀ p : S4, value zero p = 0)
    (ha : ∀ r t : R, ∃ a : R, q a = q r + q t ∧
      ∀ᵐ p ∂μ, value a p = value r p + value t p)
    {ι : Type*} (f : ι → R) (T : Finset ι) :
    ∃ r : R, q r = ∑ k ∈ T, q (f k) ∧
      ∀ᵐ p ∂μ, value r p = ∑ k ∈ T, value (f k) p := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      exact ⟨zero, by simpa only [Finset.sum_empty] using hz,
        Filter.Eventually.of_forall fun p => by simpa only [Finset.sum_empty] using hvz p⟩
  | @insert k T hk ih =>
      obtain ⟨r, hq, hr⟩ := ih
      obtain ⟨a, hqa, hva⟩ := ha (f k) r
      refine ⟨a, by rw [Finset.sum_insert hk, hqa, hq], ?_⟩
      filter_upwards [hva, hr] with p hp hp'
      rw [Finset.sum_insert hk, hp, hp']

private theorem raw_subtraction {R H : Type*} [AddCommGroup H] {W : S4 → Type*}
    [∀ p, AddCommGroup (W p)] (q : R → H) (value : R → (p : S4) → W p)
    (ha : ∀ r t : R, ∃ a : R, q a = q r + q t ∧
      ∀ᵐ p ∂μ, value a p = value r p + value t p)
    (hn : ∀ r : R, ∃ n : R, q n = -q r ∧ ∀ᵐ p ∂μ, value n p = -value r p)
    (r t : R) :
    ∃ a : R, q a = q r - q t ∧ ∀ᵐ p ∂μ, value a p = value r p - value t p := by
  obtain ⟨n, hqn, hvn⟩ := hn t
  obtain ⟨a, hqa, hva⟩ := ha r n
  refine ⟨a, by rw [hqa, hqn, sub_eq_add_neg], ?_⟩
  filter_upwards [hva, hvn] with p hp hp'
  rw [hp, hp', sub_eq_add_neg]

run_cmd recordBoundary "RAW_FINITE_SUM_AND_SUBTRACTION_END"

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

private abbrev qS (s : RoundL2Raw V) : Sec V := Quotient.mk (roundL2SectionSetoid V) s

private abbrev qJ (j : RoundJetRaw V TensorModel) : Jet V :=
  Quotient.mk (roundJetSetoid V TensorModel) j

private abbrev Smooth (σ : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ p))

private theorem covariant_sum (D : CovariantDerivative (𝓡 4) TensorModel V)
    {ι : Type*} (g : ι → (p : S4) → V p) (h : ∀ k : ι, Smooth (g k))
    (T : Finset ι) (p : S4) :
    D (∑ k ∈ T, g k) p = ∑ k ∈ T, D (g k) p := by
  classical
  have hg (k : ι) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) q (g k q)) p :=
    (h k).mdifferentiableAt (by simp)
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, D.zero, Pi.zero_apply]
  | @insert k T hk ih =>
      have hT : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) q ((∑ l ∈ T, g l) q)) p := by
        simpa only [Finset.sum_apply] using
          (MDifferentiableAt.sum_section (I := (𝓡 4)) (F := TensorModel)
            (t := g) (s := T) (fun l _ => hg l))
      rw [Finset.sum_insert hk, Finset.sum_insert hk, D.isCovariantDerivativeOnUniv.add (hg k) hT, ih]

private def PatchApproximation (D : CovariantDerivative (𝓡 4) TensorModel V)
    (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel) (ψ : S4 → ℝ) : Prop :=
  ∃ (s₀ : RoundL2Raw V) (j₀ : RoundJetRaw V TensorModel)
    (σ : ℕ → (p : S4) → V p) (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
    (∀ p : S4, s₀.1 p = cutoff ψ p • s.1 p) ∧
    (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      j₀.1 p v = cutoff ψ p • j.1 p v + mvfderiv (𝓡 4) (cutoff ψ) p v • s.1 p) ∧
    (∀ n : ℕ, Smooth (σ n) ∧
      (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p) ∧
      (∀ p : S4, p ∉ tsupport ψ → σ n p = 0 ∧ D (σ n) p = 0)) ∧
    Tendsto (fun n : ℕ => ∫ p : S4, ‖(sₙ n).1 p - s₀.1 p‖ ^ 2 ∂μ) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun n : ℕ => ∫ p : S4, ∑ i : Fin 5, ‖(jₙ n).1 p (X p i) -
      j₀.1 p (X p i)‖ ^ 2 ∂μ) atTop (𝓝 (0 : ℝ))

run_cmd recordBoundary "NATIVE_PATCH_AND_COVARIANT_SUM_END"

private theorem glue_patches [∀ p, NormedSpace ℂ (V p)]
    [gS : NormedAddCommGroup (Sec V)] [gJ : NormedAddCommGroup (Jet V)]
    [InnerProductSpace ℂ (Sec V)] [InnerProductSpace ℂ (Jet V)]
    (D : CovariantDerivative (𝓡 4) TensorModel V)
    (hRaw : ∀ σ : (p : S4) → V p, Smooth σ →
      ∃ (r : RoundL2Raw V) (t : RoundJetRaw V TensorModel),
        (∀ p : S4, r.1 p = σ p) ∧ (∀ p : S4, t.1 p = D σ p))
    (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel)
    {ι : Type} [Fintype ι] (ψ : ι → S4 → ℝ)
    (hψ : ∀ k : ι, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ k))
    (hPartition : ∀ p : S4, ∑ k : ι, cutoff (ψ k) p = 1)
    (hCancel : ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      ∑ k : ι, 2 * ψ k p * mvfderiv (𝓡 4) (ψ k) p v = 0)
    (hPatch : ∀ k : ι, PatchApproximation D s j (ψ k))
    (hSAdd : ∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V,
      qS a = qS r + qS t ∧ ∀ᵐ p ∂μ, a.1 p = r.1 p + t.1 p)
    (hSScale : ∀ (b : ℂ) (r : RoundL2Raw V), ∃ a : RoundL2Raw V,
      qS a = b • qS r ∧ ∀ᵐ p ∂μ, a.1 p = b • r.1 p)
    (hSNorm : ∀ r : RoundL2Raw V, ‖qS r‖ ^ 2 = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂μ)
    (hJAdd : ∀ r t : RoundJetRaw V TensorModel, ∃ a : RoundJetRaw V TensorModel,
      qJ a = qJ r + qJ t ∧ ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p,
        a.1 p v = r.1 p v + t.1 p v)
    (hJScale : ∀ (b : ℂ) (r : RoundJetRaw V TensorModel), ∃ a : RoundJetRaw V TensorModel,
      qJ a = b • qJ r ∧ ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, a.1 p v = b • r.1 p v)
    (hJNorm : ∀ r : RoundJetRaw V TensorModel, ‖qJ r‖ ^ 2 =
      ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i)‖ ^ 2 ∂μ) :
    letI : TopologicalSpace (Sec V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace (Jet V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∃ (σ : ℕ → (p : S4) → V p) (sₙ : ℕ → RoundL2Raw V)
      (jₙ : ℕ → RoundJetRaw V TensorModel),
      (∀ n : ℕ, Smooth (σ n) ∧
        (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p)) ∧
      Tendsto (fun n : ℕ => (qS (sₙ n), qJ (jₙ n))) atTop (𝓝 (qS s, qJ j)) := by
  classical
  letI : TopologicalSpace (Sec V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Jet V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  have addJet (r t : RoundJetRaw V TensorModel) :
      ∃ a : RoundJetRaw V TensorModel, qJ a = qJ r + qJ t ∧
        ∀ᵐ p ∂μ, a.1 p = r.1 p + t.1 p := by
    obtain ⟨a, ha, hv⟩ := hJAdd r t
    refine ⟨a, ha, ?_⟩
    filter_upwards [hv] with p hp
    ext v
    exact hp v
  have negSec (r : RoundL2Raw V) :
      ∃ a : RoundL2Raw V, qS a = -qS r ∧ ∀ᵐ p ∂μ, a.1 p = -r.1 p := by
    obtain ⟨a, ha, hv⟩ := hSScale (-1) r
    exact ⟨a, by simpa only [neg_one_smul] using ha,
      by simpa only [neg_one_smul] using hv⟩
  have negJet (r : RoundJetRaw V TensorModel) :
      ∃ a : RoundJetRaw V TensorModel, qJ a = -qJ r ∧ ∀ᵐ p ∂μ, a.1 p = -r.1 p := by
    obtain ⟨a, ha, hv⟩ := hJScale (-1) r
    refine ⟨a, by simpa only [neg_one_smul] using ha, ?_⟩
    filter_upwards [hv] with p hp
    ext v
    simpa only [neg_apply, neg_one_smul] using hp v
  have hDiffS (r t : RoundL2Raw V) :
      ‖qS r - qS t‖ ^ 2 = ∫ p : S4, ‖r.1 p - t.1 p‖ ^ 2 ∂μ := by
    obtain ⟨a, ha, hv⟩ :=
      raw_subtraction (qS (V := V)) (fun r p => r.1 p) hSAdd negSec r t
    rw [← ha, hSNorm]
    apply integral_congr_ae
    filter_upwards [hv] with p hp
    exact congrArg (fun v : V p => ‖v‖ ^ 2) hp
  have hDiffJ (r t : RoundJetRaw V TensorModel) :
      ‖qJ r - qJ t‖ ^ 2 = ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i) - t.1 p (X p i)‖ ^ 2 ∂μ := by
    obtain ⟨a, ha, hv⟩ :=
      raw_subtraction (qJ (V := V)) (fun r p => r.1 p) addJet negJet r t
    rw [← ha, hJNorm]
    exact integral_congr_ae (hv.mono (fun p hp => by simp only [hp, sub_apply]))
  have patch (k : ι) := hPatch k
  simp only [PatchApproximation] at patch
  choose s₀ j₀ σₖ sₖ jₖ hS0 hJ0 hσₖ hSqS hSqJ using patch
  have hLimS (k : ι) : Tendsto (fun n => qS (sₖ k n)) atTop (𝓝 (qS (s₀ k))) := by
    apply of_norm_sq_tendsto (fun n => qS (sₖ k n)) (qS (s₀ k))
    simpa only [hDiffS] using hSqS k
  have hLimJ (k : ι) : Tendsto (fun n => qJ (jₖ k n)) atTop (𝓝 (qJ (j₀ k))) := by
    apply of_norm_sq_tendsto (fun n => qJ (jₖ k n)) (qJ (j₀ k))
    simpa only [hDiffJ] using hSqJ k
  have hZero : Smooth (0 : (p : S4) → V p) :=
    contMDiff_zeroSection ℝ V
  obtain ⟨sZero, jZero, hsZero, hjZero⟩ := hRaw 0 hZero
  have hJZero (p : S4) : jZero.1 p = 0 := by simp [hjZero p]
  have hqSZero : qS sZero = 0 := by
    have h : ‖qS sZero‖ ^ 2 = 0 := by simpa [hsZero] using hSNorm sZero
    exact norm_eq_zero.mp (by nlinarith)
  have hqJZero : qJ jZero = 0 := by
    have h : ‖qJ jZero‖ ^ 2 = 0 := by simpa [hJZero] using hJNorm jZero
    exact norm_eq_zero.mp (by nlinarith)
  have sumSec (r : ι → RoundL2Raw V) (t : RoundL2Raw V)
      (ht : ∀ p : S4, t.1 p = ∑ k : ι, (r k).1 p) :
      qS t = ∑ k : ι, qS (r k) := by
    obtain ⟨z, hz, hva⟩ :=
      raw_sum (qS (V := V)) (fun r p => r.1 p) sZero hqSZero hsZero hSAdd r Finset.univ
    rw [← hz]
    apply Quotient.sound
    apply (roundL2SectionSetoid_value V t z).2
    filter_upwards [hva] with p hp using (ht p).trans hp.symm
  have sumJet (r : ι → RoundJetRaw V TensorModel) (t : RoundJetRaw V TensorModel)
      (ht : ∀ p : S4, t.1 p = ∑ k : ι, (r k).1 p) :
      qJ t = ∑ k : ι, qJ (r k) := by
    obtain ⟨z, hz, hva⟩ :=
      raw_sum (qJ (V := V)) (fun r p => r.1 p) jZero hqJZero hJZero addJet r Finset.univ
    rw [← hz]
    apply Quotient.sound
    apply (roundJetSetoid_value V TensorModel t z).2
    filter_upwards [hva] with p hp using (ht p).trans hp.symm
  let σ (n : ℕ) (p : S4) := ∑ k : ι, σₖ k n p
  have hσ (n : ℕ) : Smooth (σ n) :=
    ContMDiff.sum_section (s := Finset.univ) (t := fun k => σₖ k n) (fun k _ => (hσₖ k n).1)
  have hRawGlobal (n : ℕ) := hRaw (σ n) (hσ n)
  choose S J hS hJ using hRawGlobal
  have hSumS (n : ℕ) : qS (S n) = ∑ k : ι, qS (sₖ k n) := by
    apply sumSec
    intro p
    simp only [hS n p, σ, fun k => ((hσₖ k n).2.1 p).1]
  have hSumJ (n : ℕ) : qJ (J n) = ∑ k : ι, qJ (jₖ k n) := by
    apply sumJet
    intro p
    have hD : D (σ n) p = ∑ k : ι, D (σₖ k n) p := by
      have hSectionSum : σ n = ∑ k : ι, σₖ k n := by
        funext x
        simp only [σ, Finset.sum_apply]
      rw [hSectionSum]
      exact covariant_sum D (fun k => σₖ k n) (fun k => (hσₖ k n).1) Finset.univ p
    simp only [hJ n p, hD, fun k => ((hσₖ k n).2.1 p).2]
  have hTargetS : qS s = ∑ k : ι, qS (s₀ k) := by
    apply sumSec
    intro p
    simp only [fun k => hS0 k p, ← Finset.sum_smul, hPartition p, one_smul]
  have hTargetJ : qJ j = ∑ k : ι, qJ (j₀ k) := by
    apply sumJet
    intro p
    ext v
    have hCutoffCancel : ∑ k : ι, mvfderiv (𝓡 4) (cutoff (ψ k)) p v = 0 := by
      simpa only [fun k => cutoff_derivative (ψ k) (hψ k) p v] using hCancel p v
    simp only [sum_apply, fun k => hJ0 k p v,
      Finset.sum_add_distrib, ← Finset.sum_smul, hPartition p, hCutoffCancel,
      one_smul, zero_smul, add_zero]
  have hGlobS : Tendsto (fun n => qS (S n)) atTop (𝓝 (qS s)) := by
    simpa only [← hSumS, ← hTargetS] using
      tendsto_finsetSum Finset.univ (fun k _ => hLimS k)
  have hGlobJ : Tendsto (fun n => qJ (J n)) atTop (𝓝 (qJ j)) := by
    simpa only [← hSumJ, ← hTargetJ] using
      tendsto_finsetSum Finset.univ (fun k _ => hLimJ k)
  exact ⟨σ, S, J, fun n => ⟨hσ n, fun p => ⟨hS n p, hJ n p⟩⟩, hGlobS.prodMk_nhds hGlobJ⟩

end Gluing

run_cmd recordBoundary "SAME_ROUND_GRAPH_NORM_GLUING_END"

theorem twistedPlus_weak_graph_has_global_smooth_approximation :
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
        (ev : Fin 5 → Jet →L[ℂ] Sec)
        (J : (p : S4) → C →ₗ[ℂ] V p),
      (∀ (p : S4) (z : V p), J p (I p z) = z) →
      Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
      Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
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
      let qS := fun s : RoundL2Raw V => Quotient.mk (roundL2SectionSetoid V) s;
      let qJ := fun j : RoundJetRaw V TensorModel => Quotient.mk (roundJetSetoid V TensorModel) j;
      (∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V,
        qS a = qS r + qS t ∧ ∀ᵐ p ∂μ, a.1 p = r.1 p + t.1 p) →
      (∀ (b : ℂ) (r : RoundL2Raw V), ∃ a : RoundL2Raw V,
        qS a = b • qS r ∧ ∀ᵐ p ∂μ, a.1 p = b • r.1 p) →
      (∀ r : RoundL2Raw V, ‖qS r‖ ^ 2 = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂μ) →
      (∀ r t : RoundJetRaw V TensorModel, ∃ a : RoundJetRaw V TensorModel,
        qJ a = qJ r + qJ t ∧ ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p,
          a.1 p v = r.1 p v + t.1 p v) →
      (∀ (b : ℂ) (r : RoundJetRaw V TensorModel), ∃ a : RoundJetRaw V TensorModel,
        qJ a = b • qJ r ∧ ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, a.1 p v = b • r.1 p v) →
      (∀ r : RoundJetRaw V TensorModel, ‖qJ r‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i)‖ ^ 2 ∂μ) →
      let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G →
      ∃ (σ : ℕ → (p : S4) → V p)
        (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
          (∀ n : ℕ,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ n p)) ∧
            (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p)) ∧
          Tendsto (fun n : ℕ => (qS (sₙ n), qJ (jₙ n))) atTop (𝓝 (qS s, qJ j)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hHermitian V Sec Jet μ D X gS gJ instS instJ
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro n C I encode ev J hInverse hI hJ hEncode hInner hEval qS qJ
    hSAdd hSScale hSNorm hJAdd hJScale hJNorm G s j hMember
  obtain ⟨m, a, ψ, hψ, hChart, _, hPartition, hCancel⟩ :=
    S4SquaredPartitionInNativeCoordinateFrames.exists_native_coordinate_and_unitary_squared_partition E
  have hPatch (k : Fin m × Bool) : PatchApproximation D s j (ψ k) := by
    obtain ⟨hSupport, hCompact, hPullback⟩ := hChart k
    have hBase :
        S4LocalTwistedCharts.plusBase E (a k.1) (a k.1) ∩
          S4LocalTwistedCharts.minusBase E (a k.1) (a k.1) ⊆
        S4LocalTwistedCharts.plusBase E (a k.1) (a k.1) := Set.inter_subset_left
    exact @S4NativeSquaredCutoffGraphApproximation.twistedPlus_native_squared_cutoff_graph_approximation
      E A hA hComplex hHermitian gS gJ instS instJ n I encode ev J
      hInverse hI hJ hEncode hInner hEval s j hMember (a k.1) (a k.1) k.2 (ψ k)
      (hψ k) (fun p hp => ⟨hBase (hSupport hp).1, (hSupport hp).2⟩)
      hCompact (hPullback.trans (Set.preimage_mono hBase))
  have hRaw :=
    S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex
  exact glue_patches D hRaw.1 s j ψ hψ hPartition hCancel hPatch
    hSAdd hSScale hSNorm hJAdd hJScale hJNorm

run_cmd recordBoundary "PLUS_EXACT_GLOBAL_SMOOTH_H1_APPROXIMATION_END"

theorem twistedMinus_weak_graph_has_global_smooth_approximation :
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
        (ev : Fin 5 → Jet →L[ℂ] Sec)
        (J : (p : S4) → C →ₗ[ℂ] V p),
      (∀ (p : S4) (z : V p), J p (I p z) = z) →
      Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
      Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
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
      let qS := fun s : RoundL2Raw V => Quotient.mk (roundL2SectionSetoid V) s;
      let qJ := fun j : RoundJetRaw V TensorModel => Quotient.mk (roundJetSetoid V TensorModel) j;
      (∀ r t : RoundL2Raw V, ∃ a : RoundL2Raw V,
        qS a = qS r + qS t ∧ ∀ᵐ p ∂μ, a.1 p = r.1 p + t.1 p) →
      (∀ (b : ℂ) (r : RoundL2Raw V), ∃ a : RoundL2Raw V,
        qS a = b • qS r ∧ ∀ᵐ p ∂μ, a.1 p = b • r.1 p) →
      (∀ r : RoundL2Raw V, ‖qS r‖ ^ 2 = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂μ) →
      (∀ r t : RoundJetRaw V TensorModel, ∃ a : RoundJetRaw V TensorModel,
        qJ a = qJ r + qJ t ∧ ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p,
          a.1 p v = r.1 p v + t.1 p v) →
      (∀ (b : ℂ) (r : RoundJetRaw V TensorModel), ∃ a : RoundJetRaw V TensorModel,
        qJ a = b • qJ r ∧ ∀ᵐ p ∂μ, ∀ v : TangentSpace (𝓡 4) p, a.1 p v = b • r.1 p v) →
      (∀ r : RoundJetRaw V TensorModel, ‖qJ r‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖r.1 p (X p i)‖ ^ 2 ∂μ) →
      let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G →
      ∃ (σ : ℕ → (p : S4) → V p)
        (sₙ : ℕ → RoundL2Raw V) (jₙ : ℕ → RoundJetRaw V TensorModel),
          (∀ n : ℕ,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p => Bundle.TotalSpace.mk' TensorModel (E := V) p (σ n p)) ∧
            (∀ p : S4, (sₙ n).1 p = σ n p ∧ (jₙ n).1 p = D (σ n) p)) ∧
          Tendsto (fun n : ℕ => (qS (sₙ n), qJ (jₙ n))) atTop (𝓝 (qS s, qJ j)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hHermitian V Sec Jet μ D X gS gJ instS instJ
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro n C I encode ev J hInverse hI hJ hEncode hInner hEval qS qJ
    hSAdd hSScale hSNorm hJAdd hJScale hJNorm G s j hMember
  obtain ⟨m, a, ψ, hψ, hChart, _, hPartition, hCancel⟩ :=
    S4SquaredPartitionInNativeCoordinateFrames.exists_native_coordinate_and_unitary_squared_partition E
  have hPatch (k : Fin m × Bool) : PatchApproximation D s j (ψ k) := by
    obtain ⟨hSupport, hCompact, hPullback⟩ := hChart k
    have hBase :
        S4LocalTwistedCharts.plusBase E (a k.1) (a k.1) ∩
          S4LocalTwistedCharts.minusBase E (a k.1) (a k.1) ⊆
        S4LocalTwistedCharts.minusBase E (a k.1) (a k.1) := Set.inter_subset_right
    exact @S4NativeSquaredCutoffGraphApproximation.twistedMinus_native_squared_cutoff_graph_approximation
      E A hA hComplex hHermitian gS gJ instS instJ n I encode ev J
      hInverse hI hJ hEncode hInner hEval s j hMember (a k.1) (a k.1) k.2 (ψ k)
      (hψ k) (fun p hp => ⟨hBase (hSupport hp).1, (hSupport hp).2⟩)
      hCompact (hPullback.trans (Set.preimage_mono hBase))
  have hRaw :=
    S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex
  exact glue_patches D hRaw.2 s j ψ hψ hPartition hCancel hPatch
    hSAdd hSScale hSNorm hJAdd hJScale hJNorm

run_cmd recordBoundary "MINUS_EXACT_GLOBAL_SMOOTH_H1_APPROXIMATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeGlobalSmoothH1Approximation

set_option linter.ambiguousOpen false
