import KnotHolonomy.ProofExecution20261113.OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConnection

noncomputable section
open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets

universe u

def ExpectedWholeB2290 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
  let χ := fun (n : ℕ) (x : M) => 1 - Real.smoothTransition (actualCompletedHeight disk x - ((n : ℝ) + 2));
  let band := fun (n : ℕ) => {x : M | actualCompletedHeight disk x ≤ (n : ℝ) + 3};
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let orbSmooth := fun (β : F) => ∀ s : Completion.Surface disk,
    let chart := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν chart;
    ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      ContDiffOn ℝ ∞ lift U ∧
      (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
        lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
          (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
      (∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
        lift (ASDAdjoint.deckCoordinates ν a z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v);
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let jet := fun (β : F) (q : P) (a b c : Fin 4) =>
    CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![e q a, e q b, e q c];
  let δ := fun (β : F) (q : P) (i : Fin 4) => -(∑ j : Fin 4, jet β q j j i);
  S.GeometryConditions →
  ∀ (n : ℕ) (β : F),
    (∀ q : P, ASDGeometry.hodgeAt G g q (β q) = β q) →
    CovariantSobolev.SmoothTensor ℝ (tensor β) → orbSmooth β →
    let βcut : F := fun q => χ n q.val • β q;
    let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (fun p : P => χ n p.val) q (e q j);
    IsCompact (band n) ∧
    (∀ q : P, q.val ∉ band n → βcut q = 0) ∧
    (∀ q : P, ASDGeometry.hodgeAt G g q (βcut q) = βcut q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor βcut) ∧ orbSmooth βcut ∧
    (∀ q (a b c : Fin 4), jet βcut q a b c =
      χ n q.val * jet β q a b c + dχ q a * β q ![e q b,e q c]) ∧
    (∀ q (i : Fin 4), δ βcut q i =
      χ n q.val * δ β q i - ∑ j : Fin 4, dχ q j * β q ![e q j,e q i])


set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
  (tensorEvaluation_mdifferentiableAt)
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness (original_smooth_iff_chart)
open KnotHolonomy.ProofExecution20261113.OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets
  (the_same_original_real_body_cutoffs_preserve_the_same_rank_one_jets)

set_option linter.style.haveILetI false

private theorem cutoff_hodgeAt {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    ∀ (c : ℝ) (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      ASDGeometry.hodgeAt G g q (c • A) = c • ASDGeometry.hodgeAt G g q A := by
  letI := G.ambientCharts
  intro c A
  have raised (i j : Fin 4) :
      ASDGeometry.raisedCoefficient G g q (c • A) i j =
        c * ASDGeometry.raisedCoefficient G g q A i j := by
    simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply,
    raised, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

section ScalarTensor

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

private theorem cutoff_tensor_smooth (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) 2)
    (hT : CovariantSobolev.SmoothTensor ℝ T) (c : M → ℝ)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c) :
    CovariantSobolev.SmoothTensor ℝ (fun q => c q • T q) := by
  apply (original_smooth_iff_chart ℝ _).2
  intro q i
  have hχ : ContDiffOn ℝ ∞ (fun z : Model 4 => c ((extChartAt (𝓡 4) q).symm z))
      (extChartAt (𝓡 4) q).target :=
    (hc.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
  have hTq := (original_smooth_iff_chart ℝ T).1 hT q i
  refine (hχ.smul hTq).congr ?_
  intro z _
  rfl

private theorem cutoff_tensor_first_jet (g : SmoothMetric (n := 4) M)
    (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) 2)
    (hT : CovariantSobolev.SmoothTensor ℝ T) (c : M → ℝ)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c)
    (q : M) (v : Fin 3 → TangentSpace (𝓡 4) q) :
    CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
      (fun x => c x • T x) 1 q v =
      c q * CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) T 1 q v +
        mvfderiv (𝓡 4) c q (v 0) * T q (fun i => v i.succ) := by
  let X : CovariantSobolev.VectorField (n := 4) (M := M) :=
    FiberBundle.extend (Model 4) (v 0)
  let Y (i : Fin 2) : CovariantSobolev.VectorField (n := 4) (M := M) :=
    FiberBundle.extend (Model 4) (v i.succ)
  have hY (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) M)) q :=
    (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 4) (Model 4) (v i.succ)).mdifferentiableAt (by simp)
  have hEval : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (fun x => T x (fun i => Y i x)) q :=
    (mdifferentiableAt_trivial_section_iff (𝓡 4) ℝ _ q).mp
      (tensorEvaluation_mdifferentiableAt ℝ T hT q Y hY)
  simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep, trivialNativeCovariantDerivative_apply]
  change mvfderiv (𝓡 4) (fun x => c x * T x (fun i => Y i x)) q (X q) -
        (∑ i : Fin 2, c q * T q
          (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j q)) =
      c q * (mvfderiv (𝓡 4) (fun x => T x (fun i => Y i x)) q (X q) -
        (∑ i : Fin 2, T q (fun j => Function.update Y i
          (CovariantSobolev.leviCivitaFormula g (Y i) X) j q))) +
          mvfderiv (𝓡 4) c q (v 0) * T q (fun i => v i.succ)
  rw [mvfderiv_fun_mul ((hc q).mdifferentiableAt (by simp)) hEval]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rw [show X q = v 0 from FiberBundle.extend_apply_self _ _,
    show (fun i => Y i q) = (fun i => v i.succ) from funext fun i => FiberBundle.extend_apply_self _ _]
  ring

end ScalarTensor

/-- The original scalar height cut retains the self-dual tensor, its full-axis
lift and the literal rank-three first-jet contraction. -/
theorem the_same_original_scalar_body_cutoffs_preserve_their_actual_self_dual_jets :
    ExpectedWholeB2290.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g χ band F orbSmooth tensor e Dref jet δ hGeom n β hSD hSmooth hOrb βcut dχ
  have original := the_same_original_real_body_cutoffs_preserve_the_same_rank_one_jets S hGeom
  obtain ⟨compact, smooth, support, lift⟩ := original.1 n
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : P => χ n p.val) :=
    smooth.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hβcut : tensor βcut = (fun p : P => χ n p.val • tensor β p) := rfl
  have hJet (q : P) (a b c : Fin 4) :
      jet βcut q a b c =
        χ n q.val * jet β q a b c + dχ q a * β q ![e q b,e q c] := by
    dsimp only [jet]
    rw [hβcut]
    have hj := cutoff_tensor_first_jet g (tensor β) hSmooth
      (fun p : P => χ n p.val) hχ q ![e q a, e q b, e q c]
    change _ = χ n q.val * jet β q a b c +
      dχ q a * (tensor β q) (fun i => (![e q a, e q b, e q c] : Fin 3 → TangentSpace (𝓡 4) q) i.succ) at hj
    have ht : (fun i : Fin 2 => (![e q a, e q b, e q c] : Fin 3 → TangentSpace (𝓡 4) q) i.succ)
        = ![e q b, e q c] := by
      funext i
      fin_cases i <;> rfl
    rw [ht] at hj
    exact hj
  refine ⟨compact, ?_, ?_, ?_, ?_, hJet, ?_⟩
  · intro q hq
    have hz : χ n q.val = 0 := by
      by_contra hn
      exact hq (support (subset_closure (show q.val ∈ Function.support (χ n) from hn)))
    change χ n q.val • β q = 0
    rw [hz, zero_smul]
  · intro q
    change ASDGeometry.hodgeAt G g q (χ n q.val • β q) = χ n q.val • β q
    rw [cutoff_hodgeAt G g q, hSD q]
  · rw [hβcut]
    exact cutoff_tensor_smooth (tensor β) hSmooth (fun p : P => χ n p.val) hχ
  · intro s C U
    obtain ⟨B, hBs, hBo, hBd⟩ := hOrb s
    obtain ⟨hLs, hLd⟩ := lift s
    let scale : Model 4 → ℝ := χ n ∘ ASDGeometry.uniformizingMap G ν C
    refine ⟨fun z => scale z • B z, hLs.smul hBs, ?_, ?_⟩
    · intro z v
      simp only [ContinuousAlternatingMap.smul_apply, hBo z v]
      rfl
    · intro a z hz v
      have hs : scale (ASDAdjoint.deckCoordinates ν a z) = scale z := hLd a hz
      simp only [ContinuousAlternatingMap.smul_apply, hs, hBd a z hz v]
  · intro q i
    change -(∑ j : Fin 4, jet βcut q j j i) =
      χ n q.val * (-(∑ j : Fin 4, jet β q j j i)) -
        ∑ j : Fin 4, dχ q j * β q ![e q j,e q i]
    simp_rw [hJet]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring


end KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets
