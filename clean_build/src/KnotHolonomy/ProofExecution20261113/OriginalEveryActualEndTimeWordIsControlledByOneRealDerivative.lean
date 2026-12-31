import KnotHolonomy.ProofExecution20261113.OriginalTwoRealStaircasesGiveTheSameHighCauchyReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
import KnotHolonomy.ProofExecution20261113.OriginalASDParallelEndSectionPreservesAllActualJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 1510000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open ASDWeightedGauge CovariantSobolev
open private Section0 Smooth0 R from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedProductsRecoverTheFourthJetWithFiveOddPowers
open private smooth_scale from
  KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
open private unit0 from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands
open private scalar from
  KnotHolonomy.ProofExecution20261113.OriginalTwoRealStaircasesGiveTheSameHighCauchyReturn
open private gauge_zero_tensor_gives_smooth_end_section from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

open private constant_open_scalar_jets from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndTimeWordIsControlledByOneRealDerivative

universe u

section Differential
variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
private theorem tested_product (a : ℕ) (f : Fin a → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (f i))
    (p : M) (v : TangentSpace (𝓡 4) p) (s : Finset (Fin a)) :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => ∏ i ∈ s, f i q) ∧
    mvfderiv (𝓡 4) (fun q => ∏ i ∈ s, f i q) p v =
      ∑ i ∈ s, ∏ j ∈ s, Function.update (fun l => f l p) i (mvfderiv (𝓡 4) (f i) p v) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact ⟨contMDiff_const,by rw [mvfderiv_const, _root_.zero_apply]⟩
  | @insert i s hi ih =>
    let F := fun q : M => ∏ j ∈ s, f j q
    let b := fun i => mvfderiv (𝓡 4) (f i) p v
    let A (i j : Fin a) := Function.update (fun l => f l p) i (b i) j
    have main : (∏ j ∈ s, A i j) = F p := by
      apply Finset.prod_congr rfl
      intro j hj
      exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    have rest (j : Fin a) (hj : j ∈ s) : A j i = f i p :=
      Function.update_of_ne (show i ≠ j by rintro rfl; contradiction) _ _
    simp only [Finset.prod_insert hi]
    refine ⟨(hf i).mul ih.1,?_⟩
    rw [mvfderiv_fun_mul (((hf i) p).mdifferentiableAt (by simp))
      ((ih.1 p).mdifferentiableAt (by simp)),_root_.add_apply,
      _root_.smul_apply,_root_.smul_apply,ih.2,Finset.sum_insert hi]
    change f i p * (∑ j ∈ s, ∏ l ∈ s, A j l) + F p * b i =
      A i i * (∏ j ∈ s, A i j) + ∑ j ∈ s, A j i * ∏ l ∈ s, A j l
    rw [main,show A i i = b i from Function.update_self _ _ _,add_comm,mul_comm (F p),
      Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => by rw [rest j hj])

private abbrev SmoothField (X : CovariantSobolev.VectorField (n := 4) (M := M)) : Prop :=
  ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) M))

omit [T2Space M] in
/-- The Hessian condition is used exactly once per direction. The other
terms agree one by one with the native Levi-Civita correction. -/
private theorem coefficient_step
    (g : SmoothMetric (n := 4) M)
    (τ : M → ℝ) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ)
    (p : M) (hh : originalRealScalarJet g τ hτ 2 p = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (j a : ℕ)
    (X : CovariantSobolev.VectorField (n := 4) (M := M))
    (Y : Fin a → CovariantSobolev.VectorField (n := 4) (M := M))
    (hX : SmoothField X) (hY : ∀ i, SmoothField (Y i)) :
    let t := fun (q : M) (v : TangentSpace (𝓡 4) q) => mvfderiv (𝓡 4) τ q v
    let c := fun (q : M) (v : Fin a → TangentSpace (𝓡 4) q) =>
      iteratedDeriv j η (τ q) * ∏ i, t q (v i)
    let f := fun q : M => c q (fun i => Y i q)
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f p ∧
    mvfderiv (𝓡 4) f p (X p) =
      iteratedDeriv (j+1) η (τ p) * (t p (X p) * ∏ i, t p (Y i p)) +
      ∑ i, c p (fun l => Function.update Y i (leviCivitaFormula g (Y i) X) l p) := by
  classical
  intro t c f
  let V (i : Fin a) (q : M) := t q (Y i q)
  have hV (i : Fin a) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (V i) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp
      ((hτ.contMDiff_tangentMap (m := ∞) (by simp)).comp (hY i))
  have grad (i : Fin a) : mvfderiv (𝓡 4) (V i) p (X p) =
      t p (leviCivitaFormula g (Y i) X p) := by
    have e := original_real_second_scalar_jet_eq_native_hessian g τ hτ X (Y i) hX (hY i) p
    rw [hh] at e
    exact sub_eq_zero.mp e.symm
  obtain ⟨hs,hd⟩ := tested_product a V hV p (X p) Finset.univ
  let A := iteratedDeriv j η
  have ha : DifferentiableAt ℝ A (τ p) := hη.differentiable_iteratedDeriv j
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) (τ p)
  have hcomp := (ha.hasDerivAt.hasFDerivAt.hasMFDerivAt.comp p
    ((hτ p).mdifferentiableAt (by simp)).hasMFDerivAt)
  have de : mvfderiv (𝓡 4) (A ∘ τ) p (X p) =
      iteratedDeriv (j+1) η (τ p) * t p (X p) := by
    have h := congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace 𝓘(ℝ,ℝ) (A (τ p)) =>
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (A (τ p)) (L (X p)))
      hcomp.mfderiv
    change mvfderiv (𝓡 4) (A ∘ τ) p (X p) = t p (X p) * deriv A (τ p) at h
    rw [iteratedDeriv_succ]
    exact h.trans (mul_comm _ _)
  have hp := (hs p).mdifferentiableAt (by simp)
  refine ⟨hcomp.mdifferentiableAt.mul hp,?_⟩
  change mvfderiv (𝓡 4) (fun q => (A ∘ τ) q * ∏ i, V i q) p (X p) = _
  rw [mvfderiv_fun_mul hcomp.mdifferentiableAt hp,_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply,de,hd]
  simp only [smul_eq_mul,Finset.mul_sum]
  rw [add_comm]
  apply congrArg₂ (· + ·)
  · change (∏ i, V i p) * _ = _ * (_ * ∏ i, V i p)
    ring
  · apply Finset.sum_congr rfl
    intro i _
    change A (τ p) * _ = A (τ p) * _
    apply congrArg (fun x : ℝ => A (τ p) * x)
    apply Finset.prod_congr rfl
    intro l _
    by_cases he : l = i
    · subst l
      simpa only [Function.update_self] using grad i
    simp only [Function.update_of_ne he, V]

end Differential
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

/-- Read a scalar endomorphism in the actual End connection, even on an
ordinary open set on which a time coordinate has only locally been specified. -/
private theorem scalar_time_word (hI₀ : Smooth0 S (unit0 S)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let g := S.metricData.metric
    ∀ (U : Set P) (_ : IsOpen U)
      (τ : P → ℝ) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ),
      (∀ p ∈ U, originalRealScalarJet g τ hτ 2 p = 0) →
    ∀ (b : P → ℝ) (η : ℝ → ℝ),
      Smooth0 S (scalar S b) → ContDiff ℝ ∞ η → EqOn b (η ∘ τ) U →
    ∀ (j : ℕ) (q : P), q ∈ U →
    ∀ v : Fin (tensorRank 0 j) → TangentSpace (𝓡 4) q,
      jetAt EndModel g S.nativeEnd.val (scalar S b) j q v =
        (iteratedDeriv j η (τ q) * ∏ i, mvfderiv (𝓡 4) τ q (v i)) • unit0 S q 0 := by
  classical
  intro G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro g U hU τ hτ hF b η hb hη he
  let E := S.bundle
  let A := S.reference.val.val
  let D := S.nativeEnd
  let I : EndSection E := fun q => unit0 S q 0
  let Field := CovariantSobolev.VectorField (n := 4) (M := P)
  let Tan := fun q : P => TangentSpace (𝓡 4) q
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  have smoothI : SmoothEndSection E H I := gauge_zero_tensor_gives_smooth_end_section S _ hI₀
  have parallel (q : P) : D.val I q = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (D.val I q v) = 0
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s,hs,hsw⟩ := original_global_smooth_rank_two_section_with_value E q w
    rw [← hsw,D.property.2 I s smoothI hs q v]
    change A s q v - A s q v = 0
    exact sub_self _
  let Z := scalar S b
  let T (j : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A D Z hb j
  have smoothT (j : ℕ) : SmoothTensor EndModel (T j) :=
    EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D Z hb j
  have hword (j : ℕ) (q : P) (hq : q ∈ U)
      (v : Fin (tensorRank 0 j) → Tan q) :
      T j q v = (iteratedDeriv j η (τ q) * ∏ i, mvfderiv (𝓡 4) τ q (v i)) • I q := by
    induction j generalizing q with
    | zero =>
      letI : IsEmpty (Fin (tensorRank 0 0)) := inferInstanceAs (IsEmpty (Fin 0))
      rw [iteratedDeriv_zero,Finset.prod_of_isEmpty,mul_one]
      change b q • unit0 S q v = η (τ q) • I q
      exact congrArg (fun t : ℝ => t • I q) (he hq)
    | succ j ih =>
      let a := tensorRank 0 j
      choose X hX hXq using fun i : Fin (a+1) =>
        original_global_smooth_vector_field_with_value q (v i)
      let Y : Fin a → Field := fun i => X i.succ
      let M (i : Fin a) := Function.update Y i (leviCivitaFormula g (Y i) (X 0))
      let σ : EndSection E := fun p => T j p (fun i => Y i p)
      have hσ : SmoothEndSection E H σ :=
        contMDiffOn_univ.mp (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H
          (T j) (smoothT j) Set.univ isOpen_univ Y (fun i => (hX i.succ).contMDiffOn))
      let c (p : P) (v : Fin a → Tan p) := iteratedDeriv j η (τ p) *
        ∏ i, mvfderiv (𝓡 4) τ p (v i)
      let f : P → ℝ := fun p => c p (fun i => Y i p)
      let main := iteratedDeriv (j+1) η (τ q) *
        (mvfderiv (𝓡 4) τ q (X 0 q) * ∏ i, mvfderiv (𝓡 4) τ q (Y i q))
      obtain ⟨hf,hd⟩ := coefficient_step g τ hτ q (hF q hq) η hη j a (X 0) Y (hX 0)
        (fun i => hX i.succ)
      change mvfderiv (𝓡 4) f q (X 0 q) =
        main + ∑ i, c q (fun l => M i l q) at hd
      have e : ∀ᶠ p in 𝓝 q, σ p = (f • I) p := by
        filter_upwards [hU.mem_nhds hq] with p hp
        exact ih p hp _
      have hI := (smoothI q).mdifferentiableAt (by simp)
      have hgerm : D.val σ q = D.val (f • I) q :=
        D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          ((hσ q).mdifferentiableAt (by simp)) (hf.smul_section hI)
          (Filter.univ_mem : (Set.univ : Set P) ∈ 𝓝 q) e
      have hmain : D.val σ q (X 0 q) =
          (main + ∑ i, c q (fun l => M i l q)) • I q := by
        rw [hgerm,D.val.isCovariantDerivativeOnUniv.leibniz hI hf,
          parallel]
        change f q • (0 : EndFiber E q) + mvfderiv (𝓡 4) f q (X 0 q) • I q = _
        rw [smul_zero,zero_add]
        exact congrArg (· • I q) hd
      have hfirst := (EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H
        g D.val (T j) (smoothT j) q X
        (fun i => ((hX i) q).mdifferentiableAt (by simp))).symm
      have hnext : T (j+1) q =
          EndHigherCovariantJets.endFirstTensor E H g D.val (T j) (smoothT j) q :=
        congrFun (EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D Z hb j) q
      rw [← show (fun i => X i q) = v from funext hXq,hnext]
      refine hfirst.trans ?_
      change _ = (iteratedDeriv (j+1) η (τ q) *
        ∏ i : Fin (a+1), mvfderiv (𝓡 4) τ q (X i q)) • I q
      rw [Fin.prod_univ_succ]
      change D.val σ q (X 0 q) - (∑ i, T j q (fun l => M i l q)) = main • I q
      have eq (i : Fin a) : T j q (fun l => M i l q) = c q (fun l => M i l q) • I q :=
        ih q hq _
      simp only [hmain,eq,add_smul,Finset.sum_smul,add_sub_cancel_right]
  intro j q hq v
  have h := congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value
    E H g A D Z hb j q) v
  exact h.symm.trans (hword j q hq v)

private theorem piLp_two_norm_apply_le.{v₁,v₂} {ι : Type v₁} [Fintype ι] {X : ι → Type v₂}
    [∀ i, NormedAddCommGroup (X i)] (x : PiLp 2 X) (i : ι) :
    ‖x.ofLp i‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i))

private theorem piLp_two_norm_le_sum.{v₁,v₂} {ι : Type v₁} [Fintype ι] {X : ι → Type v₂}
    [∀ i, NormedAddCommGroup (X i)] (x : PiLp 2 X) :
    ‖x‖ ≤ ∑ i : ι, ‖x.ofLp i‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hnon : 0 ≤ ∑ i : ι, ‖x.ofLp i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hnon, ?_⟩
  have hFin (s : Finset ι) : ∑ i ∈ s, ‖x.ofLp i‖ ^ 2 ≤ (∑ i ∈ s, ‖x.ofLp i‖) ^ 2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : 0 ≤ ‖x.ofLp a‖ := norm_nonneg _
      have h2 : 0 ≤ ∑ i ∈ s, ‖x.ofLp i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      nlinarith
  exact hFin Finset.univ

private abbrev WordIndex (j : ℕ) :=
  (Fin (tensorRank 0 j) → Fin 4) × Fin endCoefficientDimension

private def wordCount (j : ℕ) : ℝ := Fintype.card (WordIndex j)

private theorem wordCount_nonneg (j : ℕ) : 0 ≤ wordCount j := by unfold wordCount; positivity

theorem scalar_read_bound :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), Smooth0 S (unit0 S) →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    ∀ (U : Set P) (_ : IsOpen U)
      (τ : P → ℝ) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ),
      (∀ p ∈ U, originalRealScalarJet g τ hτ 2 p = 0) →
    ∀ (b : P → ℝ) (η : ℝ → ℝ),
      Smooth0 S (scalar S b) → ContDiff ℝ ∞ η → EqOn b (η ∘ τ) U →
    ∀ (j : ℕ) (q : P), q ∈ U →
       (∀ i : Fin 4, ‖mvfderiv (𝓡 4) τ q (metricFrame g q i)‖ ≤ 1) →
       ‖R S (scalar S b) j q‖ ≤
         (Fintype.card ((Fin (tensorRank 0 j) → Fin 4) × Fin endCoefficientDimension) : ℝ) * ‖iteratedDeriv j η (τ q)‖ := by
  classical
  intro K disk ν omega S hI G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let E := S.bundle
  let H := S.endGeometry
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro g U hU τ hτ hh b η hb hη he j q hq hunit
  let I := unit0 S q 0
  have hi : ‖I‖ = 1 :=
    GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E H (ContinuousGauge.identity E) q
  let B := endCoefficientBasis
  let CF := CFCMetricReadout.originalFiberIsometry EndModel (V := EndFiber E) q B
  have hc (v : EndFiber E q) (i : Fin endCoefficientDimension) :
      ‖metricFiberCoefficient EndModel B q v i‖ ≤ ‖v‖ :=
    (piLp_two_norm_apply_le (CF v) i).trans (CF.norm_map v).le
  have term (z : WordIndex j) :
      ‖(R S (scalar S b) j q).ofLp z‖ ≤ ‖iteratedDeriv j η (τ q)‖ := by
    let v := fun i => metricFrame g q (z.1 i)
    change ‖1 * metricFiberCoefficient EndModel B q
      (jetAt EndModel g S.nativeEnd.val (scalar S b) j q v) z.2‖ ≤ _
    rw [one_mul]
    refine (hc _ _).trans ?_
    rw [scalar_time_word S hI U hU τ hτ hh b η hb hη he j q hq v,norm_smul,norm_mul,norm_prod,
      hi,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hunit _))
  refine (piLp_two_norm_le_sum _).trans ?_
  refine (Finset.sum_le_sum fun z _ => term z).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

private theorem locally_constant_has_zero_positive_read (hI : Smooth0 S (unit0 S)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (b : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ b →
      ∀ (j : ℕ), 0 < j → ∀ (q : P) (c : ℝ),
      (∀ᶠ p in 𝓝 q, b p = c) → R S (scalar S b) j q = 0 := by
  intro G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro b hb j hj q c hc
  obtain ⟨U,hU,hOp,hq⟩ := mem_nhds_iff.mp hc
  let g := S.metricData.metric
  have same : EqOn b (fun _ => c) U := fun p hp => hU hp
  have flat := constant_open_scalar_jets g b hb U hOp c same
  have hh (p : P) (hp : p ∈ U) : originalRealScalarJet g b hb 2 p = 0 := by
    apply ContinuousMultilinearMap.ext
    intro z
    change Fin 2 → TangentSpace (𝓡 4) p at z
    have e : z = ![z 0,z 1] := by funext i; fin_cases i <;> rfl
    rw [e]
    exact (flat p hp _ _).2
  have hunit (i : Fin 4) : ‖mvfderiv (𝓡 4) b q (metricFrame g q i)‖ ≤ 1 := by
    rw [(flat q hq (metricFrame g q i) 0).1,norm_zero]
    exact zero_le_one
  have h := scalar_read_bound S hI U hOp b hb hh b (fun _ => c)
    (smooth_scale S _ hI _ hb) contDiff_const same j q hq hunit
  rw [iteratedDeriv_const,ite_eq_right hj.ne',norm_zero,mul_zero] at h
  exact norm_le_zero_iff.mp h

private theorem actual_read_measurable (hM : Measured S) (x : Section0 S) (hx : Smooth0 S x)
    (j : ℕ) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    AEStronglyMeasurable (R S x j) S.measure := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  exact (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
    S (fun q => (hM.1 q).2.2.2) hM.2 x hx j).aestronglyMeasurable

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), Smooth0 S (unit0 S) →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    ∀ (U : Set P) (_ : IsOpen U)
      (τ : P → ℝ) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ),
      (∀ p ∈ U, originalRealScalarJet g τ hτ 2 p = 0) →
    ∀ (b : P → ℝ) (η : ℝ → ℝ),
      Smooth0 S (scalar S b) → ContDiff ℝ ∞ η → EqOn b (η ∘ τ) U →
    ∀ (j : ℕ) (q : P), q ∈ U →
       (∀ i : Fin 4, ‖mvfderiv (𝓡 4) τ q (metricFrame g q i)‖ ≤ 1) →
       ‖R S (scalar S b) j q‖ ≤
         (Fintype.card ((Fin (tensorRank 0 j) → Fin 4) × Fin endCoefficientDimension) : ℝ) * ‖iteratedDeriv j η (τ q)‖ := scalar_read_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndTimeWordIsControlledByOneRealDerivative
