import KnotHolonomy.ProofExecution20261113.OriginalAllCompatibleLocalMetricLimitsGiveOneMeasurableFieldOnEveryActualOpenPatch
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets
open OriginalAllCompatibleLocalMetricLimitsGiveOneMeasurableFieldOnEveryActualOpenPatch
set_option maxHeartbeats 1370000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTrueNativeGaugeJetFamilyRepresentsTheSameSmoothApproximationsOnEveryRegularPatch

universe u v

theorem the_compatible_regular_cauchy_limits_recover_the_actual_end_tensors_and_the_same_zeroth_gauge_everywhere :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let g := S.metricData.metric
    let μ := S.measure
    let A₀ := S.reference.val.val
    let D := S.nativeEnd
    let b := ASDWeightedGauge.endCoefficientBasis
    let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
    let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
    let rank := fun j : Fin (S.order+1) => CovariantSobolev.tensorRank 0 j.val
    let Jet := ASDWeightedGauge.WeakJets E S.order
    ∀ {ι : Type v} (W : ι → Set P) (A : ι → ℕ → T 0)
      (hA : ∀ i n, CovariantSobolev.SmoothTensor F (A i n))
      (γ : ASDWeightedGauge.ContinuousGauge E),
      let a₀ := ASDWeightedGauge.gaugeTensor E γ
      let B := fun i (j : Fin (S.order+1)) n =>
        smoothEndJetTensor E H g A₀ D (A i n) (hA i n) j.val
      let Fits := fun i (J : Jet) => J 0 = a₀ ∧
        ∀ j : Fin (S.order+1), Approx (rank j) (W i) (B i j) (J j)
      (∀ i, IsOpen (W i)) → (∀ p, ∃ i, p ∈ W i) →
      (∀ i, Approx 0 (W i) (A i) a₀) →
      (∀ i (j : Fin S.order),
        let f := fun n => R (rank j.succ) (B i j.succ n)
        (∀ n, MemLp (f n) 2 (μ.restrict (W i))) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => f m p - f n p) 2 (μ.restrict (W i)) < ENNReal.ofReal ε) →
      (∀ i i' J J', Fits i J → Fits i' J' → ∀ j : Fin (S.order+1),
        R (rank j) (J j) =ᵐ[μ.restrict (W i ∩ W i')] R (rank j) (J' j)) →
      ∃ J : Jet, J 0 = a₀ ∧ (∀ i, Fits i J) ∧
        ∀ j : Fin (S.order+1), Measurable (R (rank j) (J j)) ∧
          ∀ K : Set P, IsCompact K → MemLp (R (rank j) (J j)) 2 (μ.restrict K) := by
  intro Knot disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro F V T g μ A₀ D b R Approx rank Jet ι W A hA γ a₀ B Fits ho hc hz hp hcomp
  let Y := fun p => EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDWeightedGauge.endCoefficientDimension p)
  have solve (p : ℕ) :=
    local_cauchy_limits_have_measurable_representatives_and_compatible_representatives_glue_on_the_entire_cover.{_, v}
      (P := P) μ (E := Y p)
  let inv : (p : ℕ) → (P → Y p) → T p :=
    fun p f q => pointInverse E H g standardEndBasis q (f q)
  have read_inv (p : ℕ) (f : P → Y p) : R p (inv p f) = f :=
    recover_array_full_function E H g standardEndBasis f
  have zeroFit (i : ι) : Approx (rank 0) (W i) (B i 0) a₀ := by
    have he : B i 0 = A i := funext fun n =>
      smoothEndJetTensor_zero E H g A₀ D (A i n) (hA i n)
    rw [he]
    exact hz i
  have localFit (i : ι) : ∃ J : Jet, Fits i J := by
    have pos (j : Fin S.order) : ∃ a : T (rank j.succ),
        Approx (rank j.succ) (W i) (B i j.succ) a := by
      obtain ⟨f, hm, hl, ht⟩ := (solve (rank j.succ)).1 (W i)
        (fun n => R (rank j.succ) (B i j.succ n)) (hp i j).1 (hp i j).2
      refine ⟨inv (rank j.succ) f, ?_⟩
      unfold Approx
      rw [read_inv]
      refine ⟨?_, hm, (hp i j).1, hl, ht⟩
      intro n
      exact (globalReadout_stronglyMeasurable E H g standardEndBasis _
        (smoothEndJetTensor_smooth E H g A₀ D (A i n) (hA i n) j.succ.val)).measurable
    choose L hL using pos
    let J : Jet := Fin.cases (motive := fun j => T (rank j)) a₀ L
    refine ⟨J, rfl, ?_⟩
    intro j
    exact Fin.cases (motive := fun k => Approx (rank k) (W i) (B i k) (J k))
      (zeroFit i) hL j
  choose L hL using localFit
  have glue (j : Fin (S.order + 1)) :=
    (solve (rank j)).2 W (fun i => R (rank j) (L i j)) ho hc
      (fun i => ((hL i).2 j).2.2.2.1)
      (fun i i' => hcomp i i' (L i) (L i') (hL i) (hL i') j)
  let Good := fun (j : Fin (S.order + 1)) (a : T (rank j)) =>
    (∀ i, Approx (rank j) (W i) (B i j) a) ∧ Measurable (R (rank j) a) ∧
      ∀ K : Set P, IsCompact K → MemLp (R (rank j) a) 2 (μ.restrict K)
  have goodZero : Good 0 a₀ := by
    obtain ⟨f, _, _, hK, hu⟩ := glue 0
    have he : R (rank 0) a₀ =ᵐ[μ] f := by
      apply hu
      intro i
      rw [(hL i).1]
    refine ⟨zeroFit, ?_, fun K hk => (hK K hk).ae_eq (ae_restrict_of_ae he.symm)⟩
    rcases isEmpty_or_nonempty P with h | hx
    · exact measurable_of_empty _
    · obtain ⟨i, _⟩ := hc (Classical.choice hx)
      exact (hz i).2.1
  have goodPos (j : Fin S.order) : ∃ a : T (rank j.succ), Good j.succ a := by
    obtain ⟨f, hm, he, hK, _⟩ := glue j.succ
    refine ⟨inv (rank j.succ) f, ?_⟩
    unfold Good Approx
    rw [read_inv]
    refine ⟨?_, hm, hK⟩
    intro i
    obtain ⟨h₁, _, h₂, h₃, h₄⟩ := (hL i).2 j.succ
    refine ⟨h₁, hm, h₂, h₃.ae_eq (he i).symm, ?_⟩
    refine h₄.congr' (Filter.Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
    exact (he i).symm.mono fun x hx => congrArg (fun z => R (rank j.succ) (B i j.succ n) x - z) hx
  choose Z hZ using goodPos
  let J : Jet := Fin.cases (motive := fun j => T (rank j)) a₀ Z
  have hJ (j : Fin (S.order + 1)) : Good j (J j) :=
    Fin.cases (motive := fun k => Good k (J k)) goodZero hZ j
  exact ⟨J, rfl, fun i => ⟨rfl, fun j => (hJ j).1 i⟩, fun j => (hJ j).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneTrueNativeGaugeJetFamilyRepresentsTheSameSmoothApproximationsOnEveryRegularPatch
