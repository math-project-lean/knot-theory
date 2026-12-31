import KnotHolonomy.ProofExecution20261113.OriginalTwoLocalEndApproximationsWithTheSameLowerJetHaveIdenticalCorrectedChartRows
import KnotHolonomy.ProofExecution20261113.OriginalOneTrueNativeGaugeJetFamilyRepresentsTheSameSmoothApproximationsOnEveryRegularPatch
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
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration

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

open OriginalTwoLocalEndApproximationsWithTheSameLowerJetHaveIdenticalCorrectedChartRows OriginalOneTrueNativeGaugeJetFamilyRepresentsTheSameSmoothApproximationsOnEveryRegularPatch
open private originalActualTangentChartBasis originalActualTangentChartBasis_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalChartLebesgueAE_returnsToMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open KnotHolonomy.Dots.Development.GaugeGeometry
set_option maxHeartbeats 1880000000
set_option maxRecDepth 195000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalSmoothGaugeApproximationsAloneRecoverOneGlobalFamilyOfTrueEndJets

universe u v

theorem the_true_local_metric_limits_agree_automatically_at_every_native_rank_and_give_one_global_gauge_jet_family :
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
    S.GeometryConditions →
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
  let _ := G.ambientSecondCountable
  intro F V T g μ A₀ D b R Approx hGeom rank Jet ι W A hA γ a₀ B Fits ho hc hz hp
  refine the_compatible_regular_cauchy_limits_recover_the_actual_end_tensors_and_the_same_zeroth_gauge_everywhere
    S W A hA γ ho hc hz hp ?_
  intro i i' J J' hJ hJ' j
  let r := ASDWeightedGauge.endCoefficientDimension
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
  let N := CountableChartCover.patches (H := Model 4) (F := F) (V := V)
  let Pair := fun (p : ℕ) (U : Set P) (t : T p) (dt : T (p+1)) =>
    ∃ (C : ℕ → T p) (hC : ∀ n, CovariantSobolev.SmoothTensor F (C n)),
      Approx p U C t ∧
      Approx (p+1) U (fun n => endFirstTensor E H g D.val (C n) (hC n)) dt
  have step (p : ℕ) (a a' : T p) (da da' : T (p+1))
      (ha : Pair p (W i) a da) (ha' : Pair p (W i') a' da')
      (he : ∀ᵐ q ∂μ.restrict (W i ∩ W i'), a q = a' q) :
      ∀ᵐ q ∂μ.restrict (W i ∩ W i'), da q = da' q := by
    have hSame := (ae_restrict_iff' ((ho i).inter (ho i')).measurableSet).mp he
    have hLocal :=
      the_same_lower_tensor_on_an_open_overlap_fixes_every_actual_corrected_coefficient_of_the_next_metric_limit
        S hGeom p (W i) (W i') a a' da da' (ho i) (ho i') ha ha' he
    have hPatch (n : ℕ) : ∀ᵐ q ∂μ, q ∈ N n → q ∈ W i ∩ W i' → da q = da' q := by
      cases hn : CountableChartCover.centers (H := Model 4) (F := F) (V := V) n with
      | none =>
          exact Eventually.of_forall (fun q hq => by simp [N, CountableChartCover.patches, hn] at hq)
      | some t =>
          let e := extChartAt (𝓡 4) t
          let τ := trivializationAt F V t
          let part := fun (u : T p) (du : T (p+1)) (β : Fin (p+1) → Fin 4) (l : Fin r) =>
            CovariantWeakSobolev.weakPartialCoefficient F g D.val b u du t (β 0) (Fin.tail β) l
          have hAll : ∀ᵐ q ∂μ, ∀ (β : Fin (p+1) → Fin 4) (l : Fin r), q ∈ e.source →
              e q ∈ O t → e.symm (e q) ∈ W i ∩ W i' →
              part a da β l (e q) = part a' da' β l (e q) :=
            ae_all_iff.mpr fun β => ae_all_iff.mpr fun l =>
              originalChartLebesgueAE_returnsToMetricVolume S hGeom t _
                (hLocal t (β 0) (Fin.tail β) l)
          filter_upwards [hAll, hSame] with q hq hlow hN hw
          have hBoth : q ∈ (chartAt (Model 4) t).source ∩ τ.baseSet := by
            simpa only [N, CountableChartCover.patches, hn, CountableChartCover.neighborhood] using hN
          have hSource : q ∈ e.source := by simpa only [e, extChartAt_source] using hBoth.1
          let z := e q
          let y := e.symm z
          have hy : y = q := e.left_inv hSource
          have hzt : z ∈ e.target := e.map_source hSource
          have hBase : y ∈ τ.baseSet := hy ▸ hBoth.2
          have hDomain : z ∈ O t := ⟨hzt, hBase⟩
          have hyW : y ∈ W i ∩ W i' := by rwa [hy]
          have hya : a y = a' y := by rw [hy]; exact hlow hw
          have hcoeff (δ : Fin p → Fin 4) (k : Fin r) :
              CovariantWeakSobolev.tensorCoefficient F b a t δ k z =
                CovariantWeakSobolev.tensorCoefficient F b a' t δ k z :=
            congrArg (fun Q : TangentSpace (𝓡 4) y [×p]→L[ℝ] V y =>
              b.repr (τ ⟨y, Q (fun j => chartFrame t z (δ j))⟩).2 k) hya
          have hEq : da y = da' y := by
            apply ContinuousMultilinearMap.toMultilinearMap_injective
            apply Module.Basis.ext_multilinear (fun _ : Fin (p+1) => originalActualTangentChartBasis t z hzt)
            intro β
            simp only [originalActualTangentChartBasis_value]
            let L := τ.continuousLinearEquivAt ℝ y hBase
            apply L.injective
            apply b.repr.injective
            ext l
            have hRead : part a da β l z = part a' da' β l z := hq β l hSource hDomain hyW
            have hβ : (Fin.cases (β 0) (Fin.tail β) : Fin (p+1) → Fin 4) = β :=
              Fin.cons_self_tail β
            simp only [part, CovariantWeakSobolev.weakPartialCoefficient, hβ, hcoeff] at hRead
            have hRaw := sub_left_inj.mp (add_right_cancel hRead)
            change b.repr (τ ⟨y, da y (fun j => chartFrame t z (β j))⟩).2 l =
              b.repr (τ ⟨y, da' y (fun j => chartFrame t z (β j))⟩).2 l at hRaw
            rw [← τ.continuousLinearMapAt_apply_of_mem ℝ hBase,
              ← τ.continuousLinearMapAt_apply_of_mem ℝ hBase] at hRaw
            have hL : (L : V y →L[ℝ] F) = τ.continuousLinearMapAt ℝ y :=
              τ.coe_continuousLinearEquivAt_eq' (R := ℝ) hBase
            change b.repr (L (da y (fun j => chartFrame t z (β j)))) l =
              b.repr (L (da' y (fun j => chartFrame t z (β j)))) l
            have hAt (v : V y) : L v = τ.continuousLinearMapAt ℝ y v :=
              congrArg (fun A : V y →L[ℝ] F => A v) hL
            rw [hAt, hAt]
            exact hRaw
          rwa [hy] at hEq
    apply (ae_restrict_iff' ((ho i).inter (ho i')).measurableSet).mpr
    filter_upwards [ae_all_iff.mpr hPatch] with q hq hw
    obtain ⟨n, hn⟩ := CountableChartCover.patches_cover (H := Model 4) (F := F) (V := V) q
    exact hq n hn hw
  have pairFit (k : ι) (L : Jet) (hL : Fits k L) (u : Fin S.order) :
      Pair (rank u.castSucc) (W k) (L u.castSucc) (L u.succ) := by
    refine ⟨B k u.castSucc,
      fun n => smoothEndJetTensor_smooth E H g A₀ D (A k n) (hA k n) u.val,
      hL.2 u.castSucc, ?_⟩
    have hn := hL.2 u.succ
    simp only [B, Fin.val_succ, smoothEndJetTensor_succ] at hn
    exact hn
  have hall (k : Fin (S.order+1)) : ∀ᵐ q ∂μ.restrict (W i ∩ W i'), J k q = J' k q := by
    induction k using Fin.induction with
    | zero => exact Eventually.of_forall fun q => congrFun (hJ.1.trans hJ'.1.symm) q
    | succ u ih =>
        exact step (rank u.castSucc) (J u.castSucc) (J' u.castSucc) (J u.succ) (J' u.succ)
          (pairFit i J hJ u) (pairFit i' J' hJ' u) ih
  filter_upwards [hall j] with q hq
  change globalReadout E H g standardEndBasis (J j) q = globalReadout E H g standardEndBasis (J' j) q
  rw [global_pointReadout, global_pointReadout, hq]

end KnotHolonomy.ProofExecution20261113.OriginalLocalSmoothGaugeApproximationsAloneRecoverOneGlobalFamilyOfTrueEndJets
