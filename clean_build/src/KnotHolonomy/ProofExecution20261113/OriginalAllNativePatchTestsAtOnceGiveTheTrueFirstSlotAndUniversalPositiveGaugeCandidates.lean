import KnotHolonomy.ProofExecution20261113.OriginalTheLocalMetricCauchyTestsSupplyOneActualWeakGaugeFamilyUpToItsPositiveTailBounds
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothEndTensorEntersItsActualL2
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

set_option maxHeartbeats 1450000000
set_option maxRecDepth 160000
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalTheLocalMetricCauchyTestsSupplyOneActualWeakGaugeFamilyUpToItsPositiveTailBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalAllNativePatchTestsAtOnceGiveTheTrueFirstSlotAndUniversalPositiveGaugeCandidates

universe u

private theorem pullback_integrable_of_local_and_exterior
    {X Y B : Type*} [MeasurableSpace X] [TopologicalSpace Y] [NormedAddCommGroup B]
    (proj : X → Y) (μ : Measure X) (f : X → B) (hf : AEStronglyMeasurable f μ)
    (hl : ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ MemLp f 2 (μ.restrict (proj ⁻¹' U)))
    (he : ∃ K : Set Y, IsCompact K ∧ MemLp f 2 (μ.restrict (proj ⁻¹' Kᶜ))) :
    MemLp f 2 μ := by
  obtain ⟨K, hK, htail⟩ := he
  let q := fun x => ‖f x‖ ^ 2
  have sq (U : Set Y) (h : MemLp f 2 (μ.restrict (proj ⁻¹' U))) :
      IntegrableOn q (proj ⁻¹' U) μ :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have core : IntegrableOn q (proj ⁻¹' K) μ := by
    refine hK.induction_on (p := fun U => IntegrableOn q (proj ⁻¹' U) μ) ?_ ?_ ?_ ?_
    · rw [Set.preimage_empty]
      exact integrableOn_empty
    · intro s t h ht
      exact ht.mono_set (Set.preimage_mono h)
    · intro s t hs ht
      exact hs.union ht
    · intro x _
      obtain ⟨U, ho, hx, hu⟩ := hl x
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx), sq U hu⟩
  apply (memLp_two_iff_integrable_sq_norm hf).mpr
  have total := core.union (sq Kᶜ htail)
  rw [← Set.preimage_union, Set.union_compl_self, Set.preimage_univ, integrableOn_univ] at total
  exact total

theorem one_global_gauge_jet_fits_every_passing_patch_and_only_local_axis_and_exterior_integrals_remain :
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
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let rank := fun j : ℕ => CovariantSobolev.tensorRank 0 j
    let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
    let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
    let M := Completion.Ambient disk
    let Jet := ASDWeightedGauge.WeakJets E S.order
    S.GeometryConditions → Measured S →
    ∀ γ : ASDWeightedGauge.ContinuousGauge E,
      let a₀ := ASDWeightedGauge.gaugeTensor E γ
      let Good := fun (W : Set P) (a : ℕ → T 0)
          (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)) =>
        IsOpen W ∧ Approx 0 W a a₀ ∧
        ∀ j : Fin S.order,
          let f := fun n => R (rank j.succ.val)
            (smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.succ.val)
          (∀ n, MemLp (f n) 2 (μ.restrict W)) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            eLpNorm (fun p => f m p - f n p) 2 (μ.restrict W) < ENNReal.ofReal ε
      let Fits := fun (J : Jet) =>
        ∀ (W : Set P) (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)),
          Good W a ha → ∀ j : Fin (S.order+1), Approx (rank j.val) W
            (fun n => smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.val) (J j)
      let Admit := fun (J : Jet) =>
        (∀ j : Fin S.order, CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
          ASDWeightedGauge.endCoefficientBasis (J j.castSucc) (J j.succ)) ∧
        ∀ j : Fin S.order, MemLp (CovariantWeakSobolev.weightedTensor F g
          ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (J j.succ)) 2 μ
      ∀ (hm : 0 < S.order),
        (∀ p : P, ∃ (W : Set P) (a : ℕ → T 0)
          (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)), p ∈ W ∧ Good W a ha) →
        ∃ J : Jet, J 0 = a₀ ∧ Fits J ∧
          (∀ (W : Set P) (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)),
            Good W a ha → Approx 1 W (fun n => endFirstTensor E H g S.nativeEnd.val (a n) (ha n))
              (J (⟨1,Nat.succ_lt_succ hm⟩ : Fin (S.order+1)))) ∧
          (∀ j : Fin (S.order+1), Measurable (R (rank j.val) (J j)) ∧
            ∀ K : Set P, IsCompact K → MemLp (R (rank j.val) (J j)) 2 (μ.restrict K)) ∧
          let L := fun (j : Fin S.order) (Z : Set M) =>
            MemLp (R (rank j.succ.val) (J j.succ)) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' Z))
          ((∀ j : Fin S.order, ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ L j U) →
            (∀ j : Fin S.order, ∃ K : Set M, IsCompact K ∧ L j Kᶜ) → Admit J) := by
  intro Knot disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P F V T
  let _ : MeasurableSpace P := borel _
  intro g μ rank R Approx M Jet hgeom hmeas γ a₀ Good Fits Admit hm hcover
  let I := {z : Set P × (ℕ → T 0) // ∃ ha, Good z.1 z.2 ha}
  let W : I → Set P := fun i => i.val.1
  let A : I → ℕ → T 0 := fun i => i.val.2
  let hA : ∀ i n, CovariantSobolev.SmoothTensor F (A i n) :=
    fun i => Classical.choose i.property
  have pass (i : I) : Good (W i) (A i) (hA i) := Classical.choose_spec i.property
  have cover : ∀ p : P, ∃ i : I, p ∈ W i := by
    intro p
    obtain ⟨U, a, ha, hp, hg⟩ := hcover p
    exact ⟨⟨(U, a), ha, hg⟩, hp⟩
  obtain ⟨J, hzero, hfit, hreg, hadmit⟩ :=
    one_family_of_genuine_smooth_local_cauchy_approximants_supplies_every_original_gauge_jet_and_admission_upon_positive_integrability
      S hgeom hmeas hm W A hA γ (fun i => (pass i).1) cover
        (fun i => (pass i).2.1) (fun i => (pass i).2.2)
  have fits : Fits J := by
    intro U a ha hg j
    exact (hfit ⟨(U, a), ha, hg⟩).2 j
  refine ⟨J, hzero, fits, ?_, fun j => ⟨(hreg j).1, (hreg j).2.1⟩, ?_⟩
  · intro U a ha hg
    exact fits U a ha hg ⟨1, Nat.succ_lt_succ hm⟩
  · intro L hlocal hext
    have allLp : ∀ j : Fin S.order, MemLp (R (rank j.succ.val) (J j.succ)) 2 μ := by
      intro j
      exact @pullback_integrable_of_local_and_exterior P M _ (borel P) _ _ (Subtype.val : P → M) μ
        (R (rank j.succ.val) (J j.succ)) (hreg j.succ).1.aestronglyMeasurable
        (hlocal j) (hext j)
    exact ⟨(hadmit allLp).1, (hadmit allLp).2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalAllNativePatchTestsAtOnceGiveTheTrueFirstSlotAndUniversalPositiveGaugeCandidates
