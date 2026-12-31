import KnotHolonomy.ProofExecution20261113.OriginalAllNativePatchTestsAtOnceGiveTheTrueFirstSlotAndUniversalPositiveGaugeCandidates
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
open OriginalAllNativePatchTestsAtOnceGiveTheTrueFirstSlotAndUniversalPositiveGaugeCandidates
set_option maxHeartbeats 1650000000
set_option maxRecDepth 172000

namespace KnotHolonomy.ProofExecution20261113.OriginalACommonSquareBoundOnOneWholeLiftControlsTheGenuineGaugeJetEvenAtTheDeletedAxis

universe u

private theorem sublimit {X B : Type*} [MeasurableSpace X] [NormedAddCommGroup B]
    (μ : Measure X) (v : ℕ → X → B) (f : X → B)
    (h : Tendsto (fun n => eLpNorm (fun x => v n x - f x) 2 μ) atTop (𝓝 0))
    (σ : ℕ → ℕ) (hs : StrictMono σ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => v (σ (τ n)) x) atTop (𝓝 (f x)) := by
  exact (tendstoInMeasure_of_tendsto_eLpNorm (μ := μ) (p := 2)
    (f := fun n => v (σ n)) (g := f) (by norm_num) (h.comp hs.tendsto_atTop)).exists_seq_tendsto_ae

private theorem finiteSublimit {X B I : Type*} [MeasurableSpace X] [NormedAddCommGroup B]
    (μ : Measure X) (v : I → ℕ → X → B) (f : I → X → B)
    (h : ∀ i, Tendsto (fun n => eLpNorm (fun x => v i n x - f i x) 2 μ) atTop (𝓝 0))
    (s : Finset I) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, ∀ i ∈ s, Tendsto (fun n => v i (σ n) x) atTop (𝓝 (f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, Filter.Eventually.of_forall (by simp)⟩
  | @insert i s _ ih =>
    obtain ⟨σ, hs, ha⟩ := ih
    obtain ⟨τ, ht, hb⟩ := sublimit μ (v i) (f i) (h i) σ hs
    refine ⟨σ ∘ τ, hs.comp ht, ?_⟩
    filter_upwards [ha, hb] with x hx hy
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hy
    · exact (hx j hj).comp ht.tendsto_atTop

private theorem aeFromOpenPatches {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (p : X → Prop)
    (h : ∀ᵐ x ∂μ, ∃ D : Set X, IsOpen D ∧ x ∈ D ∧ ∀ᵐ y ∂μ.restrict D, p y) :
    ∀ᵐ x ∂μ, p x := by
  let I := {D : Set X // IsOpen D ∧ ∀ᵐ y ∂μ.restrict D, p y}
  let U : I → Set X := Subtype.val
  have ho : ∀ i, IsOpen (U i) := fun i => i.property.1
  obtain ⟨t, ht, he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have hu : ∀ᵐ x ∂μ.restrict (⋃ i, U i), p x := by
    rw [← he, ae_restrict_biUnion_iff U ht p]
    exact fun i _ => i.property.2
  filter_upwards [h, (ae_restrict_iff' (isOpen_iUnion ho).measurableSet).mp hu] with x hx hy
  obtain ⟨D, hd, hxD, hp⟩ := hx
  exact hy (Set.mem_iUnion.mpr ⟨⟨D, hd, hp⟩, hxD⟩)

theorem all_passing_native_tests_and_one_integrable_slot_limit_on_the_lift_suffice_even_when_the_chart_meets_the_axis :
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
          (∀ (j : Fin S.order) (ρ : Measure (Model 4)) (projQ : Model 4 → P) (Z : Set P),
            AEMeasurable projQ ρ → Measure.map projQ ρ ≪ μ →
            (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ.restrict Z ≤ c • Measure.map projQ ρ) →
            let k := rank j.succ.val
            let Word := Fin k → Fin 4
            ∀ (C : ℝ) (v : Word → ℕ → Model 4 → F),
              0 < C →
              (∀ w, (∀ n, MemLp (v w n) 2 ρ) ∧
                ∃ f : Model 4 → F, MemLp f 2 ρ ∧
                  Tendsto (fun n => eLpNorm (fun z => v w n z - f z) 2 ρ) atTop (𝓝 0)) →
              (∀ᵐ z ∂ρ, ∃ (D : Set (Model 4)) (W : Set P) (a : ℕ → T 0)
                (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)),
                IsOpen D ∧ z ∈ D ∧ Good W a ha ∧
                ∀ᵐ y ∂ρ.restrict D, projQ y ∈ W ∧
                  ∀ n,
                    let B := smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.succ.val
                    ‖R k B (projQ y)‖ ≤ C * ∑ w, ‖v w n y‖) →
              MemLp (R k (J j.succ)) 2 (μ.restrict Z)) ∧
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
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ rank R Approx M Jet hgeom hmeas γ a₀ Good Fits Admit hm hcover
  obtain ⟨J, hzero, hfit, hfirst, hreg, hadmit⟩ :=
    one_global_gauge_jet_fits_every_passing_patch_and_only_local_axis_and_exterior_integrals_remain
      S hgeom hmeas γ hm hcover
  refine ⟨J, hzero, hfit, hfirst, hreg, ?_, hadmit⟩
  intro j ρ projQ Z hproj hac hcomp k Word C v _ hv hpatch
  obtain ⟨c, hc, hle⟩ := hcomp
  choose f hf hlim using fun w => (hv w).2
  obtain ⟨σ, hs, hvlim⟩ := finiteSublimit ρ v f hlim Finset.univ
  let b := R k (J j.succ)
  have hb : Measurable b := (hreg j.succ).1
  have hsum : MemLp (fun z => ∑ w, ‖f w z‖) 2 ρ :=
    memLp_finsetSum (f := fun w z => ‖f w z‖) Finset.univ (fun w _ => (hf w).norm)
  have hmap : MemLp b 2 (Measure.map projQ ρ) := by
    apply (memLp_map_measure_iff hb.aestronglyMeasurable hproj).mpr
    refine (hsum.const_mul C).mono' ((hb.aestronglyMeasurable (μ := Measure.map projQ ρ)).comp_aemeasurable hproj) ?_
    apply aeFromOpenPatches
    filter_upwards [hpatch] with z hz
    obtain ⟨D, W, a, ha, ho, hzD, hg, hbound⟩ := hz
    refine ⟨D, ho, hzD, ?_⟩
    let B := fun n => R k
      (smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.succ.val)
    obtain ⟨τ, ht, hτ⟩ := @sublimit P _ (borel P) _ (μ.restrict W) B b
      (hfit W a ha hg j.succ).2.2.2.2 σ hs
    have hμ : ∀ᵐ p ∂μ, p ∈ W →
        Tendsto (fun n => B (σ (τ n)) p) atTop (𝓝 (b p)) :=
      (ae_restrict_iff' hg.1.measurableSet).mp hτ
    have hpull := ae_of_ae_map hproj (hμ.filter_mono hac.ae_le)
    filter_upwards [hbound, ae_restrict_of_ae hpull, ae_restrict_of_ae hvlim] with y hy hpy hvy
    have hsumlim : Tendsto (fun n => ∑ w, ‖v w (σ (τ n)) y‖) atTop
        (𝓝 (∑ w, ‖f w y‖)) :=
      tendsto_finsetSum (f := fun w n => ‖v w (σ (τ n)) y‖) (a := fun w => ‖f w y‖)
        Finset.univ (fun w hw => ((hvy w hw).comp ht.tendsto_atTop).norm)
    exact le_of_tendsto_of_tendsto (hpy hy.1).norm (hsumlim.const_mul C)
      (Filter.Eventually.of_forall fun n => hy.2 (σ (τ n)))
  exact (hmap.smul_measure hc).mono_measure hle

end KnotHolonomy.ProofExecution20261113.OriginalACommonSquareBoundOnOneWholeLiftControlsTheGenuineGaugeJetEvenAtTheDeletedAxis
