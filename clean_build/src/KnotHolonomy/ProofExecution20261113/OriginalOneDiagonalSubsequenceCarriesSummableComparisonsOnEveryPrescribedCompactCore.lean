import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
set_option maxHeartbeats 110000000
open OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
set_option maxHeartbeats 117000000
set_option maxRecDepth 52000
open OriginalPointwisePhysicalLiftsGiveASingleContinuousActionOnTheWholeOpenCore OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle
set_option maxHeartbeats 140000000
open OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood
set_option maxHeartbeats 145000000
def KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalSubsequenceCarriesSummableComparisonsOnEveryPrescribedCompactCore.SameSummablePhysicalSteps.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (K : ℕ → Set (Completion.Ambient disk)) : Prop :=
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let V₀ := fun i => α i ⁻¹' valid i
    let q := fun i => proj i ∘ α i
    let e := S4StereographicMetric.basis
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let X₀ := ASDWeightedGauge.OriginalTotal E
    let Good := fun (U : Set P) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
      let Z₀ := (fun z : X₀ => z.proj) ⁻¹' U
      (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
      (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
      ContinuousOn (fun z : X₀ => (⟨z.proj, g z.proj z.snd⟩ : X₀)) Z₀ ∧
      ContinuousOn (fun z : X₀ => (⟨z.proj, (g z.proj).symm z.snd⟩ : X₀)) Z₀
    ∀ d : ℕ,
      let Z := K d
      let idx := fun n => ψ (d + n)
      ∃ (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥D₀),
        (∀ p ∈ Z, ∃ W : ↥C₀, p ∈ W.val) ∧
        (∀ W : ↥C₀,
          let i := (τ W).val
          let X := V₀ i ∩ q i ⁻¹' W.val
          IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
            IsOpen X ∧ X ⊆ B₂) ∧
        let U := {p : P | ∃ W : ↥C₀, p.val ∈ W.val}
        IsOpen U ∧ (∀ p : P, p.val ∈ Z → p ∈ U) ∧
        ∃ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (Y : ↥C₀ → ℕ → E4 → Matrix2),
          (∀ n, Good U (g n)) ∧
          ∀ W : ↥C₀,
            let i := (τ W).val
            let X := V₀ i ∩ q i ⁻¹' W.val
            (∀ᵐ z ∂(volume : Measure E4).restrict X,
              ∃ p : P, q i z = p.val ∧ ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
            ∀ n, ContDiffOn ℝ 1 (Y W n) X ∧
              ∀ z ∈ X, Y W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                (∀ j, ‖fderiv ℝ (Y W n) z (e j) + matrixRead (F (τ W) (idx n) j z) * Y W n z -
                  Y W n z * matrixRead (F (τ W) (idx (n+1)) j z)‖ ≤ (1/2 : ℝ)^n) ∧
                ∀ p : P, q i z = p.val → ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
                  Frame i (α i z) p A → ∀ v, op (Y W n z) (A v) = A (g n p v)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalSubsequenceCarriesSummableComparisonsOnEveryPrescribedCompactCore

universe u

/- The stage k constraints are indexed by all decompositions k = d+n.
The two arguments of N are independent. In particular we never require
monotonicity in the exponent, even for a fixed cover. -/
private theorem finite_stage_bounds
    (N : ℕ → ℕ → ℕ) :
    ∃ b : ℕ → ℕ, ∀ d n : ℕ, N d n ≤ b (d + n) := by
  let row := fun (k d : ℕ) => N d (k - d)
  let b := fun k : ℕ => ∑ d ∈ Finset.range (k + 1), row k d
  refine ⟨b, ?_⟩
  intro d n
  have hd : d ∈ Finset.range (d + n + 1) := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.le_add_right d n)
  have hterm : row (d + n) d = N d n := by
    change N d (d + n - d) = N d n
    rw [Nat.add_sub_cancel_left]
  calc
    N d n = row (d + n) d := hterm.symm
    _ ≤ ∑ j ∈ Finset.range (d + n + 1), row (d + n) j :=
      Finset.single_le_sum
        (f := row (d + n)) (fun j _ => Nat.zero_le _) hd
    _ = b (d + n) := rfl

/- Include the initial bound at stage zero. The recursion uses the new
bound even if it is smaller than the previous one. -/
private theorem increasing_majorant
    (b : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ k, b k ≤ r k := by
  let r : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) (b 0)
      (fun k prev => max (prev + 1) (b (k + 1)))
  have hstep (k : ℕ) :
      r (k + 1) = max (r k + 1) (b (k + 1)) := rfl
  have hinc : StrictMono r := by
    apply strictMono_nat_of_lt_succ
    intro k
    calc
      r k < r k + 1 := Nat.lt_succ_self _
      _ ≤ max (r k + 1) (b (k + 1)) := le_max_left _ _
      _ = r (k + 1) := (hstep k).symm
  refine ⟨r, hinc, ?_⟩
  intro k
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [hstep]
    exact le_max_right _ _

/- A comparison is requested for a pair, with the very same threshold
on the two indices. The bound for the right index comes from strict
increase and the *left* stage. -/
private theorem diagonal_pairs
    (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (htail : ∀ d n : ℕ, ∃ N : ℕ,
      ∀ a ≥ N, ∀ b ≥ N, R d n a b) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ d n : ℕ, R d n (r (d + n)) (r (d + (n + 1))) := by
  choose N hN using htail
  obtain ⟨bound, hbound⟩ := finite_stage_bounds N
  obtain ⟨r, hr, hmajor⟩ := increasing_majorant bound
  refine ⟨r, hr, ?_⟩
  intro d n
  have hleft : N d n ≤ r (d + n) :=
    (hbound d n).trans (hmajor (d + n))
  have hnext : d + n < d + (n + 1) :=
    Nat.lt_succ_self (d + n)
  have hright : N d n ≤ r (d + (n + 1)) :=
    hleft.trans (hr hnext).le
  exact hN d n (r (d + n)) hleft (r (d + (n + 1))) hright

/- Select the physical action before selecting readings. For a fixed
time all windows therefore refer to one action. The order of the two
variables of the resulting readings matches the window-wise conclusion. -/
private theorem common_actions_and_readings
    {Action : Type*} {Window : Type*}
    (Good : Action → Prop)
    (Read : ℕ → Action → Window → (E4 → Matrix2) → Prop)
    (hs : ∀ n : ℕ, ∃ g : Action, Good g ∧
      ∀ W : Window, ∃ Y : E4 → Matrix2, Read n g W Y) :
    ∃ (g : ℕ → Action) (Y : Window → ℕ → E4 → Matrix2),
      (∀ n, Good (g n)) ∧
      ∀ W n, Read n (g n) W (Y W n) := by
  choose g hg using hs
  have hg_all : ∀ n, Good (g n) := fun n => (hg n).1
  have hwindow (W : Window) (n : ℕ) :
      ∃ Y : E4 → Matrix2, Read n (g n) W Y :=
    (hg n).2 W
  choose Y hY using hwindow
  exact ⟨g, Y, hg_all, hY⟩

theorem one_strict_diagonal_choice_supplies_the_same_comparison_steps_on_each_compact_core_from_its_own_index_on :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (K : ℕ → Set (Completion.Ambient disk)),
    (∀ d, IsCompact (K d)) → StrictMono ψ →
    SameContinuousPhysicalErrors S D₀ α O ψ F →
    ∃ r : ℕ → ℕ, StrictMono r ∧ StrictMono (ψ ∘ r) ∧
      SameSummablePhysicalSteps S D₀ α O (ψ ∘ r) F K := by
  intro Knot disk ν omega S D₀ α O ψ F K hK hψ herrors
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let P := ASDGeometry.Complement G
  letI : MeasurableSpace P := borel _
  let I := P ⊕ Completion.Surface disk
  let C := fun s => S.atlas.charts s
  let χ := fun a : P => extChartAt (𝓡 4) a
  let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
  let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
    (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
  let obs := fun i : I => Sum.elim
    (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
      (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
    (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
      if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
        (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
  let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
    (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
  let M := Completion.Ambient disk
  let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
  let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
    ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
      ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
        A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
  let V₀ := fun i => α i ⁻¹' valid i
  let q := fun i => proj i ∘ α i
  let e := S4StereographicMetric.basis
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  let X₀ := ASDWeightedGauge.OriginalTotal E
  let Good := fun (U : Set P) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) =>
    let Z₀ := (fun z : X₀ => z.proj) ⁻¹' U
    (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
    (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
    ContinuousOn (fun z : X₀ => (⟨z.proj, g z.proj z.snd⟩ : X₀)) Z₀ ∧
    ContinuousOn (fun z : X₀ => (⟨z.proj, (g z.proj).symm z.snd⟩ : X₀)) Z₀

  -- Both choices precede the quantification over the error tolerance.
  have hcores (d : ℕ) := herrors (K d) (hK d)
  let cover : ℕ → Finset (Set M) :=
    fun d => Classical.choose (hcores d)
  have hlabels (d : ℕ) := Classical.choose_spec (hcores d)
  let label : ∀ d, ↥(cover d) → ↥D₀ :=
    fun d => Classical.choose (hlabels d)
  have hfixed (d : ℕ) := Classical.choose_spec (hlabels d)
  let U := fun d => {p : P | ∃ W : ↥(cover d), p.val ∈ W.val}
  let Action := ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p
  let tol : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have htol (n : ℕ) : 0 < tol n :=
    pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n

  -- Keep the two sample arguments separate from the exponent. This
  -- allows arbitrary tails of ψ to be used before specializing to r.
  let Reading := fun (d n a b : ℕ) (g : Action) (W : ↥(cover d))
      (Y : E4 → Matrix2) =>
    let i := (label d W).val
    let X := V₀ i ∩ q i ⁻¹' W.val
    ContDiffOn ℝ 1 Y X ∧
    (∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ j, ‖fderiv ℝ Y z (e j) +
        matrixRead (F (label d W) (ψ a) j z) * Y z -
        Y z * matrixRead (F (label d W) (ψ b) j z)‖ < tol n) ∧
    (∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∃ p : P, q i z = p.val ∧
        ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
    ∀ z ∈ X, ∀ p : P, q i z = p.val →
      ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A →
        ∀ v, op (Y z) (A v) = A (g p v)
  let Pair := fun d n a b : ℕ =>
    ∃ g : Action, Good (U d) g ∧
      ∀ W : ↥(cover d), ∃ Y : E4 → Matrix2, Reading d n a b g W Y

  have htail (d n : ℕ) :
      ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N, Pair d n a b := by
    have hsmall := (hfixed d).2.2.2.2 (tol n) (htol n)
    obtain ⟨N, hN⟩ := hsmall
    refine ⟨N, ?_⟩
    intro a ha b hb
    obtain ⟨g, hHerm, hDet, hforward, hinverse, hread⟩ :=
      hN a ha b hb
    have hgood : Good (U d) g :=
      ⟨hHerm, hDet, hforward, hinverse⟩
    refine ⟨g, hgood, ?_⟩
    intro W
    exact hread W

  obtain ⟨r, hr, hpairs⟩ := diagonal_pairs Pair htail
  refine ⟨r, hr, hψ.comp hr, ?_⟩
  intro d
  have hcover : ∀ p ∈ K d, ∃ W : ↥(cover d), p ∈ W.val :=
    (hfixed d).1
  have hgeometry :
      ∀ W : ↥(cover d),
        let i := (label d W).val
        let X := V₀ i ∩ q i ⁻¹' W.val
        IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
          IsOpen X ∧ X ⊆ B₂ :=
    (hfixed d).2.1
  have hopen : IsOpen (U d) := (hfixed d).2.2.1
  have hsubset : ∀ p : P, p.val ∈ K d → p ∈ U d :=
    (hfixed d).2.2.2.1
  refine ⟨cover d, label d, hcover, hgeometry, hopen, hsubset, ?_⟩

  let Read := fun n : ℕ =>
    Reading d n (r (d + n)) (r (d + (n + 1)))
  have hsteps : ∀ n : ℕ, ∃ g : Action, Good (U d) g ∧
      ∀ W : ↥(cover d), ∃ Y : E4 → Matrix2, Read n g W Y :=
    hpairs d
  obtain ⟨g, Y, hgood, hY⟩ :=
    common_actions_and_readings (Good (U d)) Read hsteps
  refine ⟨g, Y, hgood, ?_⟩
  intro W
  -- The domain and its frame predicate have no dependence on n.
  -- The equality of the actions, however, is taken from each step.
  let i := (label d W).val
  let X := V₀ i ∩ q i ⁻¹' W.val
  have hae :
      ∀ᵐ z ∂(volume : Measure E4).restrict X,
        ∃ p : P, q i z = p.val ∧
          ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A :=
    (hY W 0).2.2.1
  refine ⟨hae, ?_⟩
  intro n
  have hn := hY W n
  refine ⟨hn.1, ?_⟩
  intro z hz
  let idx := fun m : ℕ => (ψ ∘ r) (d + m)
  have hpoint :
      Y W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ j, ‖fderiv ℝ (Y W n) z (e j) +
        matrixRead (F (label d W) (idx n) j z) * Y W n z -
        Y W n z * matrixRead (F (label d W) (idx (n + 1)) j z)‖ < tol n :=
    hn.2.1 z hz
  refine ⟨hpoint.1, ?_, ?_⟩
  · intro j
    exact (hpoint.2 j).le
  · have hsame :
        ∀ p : P, q i z = p.val →
          ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A →
            ∀ v, op (Y W n z) (A v) = A (g n p v) :=
      hn.2.2.2 z hz
    exact hsame

end KnotHolonomy.ProofExecution20261113.OriginalOneDiagonalSubsequenceCarriesSummableComparisonsOnEveryPrescribedCompactCore
