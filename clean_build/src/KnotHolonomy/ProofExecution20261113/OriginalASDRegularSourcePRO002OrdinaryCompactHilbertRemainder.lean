import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionBounds
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
universe u v


open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativePartitionSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactBodyLeftEstimate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates

/-- The finite collection of the actual compact reads, with its Hilbert norm. -/
def finiteHilbertRead {I X F : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : I → X →L[ℝ] F) : X →L[ℝ] PiLp 2 (fun _ : I => F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi T)

/-- Finite packing preserves compactness of the supplied actual operators. -/
theorem finiteHilbertRead_isCompact {I X F : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : I → X →L[ℝ] F) (hT : ∀ i, IsCompactOperator (T i)) :
    IsCompactOperator (finiteHilbertRead T) := by
  classical
  have hK (i : I) :=
    (isCompactOperator_iff_image_closedBall_subset_compact
      (T i).toLinearMap zero_lt_one).mp (hT i)
  choose K hKcompact hKimage using hK
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (finiteHilbertRead T).toLinearMap zero_lt_one).mpr
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => F)
  refine ⟨e.symm '' Set.pi Set.univ K,
    (isCompact_univ_pi hKcompact).image e.symm.continuous, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨e (finiteHilbertRead T x), ?_, e.symm_apply_apply _⟩
  intro i _
  exact hKimage i ⟨x, hx, rfl⟩

/-- One Hilbert target keeps the original periodic Rellich read and all four
actual compact correction/commutator reads. No quotient or new native source
is introduced by this finite product. -/
abbrev OrdinaryHilbertRemainderSpace (q : ℕ) (H : Type*) :=
  WithLp 2 ((PiLp 2 (fun _ : Fin q => PeriodicBodyL2)) ×
    (PiLp 2 (fun _ : Fin q × Fin 4 => H)))

def ordinaryHilbertRemainder {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {q : ℕ} (J : Fin q → X →L[ℝ] PeriodicBodyL2)
    (K0 Ka C0 Ca : Fin q → X →L[ℝ] H) :
    X →L[ℝ] OrdinaryHilbertRemainderSpace q H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (PiLp 2 (fun _ : Fin q => PeriodicBodyL2))
    (PiLp 2 (fun _ : Fin q × Fin 4 => H))).symm.toContinuousLinearMap.comp
      ((finiteHilbertRead J).prod
        (finiteHilbertRead (fun i : Fin q × Fin 4 =>
          ![K0 i.1, Ka i.1, C0 i.1, Ca i.1] i.2)))

theorem ordinaryHilbertRemainder_isCompact {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {q : ℕ} (J : Fin q → X →L[ℝ] PeriodicBodyL2)
    (K0 Ka C0 Ca : Fin q → X →L[ℝ] H)
    (hCompact : ∀ j, IsCompactOperator (J j) ∧ IsCompactOperator (K0 j) ∧
      IsCompactOperator (Ka j) ∧ IsCompactOperator (C0 j) ∧ IsCompactOperator (Ca j)) :
    IsCompactOperator (ordinaryHilbertRemainder J K0 Ka C0 Ca) := by
  classical
  let A := finiteHilbertRead J
  let four := fun i : Fin q × Fin 4 => ![K0 i.1, Ka i.1, C0 i.1, Ca i.1] i.2
  let B := finiteHilbertRead four
  have hA : IsCompactOperator A :=
    finiteHilbertRead_isCompact J (fun j => (hCompact j).1)
  have hFour (i : Fin q × Fin 4) : IsCompactOperator (four i) := by
    rcases i with ⟨j, k⟩
    fin_cases k
    · exact (hCompact j).2.1
    · exact (hCompact j).2.2.1
    · exact (hCompact j).2.2.2.1
    · exact (hCompact j).2.2.2.2
  have hB : IsCompactOperator B := finiteHilbertRead_isCompact four hFour
  obtain ⟨KA, hKA, hAI⟩ :=
    (isCompactOperator_iff_image_closedBall_subset_compact A.toLinearMap zero_lt_one).mp hA
  obtain ⟨KB, hKB, hBI⟩ :=
    (isCompactOperator_iff_image_closedBall_subset_compact B.toLinearMap zero_lt_one).mp hB
  let pair := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (PiLp 2 (fun _ : Fin q => PeriodicBodyL2))
    (PiLp 2 (fun _ : Fin q × Fin 4 => H))).symm.toContinuousLinearMap
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (ordinaryHilbertRemainder J K0 Ka C0 Ca).toLinearMap zero_lt_one).mpr
  refine ⟨pair '' (KA ×ˢ KB), (hKA.prod hKB).image pair.continuous, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(A x, B x), ⟨hAI ⟨x, hx, rfl⟩, hBI ⟨x, hx, rfl⟩⟩, rfl⟩

/-- Both compact sums are controlled by the very same Hilbert remainder. -/
theorem ordinaryHilbertRemainder_controls_both_sums {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {q : ℕ} (J : Fin q → X →L[ℝ] PeriodicBodyL2)
    (K0 Ka C0 Ca : Fin q → X →L[ℝ] H) (x : X) :
    (∑ j : Fin q, (‖J j x‖ + ‖K0 j x‖ + ‖C0 j x‖)) ≤
      (3 * (q : ℝ)) * ‖ordinaryHilbertRemainder J K0 Ka C0 Ca x‖ ∧
    (∑ j : Fin q, (‖J j x‖ + ‖Ka j x‖ + ‖Ca j x‖)) ≤
      (3 * (q : ℝ)) * ‖ordinaryHilbertRemainder J K0 Ka C0 Ca x‖ := by
  classical
  let R := ordinaryHilbertRemainder J K0 Ka C0 Ca
  let A := finiteHilbertRead J
  let four := fun i : Fin q × Fin 4 => ![K0 i.1, Ka i.1, C0 i.1, Ca i.1] i.2
  let B := finiteHilbertRead four
  have hA : ‖A x‖ ≤ ‖R x‖ :=
    WithLp.norm_fst_le (PiLp 2 (fun _ : Fin q => PeriodicBodyL2)) (R x)
  have hB : ‖B x‖ ≤ ‖R x‖ :=
    WithLp.norm_snd_le (PiLp 2 (fun _ : Fin q => PeriodicBodyL2)) (R x)
  have hJ (j : Fin q) : ‖J j x‖ ≤ ‖R x‖ :=
    (PiLp.norm_apply_le (A x) j).trans hA
  have hFour (j : Fin q) (k : Fin 4) :
      ‖(![K0 j, Ka j, C0 j, Ca j] k) x‖ ≤ ‖R x‖ :=
    (PiLp.norm_apply_le (B x) (j, k)).trans hB
  have hSum (U V : Fin q → X →L[ℝ] H)
      (hU : ∀ j, ‖U j x‖ ≤ ‖R x‖) (hV : ∀ j, ‖V j x‖ ≤ ‖R x‖) :
      (∑ j : Fin q, (‖J j x‖ + ‖U j x‖ + ‖V j x‖)) ≤
        (3 * (q : ℝ)) * ‖R x‖ := by
    calc
      _ ≤ ∑ _j : Fin q, (3 * ‖R x‖) := by
        apply Finset.sum_le_sum
        intro j _
        have h1 := hJ j
        have h2 := hU j
        have h3 := hV j
        linarith
      _ = (3 * (q : ℝ)) * ‖R x‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  exact ⟨hSum K0 C0 (fun j => hFour j 0) (fun j => hFour j 2),
    hSum Ka Ca (fun j => hFour j 1) (fun j => hFour j 3)⟩

/-- The local left bound in the exact form consumed by a compact-remainder
argument: one compact operator into an explicit complete Hilbert target. -/
def SameOrdinaryCutoffHilbertLeftBounds
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P0 Pa : X →L[ℝ] H) (Mχ : X →L[ℝ] X) : Prop :=
  ∃ (q : ℕ) (R : X →L[ℝ] OrdinaryHilbertRemainderSpace q H),
    IsCompactOperator R ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      ‖Mχ x‖ ≤ C * (‖P0 x‖ + ‖R x‖) ∧
      ‖Mχ x‖ ≤ C * (‖Pa x‖ + ‖R x‖)

theorem actual_finite_ordinary_left_bounds_have_one_compact_Hilbert_remainder
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P0 Pa : X →L[ℝ] H) (Mχ : X →L[ℝ] X)
    (h : SameOrdinaryCutoffLeftBounds P0 Pa Mχ) :
    SameOrdinaryCutoffHilbertLeftBounds P0 Pa Mχ := by
  classical
  obtain ⟨q, J, K0, Ka, C0, Ca, hCompact, C, hC, hBounds⟩ := h
  let R := ordinaryHilbertRemainder J K0 Ka C0 Ca
  let n : ℝ := 3 * (q : ℝ) + 1
  have hn : 0 < n := by dsimp only [n]; positivity
  have hn1 : (1 : ℝ) ≤ n := by
    have hq : 0 ≤ 3 * (q : ℝ) := by positivity
    dsimp only [n]
    linarith
  have hn3 : 3 * (q : ℝ) ≤ n := by dsimp only [n]; linarith
  refine ⟨q, R, ordinaryHilbertRemainder_isCompact J K0 Ka C0 Ca hCompact,
    C * n, mul_pos hC hn, ?_⟩
  intro x
  have hRem := ordinaryHilbertRemainder_controls_both_sums J K0 Ka C0 Ca x
  have hFinish (Pop : X →L[ℝ] H) (s : ℝ)
      (hs : s ≤ (3 * (q : ℝ)) * ‖R x‖)
      (hb : ‖Mχ x‖ ≤ C * (‖Pop x‖ + s)) :
      ‖Mχ x‖ ≤ (C * n) * (‖Pop x‖ + ‖R x‖) := by
    have hOp : ‖Pop x‖ ≤ n * ‖Pop x‖ := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hn1 (norm_nonneg (Pop x)))
    have hRem' : s ≤ n * ‖R x‖ := hs.trans
      (mul_le_mul_of_nonneg_right hn3 (norm_nonneg (R x)))
    calc
      ‖Mχ x‖ ≤ C * (‖Pop x‖ + s) := hb
      _ ≤ C * (n * ‖Pop x‖ + n * ‖R x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hOp hRem') hC.le
      _ = (C * n) * (‖Pop x‖ + ‖R x‖) := by ring
  exact ⟨hFinish P0 _ hRem.1 (hBounds x).1,
    hFinish Pa _ hRem.2 (hBounds x).2⟩

/-- On the actual original partition, each ordinary atom has the same P0/Pa
left estimate with one compact Hilbert remainder. This calls the original
ordinary-atom construction and does not add a compact support, preferred-frame,
or inverse-return premise. Axis and both end estimates remain separate. -/
theorem same_original_native_partition_has_one_compact_Hilbert_remainder_on_each_ordinary_body
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let XT := ASDLinearization.SourceSpace μ 1
    let YT := ASDLinearization.TargetSpace μ 1
    let F := EuclideanSpace ℝ (Fin 12)
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IX : X ≃L[ℝ] SX) (IY : Lp F 2 μ ≃L[ℝ] TY)
      (value : X →L[ℝ] Lp F 2 μ)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → F →ₗᵢ[ℝ] OriginalLowTargetValue),
      Function.Injective value →
      (∀ x : X, (fun q => value x q) =ᵐ[μ] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 q) (sourceIndex.symm j)) : F)) →
      (∀ f : Lp F 2 μ, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : YT)).1 0 q,(WithLp.ofLp (IY f : YT)).2 0 q))
          =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (isR : Bool → Prop),
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (aPhys : ASDAdjoint.CovariantTensor S.bundle 1)
        (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference.val.val S.nativeAdjoint 1 S.order),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher aPhys →
      ∀ (P0 Pa Dfreeze : X →L[ℝ] Lp F 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 S.weight aPhys SX TY
          (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) →
        Pa - P0 = Dfreeze → IsCompactOperator Dfreeze →
      ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
        (∀ e, IsOpen (endRegion e)) →
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
      ∃ (q : ℕ) (V : Fin q → Set P) (χ : (Fin q ⊕ Bool) → P → ℝ),
        (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
        (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
        (∀ i : Fin q ⊕ Bool, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
          ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ p : P, ∑ i : Fin q ⊕ Bool, χ i p ^ 2 = 1) ∧
        (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
        (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
        (∀ e : Bool, ∀ p ∈ endRegion e, (2 : ℝ)+2 ≤ r e p →
          χ (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool, i ≠ .inr e → χ i p = 0) ∧
        (∃ O : Fin q → Set (Completion.Ambient disk), ∀ j,
          V j = (fun p : P => p.val) ⁻¹' O j ∧ IsOpen (O j) ∧
          IsCompact (closure (O j)) ∧ ActualBodyPatchDomain S (O j)) ∧
        (∀ (j : Fin q) (s : Completion.Surface disk),
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          ∃ cv : Model 4 → ℝ,
            ContDiffOn ℝ ∞ cv U ∧
            (∀ (k : ℤ), ∀ x ∈ U, cv (ASDAdjoint.deckCoordinates ν k x) = cv x) ∧
            ∀ z : ASDAdjoint.OffAxisSource ν C.chart,
              cv z.val = χ (.inl j) (ASDAdjoint.coverPoint ν C.chart z)) ∧
        (∀ i : Fin q ⊕ Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (χ i)) ∧
        ∃ (B : Set P) (C : ℝ),
          MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧ 0 < C ∧
          (∀ i : Fin q ⊕ Bool,
            (∀ p, ‖χ i p‖ ≤ 1) ∧
            (∀ p, ‖fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)‖ ≤ C) ∧
            (∀ p, ‖(WithLp.toLp 2 (fun k : Fin 4 => mvfderiv (𝓡 4) (χ i) p
              (CovariantSobolev.metricFrame S.metricData.metric p k)) :
              EuclideanSpace ℝ (Fin 4))‖ ≤ 2 * C) ∧
            (∀ p ∉ B, mvfderiv (𝓡 4) (χ i) p = 0)) ∧
          ∃ M : (Fin q ⊕ Bool) → X →L[ℝ] X,
            (∀ i (b : Core), ∃ bχ : Core,
              bχ.val.val = (fun p => χ i p • b.val.val p) ∧
              M i (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) =
                IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ)) ∧
            (∀ i (x : X), (fun p => value (M i x) p) =ᵐ[μ]
              fun p => χ i p • value x p) ∧
            (∀ x : X, ∑ i : Fin q ⊕ Bool, M i (M i x) = x) ∧
            (∑ i : Fin q ⊕ Bool, (M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
            (∀ j : Fin q,
              (∃ s : Completion.Surface disk,
                tsupport (χ (.inl j)) ⊆ (fun p : P => p.val) ⁻¹'
                  (S.atlas.charts s).chart.chart.target) ∨
              SameOrdinaryCutoffHilbertLeftBounds P0 Pa (M (.inl j))) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ XT YT F Core SX TY hSX hTY IX IY value sourceIndex targetFrame
    hInjective hValue hRead isR hRegular aPhys aHigher ha P0 Pa Dfreeze hPa hFreeze hCompactFreeze
    endRegion r hOpen hRegion hR
  obtain ⟨q, V, χ, hV, hCover, hχ, hSquare, hBody, hEnd, hTail,
      hProvenance, hLifts, hOrb, B, C, hB, hCompact, hC, hNorm,
      M, hCore, hM, hSum, hMapSum, hKinds⟩ :=
    same_original_native_partition_has_its_actual_ordinary_body_left_estimates
      S hν hGeom X SX TY hSX hTY IX IY value sourceIndex targetFrame
      hInjective hValue hRead isR hRegular aPhys aHigher ha P0 Pa Dfreeze
      hPa hFreeze hCompactFreeze endRegion r hOpen hRegion hR
  refine ⟨q, V, χ, hV, hCover, hχ, hSquare, hBody, hEnd, hTail,
    hProvenance, hLifts, hOrb, B, C, hB, hCompact, hC, hNorm,
    M, hCore, hM, hSum, hMapSum, ?_⟩
  intro j
  rcases hKinds j with hAxis | hOrdinary
  · exact Or.inl hAxis
  · exact Or.inr
      (actual_finite_ordinary_left_bounds_have_one_compact_Hilbert_remainder
        P0 Pa (M (.inl j)) hOrdinary)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
