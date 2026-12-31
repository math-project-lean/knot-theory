import KnotHolonomy.ProofExecution20261113.OriginalWeakEndCellsDetermineTheSameSignedPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelUsesItsActualClosedSpatialEndGraph
import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open OriginalSelectedScalarSamplesBoundTheirActualSpatialEndRows
open OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap
  (the_same_bounded_physical_slices_have_their_actual_closed_graph_gap)
open OriginalScalarHodgeHasItsActualCompactRestriction
open OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit
open OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPerturbationGradientBochnerBridge
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalSelectedScalarKernelHasItsActualEndModesRemoved
open OriginalScalarEndSamplesHaveTheirActualCompactCurlTests

open OriginalSelectedScalarKernelUsesItsActualClosedSpatialEndGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakEndCellsLiftToTheirSameSpatialPrimitive

end KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakEndCellsLiftToTheirSameSpatialPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakEndCellsLiftToTheirSameSpatialPrimitive

universe u

abbrev GraphBaseMeasure (Kb : Representative) (ν : ℕ) := patchedConeMeasure Kb (ν : ℝ)
abbrev SpatialScalar (Kb : Representative) (ν : ℕ) := Lp ℝ 2 (GraphBaseMeasure Kb ν)
abbrev CurlDivSpace (Kb : Representative) (ν : ℕ) :=
  WithLp 2 (Lp ValueRow 2 (GraphBaseMeasure Kb ν) × SpatialScalar Kb ν)
abbrev HalfRows (Kb : Representative) (ν : ℕ) := AxialSlice (GraphBaseMeasure Kb ν)

def spatialCoordinate (Kb : Representative) (ν : ℕ) (i : Fin 3) :
    Lp ValueRow 2 (GraphBaseMeasure Kb ν) →L[ℝ] SpatialScalar Kb ν :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 (GraphBaseMeasure Kb ν)

def curlRows (Kb : Representative) (ν : ℕ) (Y : Fin 3 → Fin 3 → HalfRows Kb ν) :
    Fin 3 → HalfRows Kb ν :=
  ![Y 1 2 - Y 2 1, Y 2 0 - Y 0 2, Y 0 1 - Y 1 0]

def divRow (Kb : Representative) (ν : ℕ) (Y : Fin 3 → Fin 3 → HalfRows Kb ν) :
    HalfRows Kb ν :=
  -(∑ i : Fin 3, Y i i)

structure SameUncutGraphRows (Kb : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (U : Fin 3 → HalfRows Kb ν) (Y : Fin 3 → Fin 3 → HalfRows Kb ν) where
  a : ℝ → closedGraph Kb ν hn
  aMem : MemLp a 2 Axial
  Q : closedGraph Kb ν hn →L[ℝ] CurlDivSpace Kb ν
  D : ℝ
  gap : ℝ
  D_pos : 0 < D
  gap_pos : 0 < gap
  injectiveAtZero : ∀ b, Q b = 0 → b = 0
  graphNormBound : ∀ b, ‖b‖ ≤ D * ‖Q b‖
  valueGap : ∀ b, gap * ‖(WithLp.ofLp b.val).1‖ ^ 2 ≤ ‖Q b‖ ^ 2
  sameValuesAndJets : ∀ᵐ t ∂Axial, ∀ᵐ q ∂(GraphBaseMeasure Kb ν),
    (∀ i, (WithLp.ofLp (a t).val).1 q i = U i t q) ∧
    (∀ ij : Fin 3 × Fin 3, (WithLp.ofLp (a t).val).2 q ij = Y ij.1 ij.2 t q)
  sameCurlAndDiv : ∀ᵐ t ∂Axial,
    (∀ i, spatialCoordinate Kb ν i (WithLp.ofLp (Q (a t))).1 = curlRows Kb ν Y i t) ∧
    (WithLp.ofLp (Q (a t))).2 = divRow Kb ν Y t

/-- Q is the very operator furnished by the original closed graph theorem.
The comparison does not change either the time or the space representative. -/
private theorem identify_original_Q_on_same_rows (Kb : Representative) (ν : ℕ)
    (hν : 0 < ν) (hn : (ν : ℝ) ≠ 0)
    (U : Fin 3 → HalfRows Kb ν) (Y : Fin 3 → Fin 3 → HalfRows Kb ν)
    (a : ℝ → closedGraph Kb ν hn) (ha : MemLp a 2 Axial)
    (hRows : ∀ᵐ t ∂Axial, ∀ᵐ q ∂(GraphBaseMeasure Kb ν),
      (∀ i, (WithLp.ofLp (a t).val).1 q i = U i t q) ∧
      (∀ ij : Fin 3 × Fin 3, (WithLp.ofLp (a t).val).2 q ij = Y ij.1 ij.2 t q)) :
    ∃ b : SameUncutGraphRows Kb ν hn U Y, b.a = a := by
  obtain ⟨Q,D,gap,hD,hgap,hQ,hzero,hNorm,hGap,_⟩ :=
    the_same_bounded_physical_slices_have_their_actual_closed_graph_gap Kb ν hν hn
  refine ⟨⟨a,ha,Q,D,gap,hD,hgap,hzero,hNorm,hGap,hRows,?_⟩,rfl⟩
  let μ := GraphBaseMeasure Kb ν
  let p : Fin 3 → Fin 3 × Fin 3 := ![(1,2),(2,0),(0,1)]
  let m : Fin 3 → Fin 3 × Fin 3 := ![(2,1),(0,2),(1,0)]
  have hOuterCurl : ∀ᵐ t ∂Axial, ∀ i : Fin 3, curlRows Kb ν Y i t =
      Y (p i).1 (p i).2 t - Y (m i).1 (m i).2 t := by
    apply ae_all_iff.mpr
    intro i
    have hi : curlRows Kb ν Y i = Y (p i).1 (p i).2 - Y (m i).1 (m i).2 := by
      fin_cases i <;> rfl
    rw [hi]
    exact Lp.coeFn_sub _ _
  have hOuterDiv : ∀ᵐ t ∂Axial, divRow Kb ν Y t = -(∑ i : Fin 3, Y i i t) := by
    unfold divRow
    filter_upwards [Lp.coeFn_neg (∑ i : Fin 3, Y i i),
      Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => Y i i)] with t hn' hs
    rw [hn', Pi.neg_apply, hs, Finset.sum_apply]
  filter_upwards [hRows,hOuterCurl,hOuterDiv] with t ht hc hd
  let R := (WithLp.ofLp (Q (a t))).1
  let B := (WithLp.ofLp (Q (a t))).2
  let J := (WithLp.ofLp (a t).val).2
  have hread : ∀ᵐ q ∂μ,
      R q = (WithLp.toLp 2 (![J q (1,2) - J q (2,1),
        J q (2,0) - J q (0,2), J q (0,1) - J q (1,0)] : Fin 3 → ℝ) : ValueRow) ∧
      B q = -(∑ i : Fin 3, J q (i,i)) := hQ (a t)
  have hVec (J₀ : JetRow) (i : Fin 3) :
      (WithLp.toLp 2 (![J₀ (1,2) - J₀ (2,1), J₀ (2,0) - J₀ (0,2),
        J₀ (0,1) - J₀ (1,0)] : Fin 3 → ℝ) : ValueRow) i =
      J₀ (p i) - J₀ (m i) := by
    fin_cases i <;> rfl
  constructor
  · intro i
    have hcoord : ∀ᵐ q ∂μ, (spatialCoordinate Kb ν i R) q = R q i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL R
    change spatialCoordinate Kb ν i R = curlRows Kb ν Y i t
    rw [hc i]
    apply Lp.ext
    filter_upwards [hcoord,hread,ht,
      Lp.coeFn_sub (Y (p i).1 (p i).2 t) (Y (m i).1 (m i).2 t)] with q hq hR hJ hs
    rw [hq,hR.1,hVec,hs,Pi.sub_apply]
    exact congrArg₂ (fun x y : ℝ => x - y) (hJ.2 (p i)) (hJ.2 (m i))
  · change B = divRow Kb ν Y t
    rw [hd]
    apply Lp.ext
    filter_upwards [hread,ht,Lp.coeFn_neg (∑ i : Fin 3, Y i i t),
      Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => Y i i t)] with q hR hJ hn' hs
    rw [hR.2,hn',Pi.neg_apply,hs,Finset.sum_apply]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hJ.2 (i,i))


private theorem aeIncrementOfFourRows {W H : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (μ : Measure ℝ) (hμ : μ univ = ⊤)
    (σ : ℝ) (u v : ℝ → W) (hv : ∀ t, IntegrableOn v (Ioc 1 t) μ)
    (P : Fin 4 → W →L[ℝ] H)
    (sep : ∀ x y, (∀ i, P i x = P i y) → x = y)
    (rows : ∀ i, ∃ w : H, ∀ᵐ t ∂μ,
      P i (u t) - w = σ • ∫ r in Ioc 1 t, P i (v r) ∂μ) :
    ∃ w : W, ∀ᵐ t ∂μ, u t - w = σ • ∫ r in Ioc 1 t, v r ∂μ := by
  let f := fun t => u t - σ • ∫ r in Ioc 1 t, v r ∂μ
  have hc (i : Fin 4) : ∃ c : H, ∀ᵐ t ∂μ, P i (f t) = c := by
    obtain ⟨c,he⟩ := rows i
    refine ⟨c, ?_⟩
    filter_upwards [he] with t ht
    dsimp only [f]
    rw [map_sub, map_smul, ← (P i).integral_comp_comm (hv t), ← ht, sub_sub_cancel]
  choose c hc' using hc
  have hg : ∀ᵐ t ∂μ, ∀ i, P i (f t) = c i := ae_all_iff.mpr hc'
  have : NeZero μ := ⟨fun h => by simp [h] at hμ⟩
  obtain ⟨s,hs⟩ := hg.exists
  refine ⟨f s, ?_⟩
  filter_upwards [hg] with t ht
  have eq : f s = f t := sep _ _ (fun i => (hs i).trans (ht i).symm)
  rw [eq]
  exact sub_sub_cancel _ _

private theorem aeEndLift {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (Q : X →L[ℝ] W) (D : ℝ) (hD : 0 ≤ D) (gap : ∀ v, ‖v‖ ≤ D * ‖Q v‖)
    (μ : Measure ℝ) (hμ : μ univ = ⊤) (σ : ℝ) (a : ℝ → X) (u : ℝ → W) (w : W)
    (hu : MemLp u 2 μ) (ha : ∀ t, IntegrableOn a (Ioc 1 t) μ)
    (h : ∀ᵐ t ∂μ, u t - w = σ • ∫ r in Ioc 1 t, Q (a r) ∂μ) :
    ∃ β : ℝ → X, MemLp β 2 μ ∧
      (∀ᵐ t ∂μ, Q (β t) = u t ∧ ‖β t‖ ≤ D * ‖u t‖) ∧
      ∀ t, β t - β 1 = σ • ∫ r in Ioc 1 t, a r ∂μ := by
  let p := fun t => σ • ∫ r in Ioc 1 t, a r ∂μ
  have hp : ∀ᵐ t ∂μ, Q (p t) = u t - w := by
    filter_upwards [h] with t ht
    unfold p
    rw [map_smul, ht, Q.integral_comp_comm (ha t)]
  have e := (Q.antilipschitz_of_bound (K := ⟨D,hD⟩) gap).isClosedEmbedding Q.uniformContinuous
  have hw : -w ∈ Set.range Q := by
    rw [← e.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    by_contra hn
    have he : MemLp (fun _ : ℝ => ε) 2 μ := by
      apply hu.mono aestronglyMeasurable_const
      filter_upwards [hp] with t ht
      rw [Real.norm_of_nonneg hε.le]
      by_contra! hlt
      apply hn
      refine ⟨Q (p t),⟨p t,rfl⟩,?_⟩
      rwa [ht, dist_comm, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    rcases (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp he with he'|he'
    · exact hε.ne' he'
    · exact he'.ne hμ
  obtain ⟨v,hv⟩ := hw
  let β := fun t => p t - v
  have hb : ∀ᵐ t ∂μ, Q (β t) = u t ∧ ‖β t‖ ≤ D * ‖u t‖ := by
    filter_upwards [hp] with t ht
    have hi : Q (β t) = u t := by
      unfold β
      rw [map_sub, ht, hv, sub_neg_eq_add, sub_add_cancel]
    exact ⟨hi, by simpa only [hi] using gap (β t)⟩
  have hm : AEStronglyMeasurable β μ :=
    e.isEmbedding.aestronglyMeasurable_comp_iff.mp
      (hu.aestronglyMeasurable.congr (hb.mono fun _ ht => ht.1.symm))
  refine ⟨β,hu.of_le_mul hm (hb.mono fun _ ht => ht.2),hb,?_⟩
  intro t
  change p t - v - (p 1 - v) = p t
  rw [sub_sub_sub_cancel_right]
  simp [p]

def zeroDivergenceValue {Kb : Representative} {ν : ℕ} {hn : (ν : ℝ) ≠ 0}
    (b : closedGraph Kb ν hn) : CurlDivSpace Kb ν :=
  WithLp.toLp 2 ((WithLp.ofLp b.val).1,0)

private def curlDivCoordinates (Kb : Representative) (ν : ℕ) :
    Fin 4 → CurlDivSpace Kb ν →L[ℝ] SpatialScalar Kb ν :=
  Fin.cases (WithLp.sndL 2 ℝ (Lp ValueRow 2 (GraphBaseMeasure Kb ν)) (SpatialScalar Kb ν))
    (fun i => (spatialCoordinate Kb ν i).comp
      (WithLp.fstL 2 ℝ (Lp ValueRow 2 (GraphBaseMeasure Kb ν)) (SpatialScalar Kb ν)))

private theorem coordinates_separate (Kb : Representative) (ν : ℕ)
    (v w : CurlDivSpace Kb ν)
    (h : ∀ i, curlDivCoordinates Kb ν i v = curlDivCoordinates Kb ν i w) : v = w := by
  let μ := GraphBaseMeasure Kb ν
  let V := WithLp.ofLp v
  let W := WithLp.ofLp w
  have h₂ : V.2 = W.2 := h 0
  have h₁ : V.1 = W.1 := by
    have hi (i : Fin 3) : ∀ᵐ q ∂μ, V.1 q i = W.1 q i := by
      have he : spatialCoordinate Kb ν i V.1 = spatialCoordinate Kb ν i W.1 := h i.succ
      have hv : ∀ᵐ q ∂μ, (spatialCoordinate Kb ν i V.1) q = V.1 q i :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL V.1
      have hw : ∀ᵐ q ∂μ, (spatialCoordinate Kb ν i W.1) q = W.1 q i :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL W.1
      filter_upwards [hv,hw] with q hv' hw'
      rw [← hv',he,hw']
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr hi] with q hq
    exact PiLp.ext hq
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ValueRow 2 μ) (SpatialScalar Kb ν)).injective
    (Prod.ext h₁ h₂)

private theorem same_graph_locally_integrable {E : Type*} [NormedAddCommGroup E]
    {a : ℝ → E} (ha : MemLp a 2 Axial) (t : ℝ) :
    IntegrableOn a (Ioc 1 t) Axial := by
  let η := (volume : Measure ℝ).restrict (Ioc 1 t)
  have hη : Axial.restrict (Ioc 1 t) = η :=
    Measure.restrict_restrict_of_subset (fun _ h => h.1)
  let : IsFiniteMeasure η := ⟨by simp [η,Real.volume_Ioc]⟩
  change Integrable a (Axial.restrict (Ioc 1 t))
  rw [hη]
  have hm : MemLp a 2 η := hη ▸ ha.restrict (Ioc 1 t)
  exact hm.integrable (by norm_num)

private theorem signed_spatial_primitive_of_same_cells
    (Kb : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0) (σ : ℝ)
    (U : Fin 3 → HalfRows Kb ν) (Y : Fin 3 → Fin 3 → HalfRows Kb ν)
    (b : SameUncutGraphRows Kb ν hn U Y) (hDiv0 : divRow Kb ν Y = 0)
    (T : ∀ i : Fin 3, ∃ w : SpatialScalar Kb ν, ∀ᵐ t ∂Axial,
      U i t - w = σ • ∫ r in Ioc 1 t, curlRows Kb ν Y i r ∂Axial) :
    ∃ β : ℝ → closedGraph Kb ν hn, MemLp β 2 Axial ∧
      (∀ᵐ t ∂Axial, b.Q (β t) = zeroDivergenceValue (b.a t) ∧
        ‖β t‖ ≤ b.D * ‖zeroDivergenceValue (b.a t)‖) ∧
      ∀ t, β t - β 1 = σ • ∫ r in Ioc 1 t, b.a r ∂Axial := by
  let μ := GraphBaseMeasure Kb ν
  let H := SpatialScalar Kb ν
  let V := Lp ValueRow 2 μ
  let X := closedGraph Kb ν hn
  let W := CurlDivSpace Kb ν
  have hX : IsClosed (X : Set (GraphSpace Kb ν)) := by
    change IsClosed (((Submodule.span ℝ (range (graphRead Kb ν hn))).topologicalClosure :
      Submodule ℝ (GraphSpace Kb ν)) : Set (GraphSpace Kb ν))
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  let : CompleteSpace X := hX.completeSpace_coe
  let readValue : X →L[ℝ] V :=
    (WithLp.fstL 2 ℝ V (Lp JetRow 2 μ)).comp X.subtypeL
  let embed : V →L[ℝ] W := (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ V H)
  let u : ℝ → W := fun t => zeroDivergenceValue (b.a t)
  let v : ℝ → W := fun t => b.Q (b.a t)
  have hu : MemLp u 2 Axial := (embed.comp readValue).comp_memLp' b.aMem
  have ha (t : ℝ) : IntegrableOn b.a (Ioc 1 t) Axial :=
    same_graph_locally_integrable b.aMem t
  have hv (t : ℝ) : IntegrableOn v (Ioc 1 t) Axial := b.Q.integrable_comp (ha t)
  have hμ : Axial univ = ⊤ := by simp [Axial, Real.volume_Ioi]
  let P := curlDivCoordinates Kb ν
  have hU (i : Fin 3) : ∀ᵐ r ∂Axial, P i.succ (u r) = U i r := by
    filter_upwards [b.sameValuesAndJets] with t ht
    let F := (WithLp.ofLp (b.a t).val).1
    change spatialCoordinate Kb ν i F = U i t
    have hProj : ∀ᵐ q ∂μ, (spatialCoordinate Kb ν i F) q = F q i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL F
    apply Lp.ext
    filter_upwards [ht,hProj] with q hq hp
    exact hp.trans (hq.1 i)
  have hDiv : ∀ᵐ r ∂Axial, P 0 (v r) = 0 := by
    filter_upwards [b.sameCurlAndDiv,Lp.coeFn_zero H 2 Axial] with t ht hz
    change (WithLp.ofLp (b.Q (b.a t))).2 = 0
    rw [ht.2,hDiv0,hz]; rfl
  have hFTC (i : Fin 4) : ∃ w : H, ∀ᵐ t ∂Axial,
      P i (u t) - w = σ • ∫ r in Ioc 1 t, P i (v r) ∂Axial := by
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨0, Eventually.of_forall fun t => ?_⟩
      have hz : (∫ r in Ioc 1 t, P 0 (v r) ∂Axial) = 0 := by
        rw [integral_congr_ae (ae_restrict_of_ae hDiv)]
        simp
      rw [hz, smul_zero, sub_zero]; rfl
    · obtain ⟨w,hw⟩ := T j
      refine ⟨w, ?_⟩
      filter_upwards [hw,hU j] with t ht hu'
      rw [hu',ht]
      apply congrArg (fun z : H => σ • z)
      apply integral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [b.sameCurlAndDiv] with r hr
      exact (hr.1 j).symm
  obtain ⟨w,hInc⟩ := aeIncrementOfFourRows Axial hμ σ u v hv P
    (coordinates_separate Kb ν) hFTC
  exact aeEndLift b.Q b.D b.D_pos.le b.graphNormBound Axial hμ σ b.a u w hu ha hInc

set_option linter.unusedVariables false in
theorem the_same_selected_weak_end_cells_lift_to_their_spatial_graph_primitive :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (hG : S.GeometryConditions),
          let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ));
          let spaceVol := endBaseVolume K ν;
          let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol;
          ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
            (frame : ∀ (side : Bool) (q : nativeEndRegion G side),
              Fin 4 → TangentSpace (𝓡 4) q.val)
            (P₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (P₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (L₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Slice side)
            (L₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Slice side),
            let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x);
            let endRead := fun side x => (z side x).val;
            (∀ side, ActualUncutEndRead S side (c side)) ∧
            (∀ side, MeasurePreserving (endRead side) (timeVol.prod (spaceVol side))
              (μ.restrict (nativeEndRegion G side))) ∧
            (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
            (∀ (side : Bool) (i k : Fin 4) (a : H₂),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₀ side i k a t yb = P₀ side i k a (t,yb)) ∧
            (∀ (side : Bool) (i k l : Fin 4) (v : H₃),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₁ side i k l v t yb = P₁ side i k l v (t,yb)) ∧
            ∀ (s : Completion.Surface disk),
              let C := (S.atlas.charts s).chart;
              let U := ASDGeometry.uniformizingSource G ν C;
              let coverMap := ASDGeometry.uniformizingMap G ν C;
              ∀ (T : ℝ) (N₀ : Set (Completion.Ambient disk)), IsOpen N₀ →
                Completion.surfaceMap disk s ∈ N₀ → N₀ ⊆ originalCompletionCompactBody disk T →
                  ∃ W₀ : Set (Completion.Ambient disk), IsOpen W₀ ∧
                    Completion.surfaceMap disk s ∈ W₀ ∧ W₀ ⊆ C.chart.target ∩ N₀ ∧
                    ∃ (O Q : Set (Completion.Ambient disk))
                      (χ : Completion.Ambient disk → ℝ) (Cut : X →L[ℝ] X),
                      let L := U ∩ coverMap ⁻¹' Q;
                      IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ Q ∧
                      IsCompact Q ∧ Q ⊆ W₀ ∧ IsCompact L ∧ L ⊆ U ∧ EqOn χ (fun _ => 1) O ∧
                      (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q.val • Z x q) ∧
                      ∀ x : X, δ x = 0 →
                        (∀ᵐ q ∂μ, q.val ∈ O → ∀ i : Fin 4, d (Cut x) q i = 0) ∧
                        ∃ (β γ : ℕ → Core) (y : ℕ → X),
                          (∀ n, (y n).val = graph (β n) ∧ (Cut (y n)).val = graph (γ n) ∧
                            ∀ q : P, (γ n).val q = χ q.val • (β n).val q) ∧
                          Tendsto y atTop (𝓝 x) ∧
                          Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
                          Tendsto (fun n => d (Cut (y n))) atTop (𝓝 (d (Cut x))) ∧
                          let ys := fun (cut : Bool) n => if cut then Cut (y n) else y n;
                          let xs := fun (cut : Bool) => if cut then Cut x else x;
                          let βs := fun (cut : Bool) n => if cut then γ n else β n;
                          (∀ (cut side : Bool) (i k : Fin 4),
                            Tendsto (fun n => L₀ side i k (Z (ys cut n))) atTop
                              (𝓝 (L₀ side i k (Z (xs cut))))) ∧
                          (∀ (cut side : Bool) (i k l : Fin 4),
                            Tendsto (fun n => L₁ side i k l (A (ys cut n))) atTop
                              (𝓝 (L₁ side i k l (A (xs cut))))) ∧
                          (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k : Fin 4),
                            ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                              L₀ side i k (Z (ys cut n)) t yb =
                                (βs cut n).val (endRead side (t,yb))
                                  ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k]) ∧
                          (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k l : Fin 4),
                            ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                              L₁ side i k l (A (ys cut n)) t yb =
                                CovariantSobolev.jetAt ℝ g Dref (tensor (βs cut n).val) 1
                                  (endRead side (t,yb))
                                    ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k,
                                      frame side (z side (t,yb)) l]) ∧
                              let Cδ := fun (side : Bool) (v : X) (i : Fin 4) =>
                                -(∑ j : Fin 4, L₁ side j j i (A v));
                              let Y := fun (side : Bool) (v : X) (j i : Fin 3) =>
                                L₁ side j.succ 0 i.succ (A v);
                              let curl := fun (side : Bool) (v : X) =>
                                (![Y side v 1 2 - Y side v 2 1, Y side v 2 0 - Y side v 0 2,
                                  Y side v 0 1 - Y side v 1 0] : Fin 3 → Slice side);
                              let div := fun (side : Bool) (v : X) => -(∑ i : Fin 3, Y side v i i);
                              let defect := fun (side : Bool) (v : X) (i : Fin 3) =>
                                L₁ side 0 0 i.succ (A v) - curl side v i;
                          (∀ (cut side : Bool) (i : Fin 4),
                            ‖Cδ side (xs cut) i‖ₑ ≤ ‖δ (xs cut)‖ₑ) ∧
                          (∀ (cut side : Bool),
                            Cδ side (xs cut) 0 = -div side (xs cut) ∧
                            ∀ i : Fin 3, Cδ side (xs cut) i.succ = -defect side (xs cut) i) ∧
                          (∀ side : Bool, div side x = 0 ∧ ∀ i : Fin 3, defect side x i = 0) ∧
                          (∀ (cut side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z (xs cut)))
                              (L₁ side 0 0 i.succ (A (xs cut)))) ∧
                          (∀ (side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z x)) (curl side x i)) ∧
                          (∀ (side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z (Cut x)))
                              (curl side (Cut x) i - Cδ side (Cut x) i.succ)) ∧
                          ∀ (side : Bool),
                            let Kb := ASDGeometry.endKnot (K := K) side;
                            let hn : (ν : ℝ) ≠ 0 := (by exact_mod_cast (Nat.ne_of_gt hG.metric.1));
                            let μb := spaceVol side;
                            let W := WithLp 2 (Lp ValueRow 2 μb × Lp ℝ 2 μb);
                            let coord := fun (i : Fin 3) =>
                              (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μb;
                            (∃ (a : ℝ → closedGraph Kb ν hn) (Q : closedGraph Kb ν hn →L[ℝ] W)
                              (D gap : ℝ), MemLp a 2 timeVol ∧ 0 < D ∧ 0 < gap ∧
                              (∀ b, Q b = 0 → b = 0) ∧
                              (∀ b, ‖b‖ ≤ D * ‖Q b‖) ∧
                              (∀ b, gap * ‖(WithLp.ofLp b.val).1‖ ^ 2 ≤ ‖Q b‖ ^ 2) ∧
                              (∀ᵐ t ∂timeVol, ∀ᵐ q ∂μb,
                                (∀ i : Fin 3, (WithLp.ofLp (a t).val).1 q i = L₀ side 0 i.succ (Z x) t q) ∧
                                (∀ ij : Fin 3 × Fin 3, (WithLp.ofLp (a t).val).2 q ij = Y side x ij.1 ij.2 t q)) ∧
                              (∀ᵐ t ∂timeVol,
                                (∀ i, coord i (WithLp.ofLp (Q (a t))).1 = curl side x i t) ∧
                                (WithLp.ofLp (Q (a t))).2 = div side x t) ∧
                              ∃ β : ℝ → closedGraph Kb ν hn, MemLp β 2 timeVol ∧
                                (∀ᵐ t ∂timeVol, Q (β t) = (WithLp.toLp 2 ((WithLp.ofLp (a t).val).1,0) : W) ∧
                                  ‖β t‖ ≤ D * ‖(WithLp.toLp 2 ((WithLp.ofLp (a t).val).1,0) : W)‖) ∧
                                ∀ t, β t - β 1 = ASDGeometry.endTimeSign side •
                                  ∫ r in Ioc 1 t, a r ∂timeVol) ∧
                            ∀ (cut : Bool) (i : Fin 3),
                              let U := L₀ side 0 i.succ (Z (xs cut));
                              let V := if cut then curl side (Cut x) i - Cδ side (Cut x) i.succ
                                else curl side x i;
                              ∃ w : Lp ℝ 2 μb, ∀ᵐ t ∂timeVol,
                                U t - w = ASDGeometry.endTimeSign side • ∫ s in Ioc 1 t, V s ∂timeVol := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne Core graph X A Z hFrames
  obtain ⟨star,Jnative,δ,d,hGlobal⟩ :=
    the_same_selected_scalar_kernel_has_its_actual_closed_spatial_graph_on_uncut_ends S hFrames
  refine ⟨star,Jnative,δ,d,?_⟩
  obtain ⟨hJnative,hδ,hKernel,endData⟩ := hGlobal
  refine ⟨hJnative,hδ,hKernel,?_⟩
  intro hG timeVol spaceVol Slice
  obtain ⟨c,frame,P₀,P₁,L₀,L₁,hEnds⟩ := endData hG
  refine ⟨c,frame,P₀,P₁,L₀,L₁,?_⟩
  intro z endRead
  obtain ⟨hActual,hMP,hFrame,hL₀,hL₁,makeLocal⟩ := hEnds
  refine ⟨hActual,hMP,hFrame,hL₀,hL₁,?_⟩
  intro s C U coverMap T N₀ hN₀ hsN₀ hNBody
  obtain ⟨W₀,hW₀,hsW₀,hWSub,hCutData⟩ := makeLocal s T N₀ hN₀ hsN₀ hNBody
  refine ⟨W₀,hW₀,hsW₀,hWSub,?_⟩
  obtain ⟨O,Q,χ,Cut,hCutRows⟩ := hCutData
  refine ⟨O,Q,χ,Cut,?_⟩
  intro L
  obtain ⟨hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,hValue,hxData⟩ := hCutRows
  refine ⟨hO,hsO,hOQ,hQ,hQW,hL,hLU,hOne,hValue,?_⟩
  intro x hx
  obtain ⟨hPhys,hSequences⟩ := hxData x hx
  refine ⟨hPhys,?_⟩
  obtain ⟨β,γ,y,hApprox⟩ := hSequences
  refine ⟨β,γ,y,?_⟩
  obtain ⟨hSeq,hy,hdy,hdc,hEndRows⟩ := hApprox
  refine ⟨hSeq,hy,hdy,hdc,?_⟩
  intro ys xs βs
  obtain ⟨hZlimit,hAlimit,hBread,hJread,hEndLaw⟩ := hEndRows
  refine ⟨hZlimit,hAlimit,hBread,hJread,?_⟩
  intro Cδ Y curl div defect
  obtain ⟨hMajorant,hDefect,hUncut,hTime,hWeakUncut,hWeakCut,hEndRemain⟩ := hEndLaw
  refine ⟨hMajorant,hDefect,hUncut,hTime,hWeakUncut,hWeakCut,?_⟩
  -- The inherited mode-test tail is not used to reselect any of these witnesses.
  have hSide := hEndRemain.2
  intro side Kb hn μb W coord
  obtain ⟨a,ha,haRows⟩ := (hSide side).2.2.2
  obtain ⟨b,hba⟩ := identify_original_Q_on_same_rows Kb ν hG.metric.1 hn
    (fun i => L₀ side 0 i.succ (Z x)) (Y side x) a ha haRows
  have hRowsInc (cut : Bool) (i : Fin 3) :
      let U := L₀ side 0 i.succ (Z (xs cut));
      let V := if cut then curl side (Cut x) i - Cδ side (Cut x) i.succ else curl side x i;
      ∃ w : Lp ℝ 2 μb, ∀ᵐ t ∂timeVol,
        U t - w = ASDGeometry.endTimeSign side • ∫ s in Ioc 1 t, V s ∂timeVol := by
    cases cut
    · exact OriginalWeakEndCellsDetermineTheSameSignedPrimitive.the_same_weak_end_cells_determine_the_signed_primitive
        (ASDGeometry.endTimeSign side) (L₀ side 0 i.succ (Z x)) (curl side x i) (hWeakUncut side i)
    · exact OriginalWeakEndCellsDetermineTheSameSignedPrimitive.the_same_weak_end_cells_determine_the_signed_primitive
        (ASDGeometry.endTimeSign side) (L₀ side 0 i.succ (Z (Cut x)))
        (curl side (Cut x) i - Cδ side (Cut x) i.succ) (hWeakCut side i)
  subst a
  have hPrimitive := signed_spatial_primitive_of_same_cells Kb ν hn
    (ASDGeometry.endTimeSign side) (fun i => L₀ side 0 i.succ (Z x)) (Y side x) b
    (hUncut side).1 (hRowsInc false)
  exact ⟨⟨b.a,b.Q,b.D,b.gap,b.aMem,b.D_pos,b.gap_pos,b.injectiveAtZero,b.graphNormBound,
    b.valueGap,b.sameValuesAndJets,b.sameCurlAndDiv,hPrimitive⟩,hRowsInc⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (hG : S.GeometryConditions),
          let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ));
          let spaceVol := endBaseVolume K ν;
          let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol;
          ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
            (frame : ∀ (side : Bool) (q : nativeEndRegion G side),
              Fin 4 → TangentSpace (𝓡 4) q.val)
            (P₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (P₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Lp ℝ 2 (timeVol.prod (spaceVol side)))
            (L₀ : ∀ side : Bool, Fin 4 → Fin 4 → H₂ → Slice side)
            (L₁ : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 → H₃ → Slice side),
            let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x);
            let endRead := fun side x => (z side x).val;
            (∀ side, ActualUncutEndRead S side (c side)) ∧
            (∀ side, MeasurePreserving (endRead side) (timeVol.prod (spaceVol side))
              (μ.restrict (nativeEndRegion G side))) ∧
            (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
            (∀ (side : Bool) (i k : Fin 4) (a : H₂),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₀ side i k a t yb = P₀ side i k a (t,yb)) ∧
            (∀ (side : Bool) (i k l : Fin 4) (v : H₃),
              ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                L₁ side i k l v t yb = P₁ side i k l v (t,yb)) ∧
            ∀ (s : Completion.Surface disk),
              let C := (S.atlas.charts s).chart;
              let U := ASDGeometry.uniformizingSource G ν C;
              let coverMap := ASDGeometry.uniformizingMap G ν C;
              ∀ (T : ℝ) (N₀ : Set (Completion.Ambient disk)), IsOpen N₀ →
                Completion.surfaceMap disk s ∈ N₀ → N₀ ⊆ originalCompletionCompactBody disk T →
                  ∃ W₀ : Set (Completion.Ambient disk), IsOpen W₀ ∧
                    Completion.surfaceMap disk s ∈ W₀ ∧ W₀ ⊆ C.chart.target ∩ N₀ ∧
                    ∃ (O Q : Set (Completion.Ambient disk))
                      (χ : Completion.Ambient disk → ℝ) (Cut : X →L[ℝ] X),
                      let L := U ∩ coverMap ⁻¹' Q;
                      IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ Q ∧
                      IsCompact Q ∧ Q ⊆ W₀ ∧ IsCompact L ∧ L ⊆ U ∧ EqOn χ (fun _ => 1) O ∧
                      (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q.val • Z x q) ∧
                      ∀ x : X, δ x = 0 →
                        (∀ᵐ q ∂μ, q.val ∈ O → ∀ i : Fin 4, d (Cut x) q i = 0) ∧
                        ∃ (β γ : ℕ → Core) (y : ℕ → X),
                          (∀ n, (y n).val = graph (β n) ∧ (Cut (y n)).val = graph (γ n) ∧
                            ∀ q : P, (γ n).val q = χ q.val • (β n).val q) ∧
                          Tendsto y atTop (𝓝 x) ∧
                          Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
                          Tendsto (fun n => d (Cut (y n))) atTop (𝓝 (d (Cut x))) ∧
                          let ys := fun (cut : Bool) n => if cut then Cut (y n) else y n;
                          let xs := fun (cut : Bool) => if cut then Cut x else x;
                          let βs := fun (cut : Bool) n => if cut then γ n else β n;
                          (∀ (cut side : Bool) (i k : Fin 4),
                            Tendsto (fun n => L₀ side i k (Z (ys cut n))) atTop
                              (𝓝 (L₀ side i k (Z (xs cut))))) ∧
                          (∀ (cut side : Bool) (i k l : Fin 4),
                            Tendsto (fun n => L₁ side i k l (A (ys cut n))) atTop
                              (𝓝 (L₁ side i k l (A (xs cut))))) ∧
                          (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k : Fin 4),
                            ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                              L₀ side i k (Z (ys cut n)) t yb =
                                (βs cut n).val (endRead side (t,yb))
                                  ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k]) ∧
                          (∀ (cut : Bool) (n : ℕ) (side : Bool) (i k l : Fin 4),
                            ∀ᵐ t ∂timeVol, ∀ᵐ yb ∂(spaceVol side),
                              L₁ side i k l (A (ys cut n)) t yb =
                                CovariantSobolev.jetAt ℝ g Dref (tensor (βs cut n).val) 1
                                  (endRead side (t,yb))
                                    ![frame side (z side (t,yb)) i,frame side (z side (t,yb)) k,
                                      frame side (z side (t,yb)) l]) ∧
                              let Cδ := fun (side : Bool) (v : X) (i : Fin 4) =>
                                -(∑ j : Fin 4, L₁ side j j i (A v));
                              let Y := fun (side : Bool) (v : X) (j i : Fin 3) =>
                                L₁ side j.succ 0 i.succ (A v);
                              let curl := fun (side : Bool) (v : X) =>
                                (![Y side v 1 2 - Y side v 2 1, Y side v 2 0 - Y side v 0 2,
                                  Y side v 0 1 - Y side v 1 0] : Fin 3 → Slice side);
                              let div := fun (side : Bool) (v : X) => -(∑ i : Fin 3, Y side v i i);
                              let defect := fun (side : Bool) (v : X) (i : Fin 3) =>
                                L₁ side 0 0 i.succ (A v) - curl side v i;
                          (∀ (cut side : Bool) (i : Fin 4),
                            ‖Cδ side (xs cut) i‖ₑ ≤ ‖δ (xs cut)‖ₑ) ∧
                          (∀ (cut side : Bool),
                            Cδ side (xs cut) 0 = -div side (xs cut) ∧
                            ∀ i : Fin 3, Cδ side (xs cut) i.succ = -defect side (xs cut) i) ∧
                          (∀ side : Bool, div side x = 0 ∧ ∀ i : Fin 3, defect side x i = 0) ∧
                          (∀ (cut side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z (xs cut)))
                              (L₁ side 0 0 i.succ (A (xs cut)))) ∧
                          (∀ (side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z x)) (curl side x i)) ∧
                          (∀ (side : Bool) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
                            HasActualWeakTimeOnCell l r (ASDGeometry.endTimeSign side)
                              (L₀ side 0 i.succ (Z (Cut x)))
                              (curl side (Cut x) i - Cδ side (Cut x) i.succ)) ∧
                          ∀ (side : Bool),
                            let Kb := ASDGeometry.endKnot (K := K) side;
                            let hn : (ν : ℝ) ≠ 0 := (by exact_mod_cast (Nat.ne_of_gt hG.metric.1));
                            let μb := spaceVol side;
                            let W := WithLp 2 (Lp ValueRow 2 μb × Lp ℝ 2 μb);
                            let coord := fun (i : Fin 3) =>
                              (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μb;
                            (∃ (a : ℝ → closedGraph Kb ν hn) (Q : closedGraph Kb ν hn →L[ℝ] W)
                              (D gap : ℝ), MemLp a 2 timeVol ∧ 0 < D ∧ 0 < gap ∧
                              (∀ b, Q b = 0 → b = 0) ∧
                              (∀ b, ‖b‖ ≤ D * ‖Q b‖) ∧
                              (∀ b, gap * ‖(WithLp.ofLp b.val).1‖ ^ 2 ≤ ‖Q b‖ ^ 2) ∧
                              (∀ᵐ t ∂timeVol, ∀ᵐ q ∂μb,
                                (∀ i : Fin 3, (WithLp.ofLp (a t).val).1 q i = L₀ side 0 i.succ (Z x) t q) ∧
                                (∀ ij : Fin 3 × Fin 3, (WithLp.ofLp (a t).val).2 q ij = Y side x ij.1 ij.2 t q)) ∧
                              (∀ᵐ t ∂timeVol,
                                (∀ i, coord i (WithLp.ofLp (Q (a t))).1 = curl side x i t) ∧
                                (WithLp.ofLp (Q (a t))).2 = div side x t) ∧
                              ∃ β : ℝ → closedGraph Kb ν hn, MemLp β 2 timeVol ∧
                                (∀ᵐ t ∂timeVol, Q (β t) = (WithLp.toLp 2 ((WithLp.ofLp (a t).val).1,0) : W) ∧
                                  ‖β t‖ ≤ D * ‖(WithLp.toLp 2 ((WithLp.ofLp (a t).val).1,0) : W)‖) ∧
                                ∀ t, β t - β 1 = ASDGeometry.endTimeSign side •
                                  ∫ r in Ioc 1 t, a r ∂timeVol) ∧
                            ∀ (cut : Bool) (i : Fin 3),
                              let U := L₀ side 0 i.succ (Z (xs cut));
                              let V := if cut then curl side (Cut x) i - Cδ side (Cut x) i.succ
                                else curl side x i;
                              ∃ w : Lp ℝ 2 μb, ∀ᵐ t ∂timeVol,
                                U t - w = ASDGeometry.endTimeSign side • ∫ s in Ioc 1 t, V s ∂timeVol := the_same_selected_weak_end_cells_lift_to_their_spatial_graph_primitive.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakEndCellsLiftToTheirSameSpatialPrimitive
