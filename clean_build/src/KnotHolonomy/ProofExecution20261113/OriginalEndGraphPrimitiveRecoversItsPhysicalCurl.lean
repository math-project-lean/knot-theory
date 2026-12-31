import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarKernelUsesItsActualBoundedEndCurlTests
import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarSamplesBoundTheirActualSpatialEndRows
import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl

abbrev Covector (K : Representative) := (q : Complement K) → TangentSpace (𝓡 3) q →L[ℝ] ℝ

abbrev tensor {K : Representative} (a : Covector K) (q : Complement K) :=
  ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)

abbrev ValueRow := EuclideanSpace ℝ (Fin 3)
abbrev JetRow := EuclideanSpace ℝ (Fin 3 × Fin 3)

def valueRead (K : Representative) (n : ℕ) (a : Covector K) (q : Complement K) : ValueRow :=
  WithLp.toLp 2 (fun i => a q (patchedConeFrame K (n : ℝ) 1 q i))

def jetRead (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Covector K) (q : Complement K) : JetRow :=
  WithLp.toLp 2 (fun ij =>
    let e := patchedConeFrame K (n : ℝ) 1
    jetAt ℝ (BoundaryConeMetric.metric K (n : ℝ) hn)
      (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ)
      (tensor a) 1 q ![e q ij.1,e q ij.2])

def axisLift (K : Representative) (n : ℕ) (a : Covector K) : Prop :=
  let E := ℝ × E2
  let Φ := fun (s : Circle) (x : E) =>
    tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
  let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
    (x.1, CompatibleCover.normalRotation c.val x.2)
  ∀ s : Circle,
    ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
      let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
      ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
        (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
        ∀ x ∈ U, x.2 ≠ 0 →
          ∃ hx : Φ s x ∉ range K, ∀ v : E,
            let q : Complement K := ⟨Φ s x,hx⟩
            α x v = a q
              ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q).inverse
                (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))

abbrev GraphSpace (K : Representative) (n : ℕ) :=
  WithLp 2 (Lp ValueRow 2 (patchedConeMeasure K (n : ℝ)) ×
    Lp JetRow 2 (patchedConeMeasure K (n : ℝ)))

abbrev Core (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) :=
  {a : Covector K // SmoothTensor ℝ (tensor a) ∧ axisLift K n a ∧
    MemLp (valueRead K n a) 2 (patchedConeMeasure K (n : ℝ)) ∧
    MemLp (jetRead K n hn a) 2 (patchedConeMeasure K (n : ℝ))}

def graphRead (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Core K n hn) : GraphSpace K n :=
  WithLp.toLp 2 (a.property.2.2.1.toLp (valueRead K n a.val),
    a.property.2.2.2.toLp (jetRead K n hn a.val))

def closedGraph (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) :
    Submodule ℝ (GraphSpace K n) :=
  (Submodule.span ℝ (range (graphRead K n hn))).topologicalClosure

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

end KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl

namespace KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl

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

private theorem same_primitive_two_maps_have_equal_images
    {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (Q Q₀ : X →L[ℝ] W) (a β : ℝ → X) (σ : ℝ)
    (ha : MemLp a 2 Axial) (hβ : MemLp β 2 Axial)
    (hInc : ∀ t : ℝ, β t - β 1 = σ • ∫ r in Ioc 1 t, a r ∂Axial)
    (hSame : ∀ᵐ t ∂Axial, Q (a t) = Q₀ (a t)) :
    ∀ t, Q (β t) = Q₀ (β t) := by
  let R := Q-Q₀
  have hR : ∀ᵐ t ∂Axial, R (a t) = 0 := by
    filter_upwards [hSame] with t ht
    change Q (a t) - Q₀ (a t) = 0
    exact sub_eq_zero.mpr ht
  have hConst (t : ℝ) : R (β t) = R (β 1) := by
    apply sub_eq_zero.mp
    rw [← map_sub,hInc,map_smul,← R.integral_comp_comm (same_graph_locally_integrable ha t)]
    have hZero : (∫ r in Ioc 1 t, R (a r) ∂Axial) = 0 := by
      rw [integral_congr_ae (ae_restrict_of_ae hR)]
      simp
    rw [hZero,smul_zero]
  have hc : MemLp (fun _ : ℝ => R (β 1)) 2 Axial :=
    (memLp_congr_ae (Eventually.of_forall hConst)).mp (R.comp_memLp' hβ)
  have hInf : Axial univ = ⊤ := by simp [Axial,Real.volume_Ioi]
  have hz : R (β 1) = 0 := by
    rcases (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp hc with h | h
    · exact h
    · exact False.elim (h.ne hInf)
  intro t
  apply sub_eq_zero.mp
  change R (β t) = 0
  rw [hConst,hz]

set_option linter.unusedVariables false in
theorem the_same_primitive_has_its_physical_curl_and_zero_divergence :
  ∀ (Kb : Representative) (ν : ℕ), 0 < ν → ∀ (hn : (ν : ℝ) ≠ 0)
    (U : Fin 3 → HalfRows Kb ν) (Y : Fin 3 → Fin 3 → HalfRows Kb ν)
    (a β : ℝ → closedGraph Kb ν hn) (Q : closedGraph Kb ν hn →L[ℝ] CurlDivSpace Kb ν)
    (σ : ℝ), MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂(GraphBaseMeasure Kb ν),
      (∀ i, (WithLp.ofLp (a t).val).1 q i = U i t q) ∧
      (∀ ij : Fin 3 × Fin 3, (WithLp.ofLp (a t).val).2 q ij = Y ij.1 ij.2 t q)) →
    (∀ᵐ t ∂Axial,
      (∀ i, spatialCoordinate Kb ν i (WithLp.ofLp (Q (a t))).1 = curlRows Kb ν Y i t) ∧
      (WithLp.ofLp (Q (a t))).2 = divRow Kb ν Y t) →
    (∀ᵐ t ∂Axial, Q (β t) = WithLp.toLp 2 ((WithLp.ofLp (a t).val).1,0)) →
    (∀ t : ℝ, β t - β 1 = σ • ∫ r in Ioc 1 t, a r ∂Axial) →
    ∀ᵐ t ∂Axial, ∀ᵐ q ∂(GraphBaseMeasure Kb ν),
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = U 0 t q ∧
      J (2,0) - J (0,2) = U 1 t q ∧
      J (0,1) - J (1,0) = U 2 t q ∧
      -(∑ i : Fin 3, J (i,i)) = 0 := by
  classical
  intro Kb ν hν hn U Y a β Q₁ σ ha hβ hRows hOne hβQ hInc
  obtain ⟨Q,D,gap,hD,hgap,hQ,hzero,hNorm,hGap,_⟩ :=
    the_same_bounded_physical_slices_have_their_actual_closed_graph_gap Kb ν hν hn
  let X := closedGraph Kb ν hn
  have hX : IsClosed (X : Set (GraphSpace Kb ν)) := by
    change IsClosed (((Submodule.span ℝ (range (graphRead Kb ν hn))).topologicalClosure :
      Submodule ℝ (GraphSpace Kb ν)) : Set (GraphSpace Kb ν))
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  let : CompleteSpace X := hX.completeSpace_coe
  have hActual : ∀ᵐ t ∂Axial,
      (∀ i, spatialCoordinate Kb ν i (WithLp.ofLp (Q (a t))).1 = curlRows Kb ν Y i t) ∧
      (WithLp.ofLp (Q (a t))).2 = divRow Kb ν Y t := by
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
  have hSame : ∀ᵐ t ∂Axial, Q (a t) = Q₁ (a t) := by
    filter_upwards [hActual,hOne] with t hp hq
    apply coordinates_separate Kb ν
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hp.2.trans hq.2.symm
    · exact (hp.1 j).trans (hq.1 j).symm
  have hAll := same_primitive_two_maps_have_equal_images Q Q₁ a β σ ha hβ hInc hSame
  filter_upwards [hRows,hβQ] with t hr hq
  have he := (hAll t).trans hq
  have hread := hQ (β t)
  rw [he] at hread
  filter_upwards [hr,hread,Lp.coeFn_zero ℝ 2 (GraphBaseMeasure Kb ν)] with q hu hj hz
  let J := (WithLp.ofLp (β t).val).2 q
  have hv : (WithLp.ofLp (a t).val).1 q =
      (WithLp.toLp 2 (![J (1,2) - J (2,1),J (2,0) - J (0,2),J (0,1) - J (1,0)] :
        Fin 3 → ℝ) : ValueRow) := hj.1
  have hc (i : Fin 3) := (congrArg (fun v : ValueRow => v i) hv).symm.trans (hu.1 i)
  exact ⟨hc 0,hc 1,hc 2,hj.2.symm.trans hz⟩

private theorem checkedExpected :
  ∀ (Kb : Representative) (ν : ℕ), 0 < ν → ∀ (hn : (ν : ℝ) ≠ 0)
    (U : Fin 3 → HalfRows Kb ν) (Y : Fin 3 → Fin 3 → HalfRows Kb ν)
    (a β : ℝ → closedGraph Kb ν hn) (Q : closedGraph Kb ν hn →L[ℝ] CurlDivSpace Kb ν)
    (σ : ℝ), MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂(GraphBaseMeasure Kb ν),
      (∀ i, (WithLp.ofLp (a t).val).1 q i = U i t q) ∧
      (∀ ij : Fin 3 × Fin 3, (WithLp.ofLp (a t).val).2 q ij = Y ij.1 ij.2 t q)) →
    (∀ᵐ t ∂Axial,
      (∀ i, spatialCoordinate Kb ν i (WithLp.ofLp (Q (a t))).1 = curlRows Kb ν Y i t) ∧
      (WithLp.ofLp (Q (a t))).2 = divRow Kb ν Y t) →
    (∀ᵐ t ∂Axial, Q (β t) = WithLp.toLp 2 ((WithLp.ofLp (a t).val).1,0)) →
    (∀ t : ℝ, β t - β 1 = σ • ∫ r in Ioc 1 t, a r ∂Axial) →
    ∀ᵐ t ∂Axial, ∀ᵐ q ∂(GraphBaseMeasure Kb ν),
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = U 0 t q ∧
      J (2,0) - J (0,2) = U 1 t q ∧
      J (0,1) - J (1,0) = U 2 t q ∧
      -(∑ i : Fin 3, J (i,i)) = 0 := the_same_primitive_has_its_physical_curl_and_zero_divergence

end KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
