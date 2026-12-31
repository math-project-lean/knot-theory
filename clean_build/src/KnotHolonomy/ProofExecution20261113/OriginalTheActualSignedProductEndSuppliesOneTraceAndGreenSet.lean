import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedBoundedSpatialFamilyReadsEveryIteratedEndJet
import KnotHolonomy.ProofExecution20261113.OriginalProductEndJetsSupplyTheAnchoredTraceAndActualCurlRows
import KnotHolonomy.ProofExecution20261113.OriginalSignedTemporalCurlRowsShareThePhysicalGreenPairing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice (AxialLength ClosedNativeRadius closedRadius nativeOrientedIncrement)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone ASDSectors
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (curlRows)
open OriginalTheSelectedBoundedSpatialFamilyReadsEveryIteratedEndJet
open OriginalProductEndJetsSupplyTheAnchoredTraceAndActualCurlRows
open OriginalSignedTemporalCurlRowsShareThePhysicalGreenPairing

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedProductEndSuppliesOneTraceAndGreenSet

universe u

/-- Transport a time integral only where the physical time coordinate
is valid. No assertion on the artificial part of the extension is needed. -/
private theorem recover_physical_integral
    (f g : ℝ → ℝ) (E : ℝ)
    (he : ∀ t : ℝ, 1 < t → f t = g t)
    (hg : Integrable g AxialLength ∧ (∫ t, g t ∂AxialLength) = E) :
    Integrable f AxialLength ∧ (∫ t, f t ∂AxialLength) = E := by
  have ht : ∀ᵐ t ∂AxialLength, 1 < t := ae_restrict_mem measurableSet_Ioi
  have hfg : f =ᵐ[AxialLength] g := ht.mono fun t ht₁ => he t ht₁
  exact ⟨hg.1.congr hfg.symm,(integral_congr_ae hfg).trans hg.2⟩

/-- A single set of times works for the continuous representative, the
two coercive estimates and the two-time test. In particular it can be
used with independent times without choosing a section of a null set. -/
private theorem common_green_times
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U R : Fin 3 → Lp H 2 AxialLength) (Y : Fin 3 × Fin 3 → Lp H 2 AxialLength)
    (W : Lp H 2 AxialLength) (T : Fin 3 → ClosedNativeRadius → H)
    (D δ : ℝ)
    (hT : ∀ᵐ t ∂AxialLength, ∀ i, T i (closedRadius t) = U i t)
    (hgap : ∀ᵐ t ∂AxialLength,
      δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)
    (hjet : ∀ᵐ t ∂AxialLength,
      (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
        D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2))
    (hgreen : ∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
      ∀ t s, good t → good s →
        (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) :
    ∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
      (∀ t, good t → 1 < t ∧
        (∀ i, T i (closedRadius t) = U i t) ∧
        δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∧
        (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
          D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) ∧
      ∀ t s, good t → good s →
        (∑ i, ⟪T i (closedRadius t), R i s⟫_ℝ) =
          ∑ i, ⟪T i (closedRadius s), R i t⟫_ℝ := by
  obtain ⟨G,hG,hpair⟩ := hgreen
  let good := fun t : ℝ =>
    G t ∧ 1 < t ∧
    (∀ i, T i (closedRadius t) = U i t) ∧
    δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∧
    (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
      D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)
  have hTime : ∀ᵐ t ∂AxialLength, 1 < t := ae_restrict_mem measurableSet_Ioi
  have hall : ∀ᵐ t ∂AxialLength, good t := by
    filter_upwards [hG,hTime,hT,hgap,hjet] with t h₀ h₁ h₂ h₃ h₄
    exact ⟨h₀,h₁,h₂,h₃,h₄⟩
  refine ⟨good,hall,fun _ h => h.2,?_⟩
  intro t s ht hs
  have ht' : ∀ i, T i (closedRadius t) = U i t := ht.2.2.1
  have hs' : ∀ i, T i (closedRadius s) = U i s := hs.2.2.1
  simp only [ht',hs']
  exact hpair t s ht.1 hs.1

/-- Recover the inequalities for the physical slice integrals using
integrability of the four summands, before combining them. -/
private theorem physical_spatial_estimates
    (Z A L H : ℝ → ℝ) (D δ u y r w : ℝ)
    (hu : Integrable Z AxialLength ∧ (∫ t, Z t ∂AxialLength) = u)
    (hy : Integrable A AxialLength ∧ (∫ t, A t ∂AxialLength) = y)
    (hr : Integrable L AxialLength ∧ (∫ t, L t ∂AxialLength) = r)
    (hw : Integrable H AxialLength ∧ (∫ t, H t ∂AxialLength) = w)
    (hgap : δ * u ≤ r + w)
    (hjet : u + y ≤ D ^ 2 * (r + w)) :
    Integrable (fun t => Z t + A t) AxialLength ∧
    Integrable (fun t => L t + H t) AxialLength ∧
    δ * (∫ t, Z t ∂AxialLength) ≤ (∫ t, L t + H t ∂AxialLength) ∧
    (∫ t, Z t + A t ∂AxialLength) ≤ D ^ 2 * (∫ t, L t + H t ∂AxialLength) := by
  have hza : (∫ t, Z t + A t ∂AxialLength) = u + y := by
    rw [integral_add hu.1 hy.1,hu.2,hy.2]
  have hlh : (∫ t, L t + H t ∂AxialLength) = r + w := by
    rw [integral_add hr.1 hw.1,hr.2,hw.2]
  refine ⟨hu.1.add hy.1,hr.1.add hw.1,?_,?_⟩
  · rw [hu.2,hlh]
    exact hgap
  · rw [hza,hlh]
    exact hjet

/-- The constants are fixed at the boundary knot before choosing the
end identification or the sample. The first eight clauses supply the
time-translation argument. The next five use the same representatives
for the physical product read, so that the unsigned time jet remains
available separately from the signed velocity. -/
theorem the_actual_signed_product_end_supplies_one_trace_and_green_set :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool),
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
    ∀ (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let μ := endBaseVolume K ν side
    let σ := ASDGeometry.endTimeSign side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (_hFrame : SameSignedEndFrame S side c frame)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      (∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) →
      (∀ s : Completion.Surface disk,
        let chart := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource S.completion ν chart
        ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ lift U ∧
          (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
            lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
              (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
          ∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
            lift (ASDAdjoint.deckCoordinates ν k z)
              (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v j)) = lift z v) →
      let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let f := fun (i : Fin 3) r y =>
        β (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let j := fun (i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y, β (z (t,y)).val = 0) →
      let Kb := ASDGeometry.endKnot (K := K) side
      let d := fun (k i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) k.succ,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let curl := fun r y =>
        ![d 1 2 r y - d 2 1 r y,d 2 0 r y - d 0 2 r y,d 0 1 r y - d 1 0 r y]
      let div := fun t y => -(∑ i : Fin 3, d i i t y)
      let Z := fun t => ∫ q,
        ‖(WithLp.toLp 2 (fun i => f i t q) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ∂μ
      let A := fun t => ∫ q,
        ‖(WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => d ij.1 ij.2 t q) :
          EuclideanSpace ℝ (Fin 3 × Fin 3))‖ ^ 2 ∂μ
      let L := fun t => ∫ q,
        ‖(WithLp.toLp 2 (curl t q) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ∂μ
      let H := fun t => ∫ q, div t q ^ 2 ∂μ
      ∀ (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ))
        (PY : Fin 3 → Fin 3 → Lp ℝ 2 (AxialLength.prod μ)),
        (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₀ i w = f i w.1 w.2) →
        (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₁ i w = j i w.1 w.2) →
        (∀ k i, ∀ᵐ w ∂(AxialLength.prod μ), PY k i w = d k i w.1 w.2) →
        ∃ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 × Fin 3 → AxialSlice μ)
          (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ),
          let R := curlRows Kb ν (fun k i => Y (k,i))
          let W := -(∑ i : Fin 3, Y (i,i))
          let V := fun i => σ • J i
          (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) ∧
          (∀ i s t, T i t - T i s = nativeOrientedIncrement (V i) s t) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) ∧
          (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            ∀ t s, good t → good s →
              (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) ∧
          |σ| = 1 ∧
          (∀ i, V i = σ • J i) ∧
          (∀ᵐ t ∂AxialLength,
            δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) ∧
          (∀ᵐ t ∂AxialLength,
            (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, U i t y = f i t y) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, J i t y = j i t y) ∧
          (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, Y (k,i) t y = d k i t y) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, R i t y = curl t y i) ∧
          (∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W t y = div t y) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, V i t y = σ * j i t y) ∧
          (∀ i, Continuous (T i)) ∧
          (∀ i (s : ClosedNativeRadius), s.val ≤ 2 → T i s = 0) ∧
          (∀ i (r : ℝ) (hr : 1 < r), ∀ᵐ y ∂μ, T i ⟨r,hr.le⟩ y = f i r y) ∧
          (∀ i, ‖U i‖ = ‖P₀ i‖) ∧
          (∀ i, ‖J i‖ = ‖P₁ i‖) ∧
          (∀ k i, ‖Y (k,i)‖ = ‖PY k i‖) ∧
          (Integrable Z AxialLength ∧ (∫ t, Z t ∂AxialLength) = ∑ i, ‖U i‖ ^ 2) ∧
          (Integrable A AxialLength ∧ (∫ t, A t ∂AxialLength) = ∑ ij, ‖Y ij‖ ^ 2) ∧
          (Integrable L AxialLength ∧ (∫ t, L t ∂AxialLength) = ∑ i, ‖R i‖ ^ 2) ∧
          (Integrable H AxialLength ∧ (∫ t, H t ∂AxialLength) = ‖W‖ ^ 2) ∧
          δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
          (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤
            D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) ∧
          (∑ i, ⟪V i, R i⟫_ℝ) =
            ∑ i : Fin 3, ∫ w : ℝ × EndBase K side,
              inner ℝ (σ * j i w.1 w.2) (curl w.1 w.2 i) ∂(AxialLength.prod μ) ∧
          (Integrable (fun t => Z t + A t) AxialLength ∧
            Integrable (fun t => L t + H t) AxialLength ∧
            δ * (∫ t, Z t ∂AxialLength) ≤ (∫ t, L t + H t ∂AxialLength) ∧
            (∫ t, Z t + A t ∂AxialLength) ≤ D ^ 2 * (∫ t, L t + H t ∂AxialLength)) ∧
          ∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            (∀ t, good t → 1 < t ∧
              (∀ i, T i (closedRadius t) = U i t) ∧
              δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∧
              (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
                D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) ∧
            ∀ t s, good t → good s →
              (∑ i, ⟪T i (closedRadius t), R i s⟫_ℝ) =
                ∑ i, ⟪T i (closedRadius s), R i t⟫_ℝ := by
  intro K disk ν omega S hG side
  let base := ASDGeometry.endKnot (K := K) side
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hG.metric.1)
  obtain ⟨D,δ,hD,hδ,hUniform⟩ :=
    signed_temporal_curl_rows_share_the_physical_green_pairing base ν hG.metric.1 hn
  refine ⟨D,δ,hD,hδ,?_⟩
  intro c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g Dref μ σ frame hFrame β hSmooth hSelf hCompact hLift z f j hZero Kb d curl
    div Z A L H P₀ P₁ PY hf hj hd
  have hσ : |σ| = 1 := by cases side <;> norm_num [σ, ASDGeometry.endTimeSign]
  obtain ⟨U,J,Y₀,T,hT,hUnorm,hJnorm,hYnorm,_hLocal,hRead,_hVnorm,_hRnorm,
      _hWnorm,hContract,_hProduct,hPhysical⟩ :=
    the_product_end_jets_supply_the_anchored_trace_and_actual_curl_rows
      S hG side c frame hFrame β hSmooth hSelf hZero P₀ P₁ PY hf hj hd
  let Y := fun ij : Fin 3 × Fin 3 => Y₀ ij.1 ij.2
  let R := curlRows Kb ν (fun k i => Y (k,i))
  let W := -(∑ i : Fin 3, Y (i,i))
  let V := fun i => σ • J i
  have hAll : ∀ᵐ t ∂AxialLength, ∀ᵐ q ∂μ,
      (∀ i, U i t q = f i t q) ∧
      (∀ i, J i t q = j i t q) ∧
      (∀ k i, Y₀ k i t q = d k i t q) := by
    filter_upwards [hRead] with t ht
    filter_upwards [ht] with q hq
    exact ⟨fun i => (hq.1 i).2,fun i => (hq.2.1 i).2,
      fun k i => (hq.2.2 k i).2⟩
  obtain ⟨a,B,_hB,ha,hBound,_hPoint,hEnergy,hSigned⟩ :=
    the_selected_bounded_spatial_family_reads_every_iterated_end_jet
      S hG side c frame hFrame β hSmooth hSelf hCompact hLift
  obtain ⟨hu,hy,hU,hJ,hY⟩ := hSigned U J Y₀ hAll
  have hApplied := hUniform σ a U R Y W hσ ha
    (fun t ht => ⟨B,hBound t ht⟩) hu hy
  obtain ⟨_hz,_hj,hgap,hjet,hzInt,hjInt,hrInt,hwInt,_heInt,
      hgapAll,hjetAll,hgreen,_hPairs⟩ :=
    hApplied.2 (fun _ => rfl) rfl
  have hR (i : Fin 3) : ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, R i t y = curl t y i := by
    filter_upwards [hContract] with t ht
    filter_upwards [ht] with y hy'
    exact (hy'.2.1 i).2
  have hW : ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W t y = div t y := by
    filter_upwards [hContract] with t ht
    filter_upwards [ht] with y hy'
    exact hy'.2.2.2
  have hV (i : Fin 3) : ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, V i t y = σ * j i t y := by
    filter_upwards [hContract] with t ht
    filter_upwards [ht] with y hy'
    exact (hy'.1 i).2
  have hTrace (i : Fin 3) : ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t := by
    filter_upwards [hT.2.2.1] with t ht
    exact ht i
  have hTimes := common_green_times U R Y W T D δ hT.2.2.1 hgap hjet hgreen
  have hZ : Integrable Z AxialLength ∧ (∫ t, Z t ∂AxialLength) = ∑ i, ‖U i‖ ^ 2 :=
    recover_physical_integral Z _ _
      (fun t ht => (hEnergy t ht).2.1) hzInt
  have hA : Integrable A AxialLength ∧ (∫ t, A t ∂AxialLength) = ∑ ij, ‖Y ij‖ ^ 2 :=
    recover_physical_integral A _ _
      (fun t ht => (hEnergy t ht).2.2.1) hjInt
  have hL : Integrable L AxialLength ∧ (∫ t, L t ∂AxialLength) = ∑ i, ‖R i‖ ^ 2 :=
    recover_physical_integral L _ _
      (fun t ht => (hEnergy t ht).2.2.2.1) hrInt
  have hH : Integrable H AxialLength ∧ (∫ t, H t ∂AxialLength) = ‖W‖ ^ 2 :=
    recover_physical_integral H _ _
      (fun t ht => (hEnergy t ht).2.2.2.2) hwInt
  have hEstimates := physical_spatial_estimates Z A L H D δ _ _ _ _
    hZ hA hL hH hgapAll hjetAll
  exact ⟨U,J,Y,T,hT.1,hT.2.1,hTrace,hgreen,hσ,fun _ => rfl,
    hgap,hjet,hU,hJ,hY,hR,hW,hV,hT.2.2.2.1,hT.2.2.2.2.1,hT.2.2.2.2.2.1,
    hUnorm,hJnorm,hYnorm,hZ,hA,hL,hH,hgapAll,hjetAll,hPhysical,hEstimates,hTimes⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (side : Bool),
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
    ∀ (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let μ := endBaseVolume K ν side
    let σ := ASDGeometry.endTimeSign side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val)
      (_hFrame : SameSignedEndFrame S side c frame)
      (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      (∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) →
      (∀ s : Completion.Surface disk,
        let chart := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource S.completion ν chart
        ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ lift U ∧
          (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
            lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
              (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
          ∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
            lift (ASDAdjoint.deckCoordinates ν k z)
              (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v j)) = lift z v) →
      let z := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let f := fun (i : Fin 3) r y =>
        β (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let j := fun (i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) 0,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      (∀ t : ℝ, 1 < t → t ≤ 2 → ∀ y, β (z (t,y)).val = 0) →
      let Kb := ASDGeometry.endKnot (K := K) side
      let d := fun (k i : Fin 3) r y =>
        jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1
          (z (r,y)).val ![frame (z (r,y)) k.succ,frame (z (r,y)) 0,frame (z (r,y)) i.succ]
      let curl := fun r y =>
        ![d 1 2 r y - d 2 1 r y,d 2 0 r y - d 0 2 r y,d 0 1 r y - d 1 0 r y]
      let div := fun t y => -(∑ i : Fin 3, d i i t y)
      let Z := fun t => ∫ q,
        ‖(WithLp.toLp 2 (fun i => f i t q) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ∂μ
      let A := fun t => ∫ q,
        ‖(WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => d ij.1 ij.2 t q) :
          EuclideanSpace ℝ (Fin 3 × Fin 3))‖ ^ 2 ∂μ
      let L := fun t => ∫ q,
        ‖(WithLp.toLp 2 (curl t q) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ∂μ
      let H := fun t => ∫ q, div t q ^ 2 ∂μ
      ∀ (P₀ P₁ : Fin 3 → Lp ℝ 2 (AxialLength.prod μ))
        (PY : Fin 3 → Fin 3 → Lp ℝ 2 (AxialLength.prod μ)),
        (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₀ i w = f i w.1 w.2) →
        (∀ i, ∀ᵐ w ∂(AxialLength.prod μ), P₁ i w = j i w.1 w.2) →
        (∀ k i, ∀ᵐ w ∂(AxialLength.prod μ), PY k i w = d k i w.1 w.2) →
        ∃ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 × Fin 3 → AxialSlice μ)
          (T : Fin 3 → ClosedNativeRadius → Lp ℝ 2 μ),
          let R := curlRows Kb ν (fun k i => Y (k,i))
          let W := -(∑ i : Fin 3, Y (i,i))
          let V := fun i => σ • J i
          (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) ∧
          (∀ i s t, T i t - T i s = nativeOrientedIncrement (V i) s t) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) ∧
          (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            ∀ t s, good t → good s →
              (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) ∧
          |σ| = 1 ∧
          (∀ i, V i = σ • J i) ∧
          (∀ᵐ t ∂AxialLength,
            δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) ∧
          (∀ᵐ t ∂AxialLength,
            (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
              D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, U i t y = f i t y) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, J i t y = j i t y) ∧
          (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, Y (k,i) t y = d k i t y) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, R i t y = curl t y i) ∧
          (∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W t y = div t y) ∧
          (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, V i t y = σ * j i t y) ∧
          (∀ i, Continuous (T i)) ∧
          (∀ i (s : ClosedNativeRadius), s.val ≤ 2 → T i s = 0) ∧
          (∀ i (r : ℝ) (hr : 1 < r), ∀ᵐ y ∂μ, T i ⟨r,hr.le⟩ y = f i r y) ∧
          (∀ i, ‖U i‖ = ‖P₀ i‖) ∧
          (∀ i, ‖J i‖ = ‖P₁ i‖) ∧
          (∀ k i, ‖Y (k,i)‖ = ‖PY k i‖) ∧
          (Integrable Z AxialLength ∧ (∫ t, Z t ∂AxialLength) = ∑ i, ‖U i‖ ^ 2) ∧
          (Integrable A AxialLength ∧ (∫ t, A t ∂AxialLength) = ∑ ij, ‖Y ij‖ ^ 2) ∧
          (Integrable L AxialLength ∧ (∫ t, L t ∂AxialLength) = ∑ i, ‖R i‖ ^ 2) ∧
          (Integrable H AxialLength ∧ (∫ t, H t ∂AxialLength) = ‖W‖ ^ 2) ∧
          δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
          (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤
            D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) ∧
          (∑ i, ⟪V i, R i⟫_ℝ) =
            ∑ i : Fin 3, ∫ w : ℝ × EndBase K side,
              inner ℝ (σ * j i w.1 w.2) (curl w.1 w.2 i) ∂(AxialLength.prod μ) ∧
          (Integrable (fun t => Z t + A t) AxialLength ∧
            Integrable (fun t => L t + H t) AxialLength ∧
            δ * (∫ t, Z t ∂AxialLength) ≤ (∫ t, L t + H t ∂AxialLength) ∧
            (∫ t, Z t + A t ∂AxialLength) ≤ D ^ 2 * (∫ t, L t + H t ∂AxialLength)) ∧
          ∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
            (∀ t, good t → 1 < t ∧
              (∀ i, T i (closedRadius t) = U i t) ∧
              δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∧
              (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
                D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) ∧
            ∀ t s, good t → good s →
              (∑ i, ⟪T i (closedRadius t), R i s⟫_ℝ) =
                ∑ i, ⟪T i (closedRadius s), R i t⟫_ℝ := the_actual_signed_product_end_supplies_one_trace_and_green_set.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedProductEndSuppliesOneTraceAndGreenSet
