import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualPolarOverlapData
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageOverlapsKeepTheirActualClassicalConvergence
import KnotHolonomy.ProofExecution20261113.OriginalStageColumnsKeepTheirActualUniformFirstJets

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedStageProjectionsKeepTheirActualClassicalConvergence

universe u
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverCutoff orbitCoverGauge)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap orbitStageRelativeValue)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (AmbientMatrix SupportedCutoffs actualColumn localProjection)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

def ExpectedActualSelectedStageProjectionsKeepTheirSamePhysicalClassicalFirstJets : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ) (η : I → E4 → ℝ)
    (u : ℕ → I → E4 → SU2)
    (g' : ℕ → OrbitIndex ν I → OrbitIndex ν I → E4 → SU2)
    (r' : ℕ → OrbitIndex ν I → OrbitIndex ν I → Fin 4 → E4 → Matrix2)
    (hbase : OrbitIndex ν I → OrbitIndex ν I → E4 → SU2)
    (D : ℕ → OrbitIndex ν I → OrbitIndex ν I → Fin 4 → E4 → Matrix2)
    (Q : ℕ → OrbitIndex ν I → OrbitIndex ν I → Fin 4 → Fin 4 → E4 → Matrix2)
    (DL : OrbitIndex ν I × OrbitIndex ν I → Fin 4 → E4 → Matrix2)
    (Qb : OrbitIndex ν I → OrbitIndex ν I → Fin 4 → Fin 4 → E4 → Matrix2)
    (Pn : ℕ → E4 → AmbientMatrix (OrbitIndex ν I)) (Pm : E4 → AmbientMatrix (OrbitIndex ν I)),
    let U := Metric.ball (0 : E4) (1 / 8)
    let τ := actualFiniteDeckLift ν ell
    let chart := orbitStageChart O c r
    let back := orbitStageBack O c r
    let W := orbitStageOverlap O c r
    let V' := fun i => chart i '' U
    let ψp := orbitCoverCutoff O η
    let Ω := {x : E4 | ∃ q, 0 < ψp q x}
    let h := fun n => orbitStageRelativeValue O τ c r (u n)
    let ζ := fun n i x => orbitCoverGauge O τ (u n) i (back i x)
    let g := fun n i j x => ζ n i x * (ζ n j x)⁻¹
    let Hg := fun n i j x => (g' n i j x : Matrix2)
    let Hb := fun i j x => (hbase i j x : Matrix2)
    let Db := fun (i j : OrbitIndex ν I) k x => (r i.2)⁻¹ • DL (i,j) k (back i x)
    let Fn := fun n => actualColumn ψp (g' n)
    let F := actualColumn ψp hbase
    (∀ i, 0 < r i) → IsOpen Ω →
    SupportedCutoffs V' ψp → (∀ i, ContDiff ℝ ∞ (ψp i)) →
    (∀ n i j, MatrixOverlapJet (W i j) (h n i j) (D n i j) (Q n i j)) →
    (∀ n i j, ContinuousOn (Hg n i j) (V' i ∩ V' j) ∧
      Hg n i j =ᵐ[(volume : Measure E4).restrict (V' i ∩ V' j)]
        (fun x => (g n i j x : Matrix2)) ∧
      ∀ k, ContinuousOn (r' n i j k) (V' i ∩ V' j) ∧
        r' n i j k =ᵐ[(volume : Measure E4).restrict (V' i ∩ V' j)]
          (fun x => D n i j k (back i x))) →
    (∀ i j, ContinuousOn (Hb i j) (V' i ∩ V' j) ∧
      (∀ k, ContinuousOn (Db i j k) (V' i ∩ V' j)) ∧
      MatrixOverlapJet (V' i ∩ V' j) (Hb i j) (Db i j) (Qb i j)) →
    (∀ i j K, IsCompact K → K ⊆ V' i ∩ V' j →
      TendstoUniformlyOn (fun n => Hg n i j) (Hb i j) atTop K ∧
      ∀ k, TendstoUniformlyOn (fun n => r' n i j k)
        (fun x => DL (i,j) k (back i x)) atTop K) →
    (∀ n i x, x ∈ Ω → x ∈ V' i → Pn n x = localProjection ψp (g' n) i x) →
    (∀ i x, x ∈ Ω → x ∈ V' i → Pm x = localProjection ψp hbase i x) →
    (∀ i j, ContDiffOn ℝ 1 (Hb i j) (V' i ∩ V' j) ∧
      (∀ n, ContDiffOn ℝ 1 (Hg n i j) (V' i ∩ V' j)) ∧
      ∀ k x, x ∈ V' i ∩ V' j → derivativeRow (Hb i j) k x = Db i j k x ∧
        ∀ n, derivativeRow (Hg n i j) k x = (r i.2)⁻¹ • r' n i j k x) ∧
    ∀ i,
      ContDiffOn ℝ 1 (F i) (Ω ∩ V' i) ∧ (∀ n, ContDiffOn ℝ 1 (Fn n i) (Ω ∩ V' i)) ∧
      ContDiffOn ℝ 1 Pm (Ω ∩ V' i) ∧ (∀ n, ContDiffOn ℝ 1 (Pn n) (Ω ∩ V' i)) ∧
      (∀ k x, x ∈ Ω ∩ V' i →
        derivativeRow Pm k x = derivativeRow (F i) k x * (F i x)ᴴ +
          F i x * (derivativeRow (F i) k x)ᴴ ∧
        ∀ n, derivativeRow (Pn n) k x = derivativeRow (Fn n i) k x * (Fn n i x)ᴴ +
          Fn n i x * (derivativeRow (Fn n i) k x)ᴴ) ∧
      ∀ K, IsCompact K → K ⊆ Ω ∩ V' i →
        TendstoUniformlyOn (fun n => Fn n i) (F i) atTop K ∧
        (∀ k, TendstoUniformlyOn (fun n => derivativeRow (Fn n i) k)
          (derivativeRow (F i) k) atTop K) ∧
        TendstoUniformlyOn Pn Pm atTop K ∧
        ∀ k, TendstoUniformlyOn (fun n => derivativeRow (Pn n) k)
          (derivativeRow Pm k) atTop K

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapGaugeValue)
open OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles
  (the_actual_stored_orbit_charts_give_their_same_measured_homeomorphisms)
open OriginalPhysicalStageOverlapsKeepTheirActualClassicalConvergence
  (the_actual_stage_and_limit_overlap_keep_their_same_uniform_classical_rows)
open OriginalStageColumnsKeepTheirActualUniformFirstJets
  (the_actual_stage_columns_have_their_same_supported_classical_first_rows
    the_actual_stage_cocycle_convergence_keeps_its_same_column_first_jets
    the_actual_stage_projection_products_keep_their_same_uniform_first_jets)

set_option Elab.async false
set_option maxRecDepth 4096

private theorem derivativeRow_of_eqOn_open {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E4 → E} {T : Set E4} (hT : IsOpen T) (hRead : EqOn f g T)
    (k : Fin 4) {x : E4} (hx : x ∈ T) : derivativeRow f k x = derivativeRow g k x :=
  congrArg (fun L : E4 →L[ℝ] E => L (S4StereographicMetric.basis k))
    ((hRead.eventuallyEq_of_mem (hT.mem_nhds hx)).fderiv_eq (𝕜 := ℝ))

theorem the_same_actual_selected_stage_projections_keep_their_physical_classical_first_jets :
    ExpectedActualSelectedStageProjectionsKeepTheirSamePhysicalClassicalFirstJets.{u} := by
  intro ν ell _ I _ _ O c r η u g' r' hbase D Q DL Qb Pn Pm U τ chart back W V' ψp Ω h ζ g Hg Hb Db Fn F
    hr hΩ hSupport hCutoff hJet hStage hLimit hUniform hPn hPm
  obtain ⟨φ, hChart, hMeasured, hPullback⟩ :=
    the_actual_stored_orbit_charts_give_their_same_measured_homeomorphisms ν I O c r hr
  have hOpen (i : OrbitIndex ν I) : IsOpen (V' i) := (hMeasured i).1
  have hAffine (i : OrbitIndex ν I) (x : E4) : φ i x = O i.1 (c i.2) + r i.2 • x :=
    congrFun (hChart i).1 x
  have hPhysicalRead (n : ℕ) (i j : OrbitIndex ν I) :
      (fun x => (g n i j x : Matrix2)) = h n i j ∘ (φ i).symm := by
    funext x
    have hChartBack : orbitStageChart O c r i ((φ i).symm x) = x :=
      (congrFun (hChart i).1 ((φ i).symm x)).symm.trans ((φ i).apply_symm_apply x)
    have hBack : orbitStageBack O c r i x = (φ i).symm x :=
      congrFun (hChart i).2.symm x
    simp only [g, ζ, h, orbitStageRelativeValue, overlapGaugeValue, Function.comp_apply,
      hChartBack]
    rw [show back i x = (φ i).symm x from hBack]
  have hClassical (i j : OrbitIndex ν I) :
      ContDiffOn ℝ 1 (Hb i j) (V' i ∩ V' j) ∧
      (∀ n, ContDiffOn ℝ 1 (Hg n i j) (V' i ∩ V' j)) ∧
      (∀ k x, x ∈ V' i ∩ V' j → derivativeRow (Hb i j) k x = Db i j k x ∧
        ∀ n, derivativeRow (Hg n i j) k x = (r i.2)⁻¹ • r' n i j k x) ∧
      ∀ K, IsCompact K → K ⊆ V' i ∩ V' j →
        TendstoUniformlyOn (fun n => Hg n i j) (Hb i j) atTop K ∧
        ∀ k, TendstoUniformlyOn (fun n => derivativeRow (Hg n i j) k)
          (derivativeRow (Hb i j) k) atTop K := by
    let S := V' i ∩ V' j
    let P : Fin 4 → E4 → Matrix2 := fun k x => DL (i,j) k (back i x)
    have hS : IsOpen S := (hOpen i).inter (hOpen j)
    have hW : (φ i) ⁻¹' S = W i j := hPullback (i,j)
    have hBall : (φ i) ⁻¹' S ⊆ Ball := by
      rw [hW]
      exact (inter_subset_left : W i j ⊆ U).trans
        (Metric.ball_subset_ball (by norm_num : (1 : ℝ) / 8 ≤ 1))
    have hNormalized (n : ℕ) :
        MatrixOverlapJet ((φ i) ⁻¹' S) (h n i j) (D n i j) (Q n i j) :=
      hW.symm ▸ hJet n i j
    have hContinuous (n : ℕ) :
        ContinuousOn (Hg n i j) S ∧ ∀ k, ContinuousOn (r' n i j k) S :=
      ⟨(hStage n i j).1, fun k => ((hStage n i j).2.2 k).1⟩
    have hAE (n : ℕ) :
        Hg n i j =ᵐ[(volume : Measure E4).restrict S] (h n i j ∘ (φ i).symm) ∧
        ∀ k, r' n i j k =ᵐ[(volume : Measure E4).restrict S] (D n i j k ∘ (φ i).symm) := by
      refine ⟨?_, fun k => ?_⟩
      · rw [← hPhysicalRead n i j]
        exact (hStage n i j).2.1
      · rw [show ((φ i).symm : E4 → E4) = back i from (hChart i).2]
        exact ((hStage n i j).2.2 k).2
    have hP (k : Fin 4) : ContinuousOn (P k) S := by
      have hScaled := ((hLimit i j).2.1 k).const_smul (r i.2)
      change ContinuousOn (fun x => r i.2 • (r i.2)⁻¹ • DL (i,j) k (back i x)) S at hScaled
      simpa only [P, smul_smul, mul_inv_cancel₀ (hr i.2).ne', one_smul] using hScaled
    obtain ⟨_, hG, hB, hRows, hUniformRows⟩ :=
      the_actual_stage_and_limit_overlap_keep_their_same_uniform_classical_rows
        S (φ i) (O i.1 (c i.2)) (r i.2) (fun n => h n i j) (fun n => D n i j)
        (fun n => Q n i j) (fun n => Hg n i j) (fun n => r' n i j)
        (Hb i j) P (Qb i j) hS hBall (hr i.2) (hAffine i) hNormalized hContinuous hAE
        (hLimit i j).1 hP (hLimit i j).2.2 (hUniform i j)
    exact ⟨hB, hG, hRows, hUniformRows⟩
  have hOpenCutoff (i : OrbitIndex ν I) : IsOpen (V' i) ∧ ContDiff ℝ ∞ (ψp i) :=
    ⟨hOpen i, hCutoff i⟩
  have hColumn := the_actual_stage_columns_have_their_same_supported_classical_first_rows
    (OrbitIndex ν I) V' ψp hbase hSupport hOpenCutoff (fun i j => (hClassical i j).1)
  have hStageColumn (n : ℕ) :=
    the_actual_stage_columns_have_their_same_supported_classical_first_rows
      (OrbitIndex ν I) V' ψp (g' n) hSupport hOpenCutoff (fun i j => (hClassical i j).2.1 n)
  have hColumnUniform := the_actual_stage_cocycle_convergence_keeps_its_same_column_first_jets
    (OrbitIndex ν I) V' ψp g' hbase hSupport hOpenCutoff
    (fun i j => ⟨(hClassical i j).1, (hClassical i j).2.1⟩)
    (fun i j => (hClassical i j).2.2.2)
  refine ⟨fun i j => ⟨(hClassical i j).1, (hClassical i j).2.1, (hClassical i j).2.2.1⟩, ?_⟩
  intro i
  let T := Ω ∩ V' i
  let pn : ℕ → E4 → AmbientMatrix (OrbitIndex ν I) := fun n x => Fn n i x * (Fn n i x)ᴴ
  let pm : E4 → AmbientMatrix (OrbitIndex ν I) := fun x => F i x * (F i x)ᴴ
  have hT : IsOpen T := hΩ.inter (hOpen i)
  have hReadN (n : ℕ) : EqOn (Pn n) (pn n) T := fun x hx => hPn n i x hx.1 hx.2
  have hReadM : EqOn Pm pm T := fun x hx => hPm i x hx.1 hx.2
  have hRowReadN (n : ℕ) (k : Fin 4) (x : E4) (hx : x ∈ T) :
      derivativeRow (Pn n) k x = derivativeRow (pn n) k x :=
    derivativeRow_of_eqOn_open hT (hReadN n) k hx
  have hRowReadM (k : Fin 4) (x : E4) (hx : x ∈ T) :
      derivativeRow Pm k x = derivativeRow pm k x :=
    derivativeRow_of_eqOn_open hT hReadM k hx
  have hProjection (K : Set E4) (hK : IsCompact K) (hKT : K ⊆ T) :=
    the_actual_stage_projection_products_keep_their_same_uniform_first_jets
      (OrbitIndex ν I) T K (fun n => Fn n i) (F i) hT hK hKT
      (hColumn.1 i) (fun n => (hStageColumn n).1 i)
      (hColumnUniform i K hK hKT).1 (hColumnUniform i K hK hKT).2
  obtain ⟨hDiffM, hDiffN, hProductRows, _, _⟩ :=
    hProjection ∅ isCompact_empty (empty_subset T)
  have hProjectionRows (k : Fin 4) (x : E4) (hx : x ∈ T) :
      derivativeRow Pm k x = derivativeRow (F i) k x * (F i x)ᴴ +
        F i x * (derivativeRow (F i) k x)ᴴ ∧
      ∀ n, derivativeRow (Pn n) k x = derivativeRow (Fn n i) k x * (Fn n i x)ᴴ +
        Fn n i x * (derivativeRow (Fn n i) k x)ᴴ :=
    ⟨(hRowReadM k x hx).trans (hProductRows k x hx).1,
      fun n => (hRowReadN n k x hx).trans ((hProductRows k x hx).2 n)⟩
  refine ⟨hColumn.1 i, fun n => (hStageColumn n).1 i, hDiffM.congr hReadM,
    fun n => (hDiffN n).congr (hReadN n), hProjectionRows, ?_⟩
  intro K hK hKT
  obtain ⟨hValues, hRows⟩ := hColumnUniform i K hK hKT
  obtain ⟨_, _, _, hProjectionValues, hProjectionUniformRows⟩ := hProjection K hK hKT
  refine ⟨hValues, hRows, ?_, fun k => ?_⟩
  · exact (hProjectionValues.congr (Eventually.of_forall fun n x hx =>
      (hReadN n (hKT hx)).symm)).congr_right (fun x hx => (hReadM (hKT hx)).symm)
  · exact ((hProjectionUniformRows k).congr (Eventually.of_forall fun n x hx =>
      ((hProjectionRows k x (hKT hx)).2 n).symm)).congr_right
      (fun x hx => (hProjectionRows k x (hKT hx)).1.symm)

end KnotHolonomy.ProofExecution20261113.OriginalSelectedStageProjectionsKeepTheirActualClassicalConvergence
