import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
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
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalASDDataToCoulombQuotient
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows

universe u

open private correct_partial_locallyL2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
open private originalActualAdjointChartConnectionCoefficient_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open private originalAdjointWeakCoefficient_boundedByItsCFC from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

private abbrev Row := ASDAdjoint.AdjointModel
private abbrev Index := Fin ASDDomains.coefficientDimension

private theorem compact_mem {F : Type} [NormedAddCommGroup F] {K : Set (Model 4)}
    (hK : IsCompact K) {f : Model 4 → F} (hf : ContinuousOn f K) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict K) := by
  let _ : IsFiniteMeasure ((volume : Measure (Model 4)).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hC z hz

private theorem vector_mem {μ : Measure (Model 4)} {p : ℝ≥0∞}
    (b : Index → Row) (f : Index → Model 4 → ℝ) (hf : ∀ l, MemLp (f l) p μ) :
    MemLp (fun z => ∑ l, f l z • b l) p μ := by
  have hh (l : Index) : MemLp (fun z => f l z • b l) p μ :=
    (hf l).smul (memLp_top_const (b l))
  simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ (fun l _ => hh l)

private theorem tested_sum {K : Set (Model 4)} (hK : IsCompact K)
    (b : Index → Row) (f : Index → Model 4 → ℝ)
    (hf : ∀ l, MemLp (f l) 2 (volume.restrict K))
    (r : Model 4 → Row) (hr : ContinuousOn r K)
    (φ : Model 4 → ℝ) (hφ : Continuous φ) (hs : tsupport φ ⊆ K) :
    (∫ z in K, φ z • (r z + ∑ l, f l z • b l)) =
      (∫ z, φ z • r z) + ∑ l, (∫ z, f l z * φ z) • b l := by
  have hi (l : Index) : Integrable (fun z => (f l z * φ z) • b l) (volume.restrict K) :=
    ((hf l).integrable_mul (compact_mem hK hφ.continuousOn 2)).smul_const (b l)
  have he (z : Model 4) : φ z • (r z + ∑ l, f l z • b l) =
      φ z • r z + ∑ l, (f l z * φ z) • b l := by
    simp only [smul_add, Finset.smul_sum, smul_smul, mul_comm (φ z)]
  have hz (z : Model 4) (hz : z ∉ K) : φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))
  have ha : (∫ z in K, φ z • r z) = ∫ z, φ z • r z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by simp [hz z h]
  have hb (l : Index) : (∫ z in K, f l z * φ z) = ∫ z, f l z * φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by simp [hz z h]
  simp_rw [he]
  have hi₀ : Integrable (fun z => φ z • r z) (volume.restrict K) :=
    (hφ.continuousOn.smul hr).integrableOn_compact hK
  have hi₁ : Integrable (fun z => ∑ l, (f l z * φ z) • b l) (volume.restrict K) :=
    integrable_finsetSum Finset.univ (fun l _ => hi l)
  rw [integral_add hi₀ hi₁, ha, integral_finsetSum Finset.univ (fun l _ => hi l)]
  simp_rw [integral_smul_const, hb]

private theorem smooth_test {U : Set (Model 4)} (hU : IsOpen U)
    {f : Model 4 → Row} (hf : ContDiffOn ℝ ∞ f U) (dir : Model 4)
    (φ : Model 4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) :
    (∫ z, φ z • fderiv ℝ f z dir) = -(∫ z, fderiv ℝ φ z dir • f z) := by
  let K := tsupport φ
  let δφ := fun z => fderiv ℝ φ z dir
  let δf := fun z => fderiv ℝ f z dir
  have hδφ : Continuous δφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsδ : tsupport δφ ⊆ K := tsupport_fderiv_apply_subset ℝ dir
  have hδf : ContinuousOn δf U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hI (v : Model 4 → ℝ) (w : Model 4 → Row)
      (hv : ContinuousOn v K) (hw : ContinuousOn w K) (hvs : tsupport v ⊆ K) :
      Integrable (fun z => v z • w z) (volume : Measure (Model 4)) := by
    apply ((hv.smul hw).integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
    intro z hz
    change v z • w z = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hvs h), zero_smul]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (hI δφ f hδφ.continuousOn (hf.continuousOn.mono hs) hsδ)
    (hI φ δf hφ.continuous.continuousOn (hδf.mono hs) Subset.rfl)
    (hI φ f hφ.continuous.continuousOn (hf.continuousOn.mono hs) Subset.rfl)
    (fun z _ => hφ.differentiable (by simp) z)
    (fun z hz => ((hf z (hs hz)).contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by simp))

theorem the_same_ordinary_weak_partial_coefficients_form_the_actual_critical_affine_rows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let b := ASDDomains.coefficientBasis
      let g := S.metricData.metric
      let e := S4StereographicMetric.basis
      ∀ (h : ASDAdjoint.CovariantTensor E 1) (k : ASDAdjoint.CovariantTensor E 2)
        (r : Fin 4 → Model 4 → V),
        let A := fun (j : Fin 4) (z : Model 4) =>
          r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b h a ![j] l z • b l
        let D := fun (i j : Fin 4) (z : Model 4) =>
          fderiv ℝ (r j) z (e i) +
            ∑ l, CovariantWeakSobolev.weakPartialCoefficient V g S.nativeAdjoint.val b
              h k a i ![j] l z • b l
        CovariantWeakSobolev.WeakCovariantDerivative V g S.nativeAdjoint.val b h k →
        (∀ j, ContDiffOn ℝ ∞ (r j) U) →
        ∀ (K O : Set (Model 4)), IsCompact K → K ⊆ U → IsOpen O → O ⊆ K →
          let μ₀ := (volume : Measure (Model 4)).restrict K
          MemLp (fun z => ‖CovariantWeakSobolev.weightedTensor V g b (fun _ => 1) h (χ.symm z)‖) 4 μ₀ →
          OriginalNativeAffineWeakRows K O A D ∧ (∀ i, MemLp (A i) 4 μ₀) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro a χ T U b g e h k r A D hw hr K O hK hKU _hO hOK μ₀ h4
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) a) T.open_baseSet
  let f (j : Fin 4) (l : Index) :=
    CovariantWeakSobolev.tensorCoefficient V b h a ![j] l
  let d (i j : Fin 4) (l : Index) :=
    CovariantWeakSobolev.weakPartialCoefficient V g S.nativeAdjoint.val b h k a i ![j] l
  let dr (i j : Fin 4) (z : Model 4) := fderiv ℝ (r j) z (e i)
  have hrK (j : Fin 4) : ContinuousOn (r j) K := (hr j).continuousOn.mono hKU
  have hdrK (i j : Fin 4) : ContinuousOn (dr i j) K :=
    (((hr j).continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU).clm_apply continuousOn_const
  have hf (j : Fin 4) (l : Index) : MemLp (f j l) 2 μ₀ :=
    hw.1 a ![j] l K hK hKU
  have hd (i j : Fin 4) (l : Index) : MemLp (d i j l) 2 μ₀ :=
    correct_partial_locallyL2 g S.nativeAdjoint.val b
      (fun q t m n =>
        (originalActualAdjointChartConnectionCoefficient_smooth S S.reference.val.val
          S.nativeAdjoint q t m n).continuousOn)
      (fun q t m n =>
        (ChartLeviCivita.christoffel_smooth g q t m n).continuousOn.mono (fun _ hz => hz.1))
      hw a i ![j] l K hK hKU
  have hf4 (j : Fin 4) (l : Index) : MemLp (f j l) 4 μ₀ := by
    obtain ⟨M, _, hB⟩ :=
      originalAdjointWeakCoefficient_boundedByItsCFC S a ![j] l K hK hKU
    refine (h4.const_mul M).mono' (hf j l).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    change ‖f j l z‖ ≤ M * ‖CovariantWeakSobolev.weightedTensor V g b (fun _ => 1) h (χ.symm z)‖
    rw [Real.norm_eq_abs, unweighted_tensor_readout b g h (χ.symm z)]
    exact hB h z hz
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact (compact_mem hK (hrK j) 2).add (vector_mem b (f j) (hf j))
  · intro i j
    exact (compact_mem hK (hdrK i j) 2).add (vector_mem b (d i j) (hd i j))
  · intro φ hφ hc hs i j
    have hsK := hs.trans hOK
    have hsU := hsK.trans hKU
    let δ := fun z => fderiv ℝ φ z (e i)
    have hδ : Continuous δ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsδ : tsupport δ ⊆ K := (tsupport_fderiv_apply_subset ℝ (e i)).trans hsK
    have hweak (l : Index) : (∫ z, d i j l z * φ z) = -(∫ z, f j l z * δ z) := by
      have ht := hw.2.2 a i ![j] l φ hφ hc hsU
      rw [EuclideanSpace.basisFun_apply (Fin 4) ℝ i] at ht
      exact ht
    have hsm : (∫ z, φ z • dr i j z) = -(∫ z, δ z • r j z) :=
      smooth_test hU (hr j) (e i) φ hφ hc hsU
    change (∫ z in K, φ z • (dr i j z + ∑ l, d i j l z • b l)) =
      -(∫ z in K, δ z • (r j z + ∑ l, f j l z • b l))
    rw [tested_sum hK b (d i j) (hd i j) _ (hdrK i j) φ hφ.continuous hsK,
        tested_sum hK b (f j) (hf j) _ (hrK j) δ hδ hsδ, hsm]
    simp only [hweak, neg_smul, Finset.sum_neg_distrib, neg_add]
  · intro j
    exact (compact_mem hK (hrK j) 4).add (vector_mem b (f j) (hf4 j))

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows
