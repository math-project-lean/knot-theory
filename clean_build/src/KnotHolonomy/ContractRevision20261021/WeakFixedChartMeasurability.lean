import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
import KnotHolonomy.ContractRevision20261020.NativeChartLocalLpTransport

/-!
Measurability of a ROUGH actual tensor in genuine fixed charts, derived from
the original local weak coefficient conditions. This does not use a smooth
core approximation, the old global coefficient carrier, or an unproved
measurable inverse of the new selected coefficient map.

The finite basis expansion reconstructs the SAME actual model tensor. The
original metric-volume law then transports its compact L2 membership to the
same physical chart. These are local ingredients for reverse density, not
the reverse density theorem itself.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.WeakFixedChartMeasurability
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

private theorem finiteSum_memLp {X I W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup W] (mu : Measure X) (q : ℝ≥0∞)
    (s : Finset I) (f : I → X → W)
    (hf : ∀ i ∈ s, MemLp (f i) q mu) :
    MemLp (fun x => ∑ i ∈ s, f i x) q mu := by
  exact memLp_finsetSum s hf

/-- Every scalar coefficient is used in one finite model tensor. This
finite expansion preserves Lp membership without a smoothness premise. -/
theorem scalarChartModel_memLp {n p r : ℕ}
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Module.Basis (Fin r) ℝ F)
    (c : (Fin p → Fin n) → Fin r → Model n → ℝ)
    (mu : Measure (Model n)) (q : ℝ≥0∞)
    (hc : ∀ index out, MemLp (c index out) q mu) :
    MemLp (nativeScalarChartModel F b c) q mu := by
  classical
  have hf (index : Fin p → Fin n) :
      MemLp (fun z => ∑ out : Fin r, c index out z • b out) q mu := by
    apply finiteSum_memLp
    intro out _
    exact (hc index out).continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b out))
  change MemLp (fun z => ∑ index : Fin p → Fin n,
    (actualModelTensorMonomial index).smulRight (∑ out : Fin r, c index out z • b out)) q mu
  apply finiteSum_memLp
  intro index _
  exact (hf index).continuousLinearMap_comp
    (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => Model n) F
      (actualModelTensorMonomial index))

section FixedChart
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- The original scalar local L2 conditions give compact L2 for the
literal original model tensor, with every tensor slot reconstructed. -/
theorem fixedChartModelTensor_compact_memLp {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (a : M)
    (hT : ∀ index out, LocallyL2 (chartDomain F (V := V) a)
      (tensorCoefficient F b T a index out))
    (C : Set (Model n)) (hC : IsCompact C)
    (hsub : C ⊆ chartDomain F (V := V) a) :
    MemLp (fun z => nativeFixedChartModelTensor F a T ((extChartAt (𝓡 n) a).symm z))
      2 (volume.restrict C) := by
  let c := tensorCoefficient F b T a
  have hm := scalarChartModel_memLp F b c (volume.restrict C) 2
    (fun index out => hT index out C hC hsub)
  have he : (fun z => nativeFixedChartModelTensor F a T ((extChartAt (𝓡 n) a).symm z))
      =ᵐ[volume.restrict C] nativeScalarChartModel F b c := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact nativeFixedChartModelTensor_eq_scalarModel F b a T c z (hsub hz)
      (fun _ _ => rfl)
  exact (memLp_congr_ae he).mpr hm

/-- Local integrability is obtained on the actual open coordinate domain,
so the local scalar witnesses do not leave a measurability hypothesis. -/
theorem fixedChartModelTensor_locallyIntegrableOn {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (a : M)
    (hT : ∀ index out, LocallyL2 (chartDomain F (V := V) a)
      (tensorCoefficient F b T a index out)) :
    LocallyIntegrableOn
      (fun z => nativeFixedChartModelTensor F a T ((extChartAt (𝓡 n) a).symm z))
      (chartDomain F (V := V) a) volume := by
  rw [locallyIntegrableOn_iff (nativeWeakChartDomain_isOpen F a).isLocallyClosed]
  intro C hsub hC
  letI : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fixedChartModelTensor_compact_memLp F b T a hT C hC hsub)

theorem fixedChartModelTensor_aestronglyMeasurable {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (a : M)
    (hT : ∀ index out, LocallyL2 (chartDomain F (V := V) a)
      (tensorCoefficient F b T a index out)) :
    AEStronglyMeasurable
      (fun z => nativeFixedChartModelTensor F a T ((extChartAt (𝓡 n) a).symm z))
      (volume.restrict (chartDomain F (V := V) a)) :=
  (fixedChartModelTensor_locallyIntegrableOn F b T a hT).aestronglyMeasurable

variable [SecondCountableTopology M]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  [MeasurableSpace M] (mu : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- Every order of the SAME E21 weak family supplies the actual local
coefficient conditions, including the terminal tensor. -/
theorem weakJet_fixedChartModelTensor_aestronglyMeasurable
    (J : WeakJetFamily (n := n) (V := V) p k)
    (hJ : IsWeakJet F g A b mu weight p k J) (a : M) (j : Fin (k + 1)) :
    AEStronglyMeasurable
      (fun z => nativeFixedChartModelTensor F a (J j) ((extChartAt (𝓡 n) a).symm z))
      (volume.restrict (chartDomain F (V := V) a)) := by
  apply fixedChartModelTensor_aestronglyMeasurable F b (J j) a
  exact Fin.cases (hJ.1 a) (fun i => (hJ.2.1 i).2.1 a) j
end FixedChart

section PhysicalMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G)
  (hmu : ASDGeometry.MetricVolumeCondition G g mu)
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

include hmu in
/-- The exact original metric-volume transfer supplies physical compact
chart L2 membership from the SAME rough tensor's local coefficients. -/
theorem actualFixedChartModelTensor_compact_memLp
    {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (a : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hsub : C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a),
      (∀ index out, LocallyL2 (chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
        (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis T a index out)) →
      MemLp (nativeFixedChartModelTensor ASDAdjoint.AdjointModel a T) 2
        ((mu.restrict (extChartAt (𝓡 4) a).source).restrict
          ((extChartAt (𝓡 4) a) ⁻¹' C)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hsub hT
  exact actualCompactChart_local_native_memLp G g mu hmu a C hC
    (fun z hz => (hsub hz).1) 2
    (nativeFixedChartModelTensor ASDAdjoint.AdjointModel a T)
    (fixedChartModelTensor_compact_memLp ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      T a hT C hC hsub)

include hmu in
/-- Each point of a genuine fixed chart has an actual open neighborhood
on which the SAME rough tensor's fixed model field is physically measurable.
No global inverse-coordinate measurability is taken as an assumption. -/
theorem actualFixedChartModelTensor_measurable_near
    {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (a x : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    x ∈ nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a →
    (∀ index out, LocallyL2 (chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis T a index out)) →
    ∃ U : Set (ASDGeometry.Complement G), IsOpen U ∧ x ∈ U ∧
      U ⊆ nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a ∧
      AEStronglyMeasurable (nativeFixedChartModelTensor ASDAdjoint.AdjointModel a T)
        (mu.restrict U) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hx hT
  let e := extChartAt (𝓡 4) a
  obtain ⟨C, hC, hxC, hCU⟩ := exists_compact_subset
    (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
    (nativeTensorChartBase_chart_mem (n := 4) ASDAdjoint.AdjointModel a x hx)
  let U : Set (ASDGeometry.Complement G) := e.source ∩ e ⁻¹' interior C
  have hU : IsOpen U :=
    (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) isOpen_interior
  have hUsub : U ⊆ nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hcy := hCU (interior_subset hy.2)
    have hmem : e.symm (e y) ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet := hcy.2
    simpa only [e.left_inv hy.1] using hmem
  have hmem := actualFixedChartModelTensor_compact_memLp G g mu hmu E J T a C hC hCU hT
  refine ⟨U, hU, ⟨hx.1, hxC⟩, hUsub, ?_⟩
  have hrestrict : mu.restrict U ≤ (mu.restrict e.source).restrict (e ⁻¹' C) := by
    rw [Measure.restrict_restrict' (isOpen_extChartAt_source a).measurableSet]
    apply Measure.restrict_mono
    · intro y hy
      refine ⟨?_, hy.1⟩
      change e y ∈ C
      exact interior_subset (show e y ∈ interior C from hy.2)
    · exact le_rfl
  exact hmem.aestronglyMeasurable.mono_measure hrestrict
end PhysicalMeasure

#print axioms scalarChartModel_memLp
#print axioms fixedChartModelTensor_compact_memLp
#print axioms fixedChartModelTensor_aestronglyMeasurable
#print axioms weakJet_fixedChartModelTensor_aestronglyMeasurable
#print axioms actualFixedChartModelTensor_compact_memLp
#print axioms actualFixedChartModelTensor_measurable_near

end KnotHolonomy.ContractRevision20261021.WeakFixedChartMeasurability
