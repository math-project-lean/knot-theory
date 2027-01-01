import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorTransition
import KnotHolonomy.ContractRevision20261020.NativeMetricVolumeOpenSupport
import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeUniqueness

/-! One actual dependent tensor is reconstructed from continuous model
coefficients of its SAME original a.e. class. On overlaps, genuine bundle
transition continuity and positivity of the ORIGINAL metric volume turn
a.e. equality into pointwise equality. The final a.e. statement uses the
countable original common-chart cover, with no measurability premise on a
preferred chart-selection map. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeContinuousTensorGluing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeFixedChartTensorAssembly NativeFixedChartTensorTransition NativeMetricVolume
open NativeCovariantCalculus

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)] {p : ℕ}
local instance nativeContinuousTensorGlueMeasurableSpace : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeContinuousTensorGlueBorelSpace : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

def nativeContinuousTensorGlue
    (c : ASDGeometry.Complement G → Model 4 →
      ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F) :
    Tensor (n := 4) (V := V) p :=
  fun x => nativeFixedChartTensorAssembly F (V := V) x (c x) x

theorem nativeFixedChartModelTensor_eq_of_pointwise_eq
    (a x : ASDGeometry.Complement G) (T U : Tensor (n := 4) (V := V) p)
    (h : T x = U x) :
    nativeFixedChartModelTensor F (V := V) a T x = nativeFixedChartModelTensor F (V := V) a U x := by
  unfold nativeFixedChartModelTensor
  rw [h]

variable (hμ : ASDGeometry.MetricVolumeCondition G g μ)
  (T : Tensor (n := 4) (V := V) p)
  (c : ASDGeometry.Complement G → Model 4 →
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)

include hμ in
theorem nativeFixedChartTensorAssembly_ae (a : ASDGeometry.Complement G)
    (hae : (fun z => nativeFixedChartModelTensor F (V := V) a T ((extChartAt (𝓡 4) a).symm z))
      =ᵐ[volume.restrict (chartDomain F (V := V) a)] c a) :
    ∀ᵐ x ∂μ, x ∈ nativeTensorChartBase (n := 4) F (V := V) a →
      nativeFixedChartTensorAssembly F (V := V) a (c a) x = T x := by
  apply (actualCommonChart_predicate_ae_iff G g μ hμ a
    (trivializationAt F V a).baseSet
    (fun x => nativeFixedChartTensorAssembly F (V := V) a (c a) x = T x)).mpr
  rw [Filter.EventuallyEq,
    ae_restrict_iff' (nativeWeakChartDomain_isOpen F (V := V) a).measurableSet] at hae
  filter_upwards [hae] with z hz hzU
  have hx := nativeTensorChartBase_inverse_mem (n := 4) F a z hzU
  apply nativeFixedChartModelTensor_injective F a ((extChartAt (𝓡 4) a).symm z) hx
  rw [nativeFixedChartTensorAssembly_model F a (c a) _ hx,
    (extChartAt (𝓡 4) a).right_inv hzU.1]
  exact (hz hzU).symm

variable (hc : ∀ a, ContinuousOn (c a) (chartDomain F (V := V) a))
  (hae : ∀ a, (fun z => nativeFixedChartModelTensor F (V := V) a T ((extChartAt (𝓡 4) a).symm z))
    =ᵐ[volume.restrict (chartDomain F (V := V) a)] c a)

include hμ hc hae in
theorem nativeFixedChartTensorAssembly_overlap (a b x : ASDGeometry.Complement G)
    (hx : x ∈ nativeTensorChartBase (n := 4) F (V := V) a ∩ nativeTensorChartBase (n := 4) F (V := V) b) :
    nativeFixedChartTensorAssembly F (V := V) a (c a) x =
      nativeFixedChartTensorAssembly F (V := V) b (c b) x := by
  letI := actualMetricVolume_isOpenPosMeasure G g μ hμ
  let U := nativeTensorChartBase (n := 4) F (V := V) a ∩ nativeTensorChartBase (n := 4) F (V := V) b
  have hU : IsOpen U :=
    (nativeTensorChartBase_isOpen (n := 4) F a).inter (nativeTensorChartBase_isOpen (n := 4) F b)
  have ha := nativeFixedChartTensorAssembly_ae G g μ F hμ T c a (hae a)
  have hb := nativeFixedChartTensorAssembly_ae G g μ F hμ T c b (hae b)
  have heq : (fun y => nativeFixedChartModelTensor F (V := V) b
        (nativeFixedChartTensorAssembly F (V := V) a (c a)) y) =ᵐ[μ.restrict U]
      (fun y => nativeFixedChartModelTensor F (V := V) b
        (nativeFixedChartTensorAssembly F (V := V) b (c b)) y) := by
    rw [Filter.EventuallyEq,ae_restrict_iff' hU.measurableSet]
    filter_upwards [ha,hb] with y hya hyb hy
    exact nativeFixedChartModelTensor_eq_of_pointwise_eq G F b y _ _
      ((hya hy.1).trans (hyb hy.2).symm)
  have hca : ContinuousOn (fun y => nativeFixedChartModelTensor F (V := V) b
      (nativeFixedChartTensorAssembly F (V := V) a (c a)) y) U :=
    nativeFixedChartTensorAssembly_model_continuousOn F a b (c a) (hc a)
  have hcb : ContinuousOn (fun y => nativeFixedChartModelTensor F (V := V) b
      (nativeFixedChartTensorAssembly F (V := V) b (c b)) y) U :=
    (nativeFixedChartTensorAssembly_model_continuousOn F b b (c b) (hc b)).mono
      (fun y hy => ⟨hy.2,hy.2⟩)
  apply nativeFixedChartModelTensor_injective F b x hx.2
  exact Measure.eqOn_open_of_ae_eq heq hU hca hcb hx

include hμ hc hae in
/-- The pointwise-selected formula is equal on every original chart to
one fixed actual local assembly. Its values therefore have no residual
dependence on which available chart is selected. -/
theorem nativeContinuousTensorGlue_eq (a x : ASDGeometry.Complement G)
    (hx : x ∈ nativeTensorChartBase (n := 4) F (V := V) a) :
    nativeContinuousTensorGlue G F (V := V) c x = nativeFixedChartTensorAssembly F (V := V) a (c a) x := by
  exact nativeFixedChartTensorAssembly_overlap G g μ F hμ T c hc hae x a x
    ⟨nativeTensorChartBase_self (n := 4) F x,hx⟩

include hμ hc hae in
theorem nativeContinuousTensorGlue_model (a x : ASDGeometry.Complement G)
    (hx : x ∈ nativeTensorChartBase (n := 4) F (V := V) a) :
    nativeFixedChartModelTensor F (V := V) a (nativeContinuousTensorGlue G F (V := V) c) x =
      c a (extChartAt (𝓡 4) a x) := by
  calc
    nativeFixedChartModelTensor F (V := V) a (nativeContinuousTensorGlue G F (V := V) c) x =
        nativeFixedChartModelTensor F (V := V) a (nativeFixedChartTensorAssembly F (V := V) a (c a)) x :=
      nativeFixedChartModelTensor_eq_of_pointwise_eq G F a x _ _
        (nativeContinuousTensorGlue_eq G g μ F hμ T c hc hae a x hx)
    _ = _ := nativeFixedChartTensorAssembly_model F a (c a) x hx

include hμ hc hae in
theorem nativeContinuousTensorGlue_model_continuousOn (a : ASDGeometry.Complement G) :
    ContinuousOn (nativeFixedChartModelTensor F (V := V) a (nativeContinuousTensorGlue G F (V := V) c))
      (nativeTensorChartBase (n := 4) F (V := V) a) := by
  have hcont : ContinuousOn (fun x => c a (extChartAt (𝓡 4) a x))
      (nativeTensorChartBase (n := 4) F (V := V) a) :=
    (hc a).comp ((continuousOn_extChartAt a).mono (fun x hx => hx.1))
      (fun x hx => nativeTensorChartBase_chart_mem (n := 4) F a x hx)
  apply hcont.congr
  intro x hx
  exact nativeContinuousTensorGlue_model G g μ F hμ T c hc hae a x hx

include hμ hc hae in
/-- The countable original common-chart cover proves one global a.e.
identity, even though the tensor formula used a point-dependent chart. -/
theorem nativeContinuousTensorGlue_ae :
    ∀ᵐ x ∂μ, nativeContinuousTensorGlue G F (V := V) c x = T x := by
  apply (actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ
    (fun x => nativeContinuousTensorGlue G F (V := V) c x = T x)).mpr
  intro a
  apply (actualCommonChart_predicate_ae_iff G g μ hμ a
    (trivializationAt F V a).baseSet
    (fun x => nativeContinuousTensorGlue G F (V := V) c x = T x)).mp
  filter_upwards [nativeFixedChartTensorAssembly_ae G g μ F hμ T c a (hae a)] with x hx hxa
  exact (nativeContinuousTensorGlue_eq G g μ F hμ T c hc hae a x hxa).trans (hx hxa)

#print axioms nativeFixedChartTensorAssembly_overlap
#print axioms nativeContinuousTensorGlue_model_continuousOn
#print axioms nativeContinuousTensorGlue_ae

end KnotHolonomy.ContractRevision20261020.NativeContinuousTensorGluing
