import KnotHolonomy.ContractRevision20261021.TensorReconstruction
import KnotHolonomy.ContractRevision20261020.NativeWeakPairUniqueness
import KnotHolonomy.ContractRevision20261020.NativeChartMeasureTransfer

/-! Zero-jet uniqueness for the new maximal weak jet carrier. The physical
local weak derivative and actual metric volume are unchanged. Uniqueness of
those local derivative tests is reused; all global coefficient injections and
Lp equality arguments are reproved for the new Borel metric coefficients.
No equivalence with the old selected coefficient carrier is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.MetricWeakUniqueness
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeMetricWeakUniquenessMeasurable : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeMetricWeakUniquenessBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (A : CovariantDerivative (𝓡 4) F V)

theorem nativeMetricWeakDerivative_ae_unique {p : ℕ}
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a c : Tensor (n := 4) (V := V) p)
    (da dc : Tensor (n := 4) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da)
    (hdc : WeakCovariantDerivative F g A b c dc)
    (hac : ∀ᵐ x ∂μ, a x = c x) : ∀ᵐ x ∂μ, da x = dc x := by
  apply (actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ
    (fun x => da x = dc x)).mpr
  intro q
  exact nativeWeakDerivative_tensor_eq_of_tensor_chart_ae F b g A hA a c da dc hda hdc q
    ((actual_ae_iff_nativeWeakChart_ae G g μ F (V := V) hμ
      (fun x => a x = c x)).mp hac q)

variable (weight : ASDGeometry.Complement G → ℝ) (p k : ℕ)

/-- Equality of the two actual zero tensors propagates through the two
new weak-jet families, at every derivative order and for original μ. -/
theorem nativeMetricWeakJet_tensor_ae_unique
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (J L : WeakJetFamily (n := 4) (V := V) p k)
    (hJ : IsWeakJet F g A b μ weight p k J)
    (hL : IsWeakJet F g A b μ weight p k L)
    (hzero : ∀ᵐ x ∂μ, J 0 x = L 0 x) :
    ∀ j : Fin (k + 1), ∀ᵐ x ∂μ, J j x = L j x := by
  intro j
  induction j using Fin.induction with
  | zero => exact hzero
  | succ j ih =>
      exact nativeMetricWeakDerivative_ae_unique G g μ F b A hμ hA
        (J j.castSucc) (L j.castSucc) (J j.succ) (L j.succ)
        (hJ.2.1 j) (hL.2.1 j) ih

theorem nativeWeakJet_zeroJet_eq_tensor_ae
    (hw : ∀ q, weight q ≠ 0)
    (J L : WeakJetWitness F g A b μ weight p k)
    (hzero : weakJetLpMap F g A b μ weight p k J 0 =
      weakJetLpMap F g A b μ weight p k L 0) :
    ∀ᵐ x ∂μ, J.val 0 x = L.val 0 x := by
  have hzero' : (J.property.2.2 0).toLp
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor F g b weight (J.val 0)) =
      (L.property.2.2 0).toLp
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor F g b weight (L.val 0)) := hzero
  have hcoeff := ((J.property.2.2 0).toLp_eq_toLp_iff (L.property.2.2 0)).mp hzero'
  filter_upwards [hcoeff] with x hx
  exact weightedTensor_pointwise_injective F g b weight x (hw x)
    (J.val 0) (L.val 0) hx

theorem nativeWeakJetLpMap_eq_of_zeroJet
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hw : ∀ q, weight q ≠ 0)
    (J L : WeakJetWitness F g A b μ weight p k)
    (hzero : weakJetLpMap F g A b μ weight p k J 0 =
      weakJetLpMap F g A b μ weight p k L 0) :
    weakJetLpMap F g A b μ weight p k J = weakJetLpMap F g A b μ weight p k L := by
  have hJL := nativeMetricWeakJet_tensor_ae_unique G g μ F b A weight p k hμ hA
    J.val L.val J.property L.property
    (nativeWeakJet_zeroJet_eq_tensor_ae G g μ F b A weight p k hw J L hzero)
  apply PiLp.ext
  intro j
  change (J.property.2.2 j).toLp
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor F g b weight (J.val j)) =
    (L.property.2.2 j).toLp
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor F g b weight (L.val j))
  apply MemLp.toLp_congr
  filter_upwards [hJL j] with x hx
  simp only [weightedTensor, weightedTensorCoefficients, metricTensorCoefficient, hx]

/-- Exact E21 ZeroJetUniquenessGoal for the actual maximal weak
Sobolev carrier. It is not asserted for the orbifold-core closure until that
closure's actual weak-derivative admission has itself been proved. -/
theorem nativeMaximalWeak_zeroJetUniquenessGoal
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hw : ∀ q, weight q ≠ 0) :
    ZeroJetUniquenessGoal F g A b μ weight p k := by
  intro u v huv
  obtain ⟨J, hJ⟩ := u.property
  obtain ⟨L, hL⟩ := v.property
  apply Subtype.ext
  calc
    u.val = weakJetLpMap F g A b μ weight p k J := hJ.symm
    _ = weakJetLpMap F g A b μ weight p k L :=
      nativeWeakJetLpMap_eq_of_zeroJet G g μ F b A weight p k hμ hA hw J L
        (by rw [hJ, hL]; exact huv)
    _ = v.val := hL

#print axioms nativeMetricWeakDerivative_ae_unique
#print axioms nativeMetricWeakJet_tensor_ae_unique
#print axioms nativeWeakJet_zeroJet_eq_tensor_ae
#print axioms nativeWeakJetLpMap_eq_of_zeroJet
#print axioms nativeMaximalWeak_zeroJetUniquenessGoal

end KnotHolonomy.ContractRevision20261021.MetricWeakUniqueness
