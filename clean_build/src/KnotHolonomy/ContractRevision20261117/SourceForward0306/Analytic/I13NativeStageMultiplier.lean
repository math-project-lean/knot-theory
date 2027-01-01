import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PhysicalPositiveCore
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.ChartDistributionWeight
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactCutoff
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
open NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
theorem weightExtension (w : BaseWeight A) (i : A.Chart) (K : Set A.Model) (hK : IsCompact K)
    (hU : K ⊆ A.domain i) : ∃ W : A.Model → ℝ, ContDiff ℝ ∞ W ∧ ∀ x ∈ K, W x = w.val (A.projection i x) := by
  obtain ⟨b,hb,hc,hs,he⟩ := GC01.compactSmoothCutoff hK (A.domain_open i) hU
  refine ⟨fun x => b x * w.val (A.projection i x),?_,fun x hx => by dsimp only; rw [he x hx,one_mul]⟩
  apply contDiff_of_compact_inside (A.domain_open i) hc hs
  · exact hb.contDiffOn.mul (w.smooth i)
  · intro x hx
    rw [show b x = 0 from (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds,zero_mul]
variable {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
def chartWeightMap (R : NativeLinearTransport A F) (w : BaseWeight A) (i : A.Chart) (K : Set A.Model) :
    nativeChartStage R i K →ₗ[ℝ] nativeChartStage R i K where
  toFun s := by
    refine ⟨coreEquiv R w s.val,?_,?_⟩
    · intro x hx
      change w.val _ • s.val.val i x = 0
      rw [s.property.1 x hx,smul_zero]
    · intro j y hy h
      change w.val _ • s.val.val j y = 0
      rw [s.property.2 j y hy h,smul_zero]
  map_add' s t := Subtype.ext ((coreEquiv R w).map_add s.val t.val)
  map_smul' c s := Subtype.ext ((coreEquiv R w).map_smul c s.val)
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V} {q : ℕ}
theorem coefficientWeight_bound (R : NativeOrderedTensorData A V B q) (w : BaseWeight A)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a c (s : nativeChartStage R.toNativeLinearTransport i K),
      jetMax N (nativeCoefficientStageLinearMap R i a c K hK hU (chartWeightMap _ w i K s)) ≤
      D * jetMax N (nativeCoefficientStageLinearMap R i a c K hK hU s) := by
  obtain ⟨W,hW,he⟩ := weightExtension w i K hK hU
  obtain ⟨D,hD,hb⟩ := stageWeightBound (r:=3) W hW hK N
  refine ⟨D,hD,fun a c s => ?_⟩
  let t := nativeCoefficientStageLinearMap R i a c K hK hU s
  have e : nativeCoefficientStageLinearMap R i a c K hK hU (chartWeightMap _ w i K s) = stageWeight W hW t := by
    apply Subtype.ext; funext x
    change c • nativeColourReadout B i a (w.val (A.projection i x) • s.val.val i x) = W x • (c • nativeColourReadout B i a (s.val.val i x))
    rw [map_smul,smul_comm c]
    by_cases h : x ∈ K
    · rw [he x h]
    · rw [s.property.1 x h,map_zero,smul_zero,smul_zero,smul_zero]
  rw [e]; exact hb t
#print axioms coefficientWeight_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
