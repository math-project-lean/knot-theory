import GeometryTargetCoefficientEnergy
import GeometryRawChartNorms
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
namespace P038.TargetChartCore
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V}
  (R0 : NativeOrderedTensorData A V Adj 0) (Ra : NativeAlternatingTensorData A V Adj 2)
  (R2 : NativeOrderedTensorData A V Adj 2) (H : NativeHodgeTwoData A V)
  (i : A.Chart) (K : Set A.Model)

def orderedPart : (ActualNativeCores.selfDualSubmodule A V Adj Ra H) →ₗ[ℝ]
    NativeCompactCore.Core A (fun j => NativeOrdered A.dimension 2 (V j)) R2.toNativeLinearTransport :=
  (alternatingCoreToOrdered Ra R2).comp (ActualNativeCores.selfDualSubmodule A V Adj Ra H).subtype

/-- A literal compact-support submodule of the original genuine target core. -/
def Stage : Submodule ℝ (ActualNativeCores.Target A V Adj Ra H R0) :=
  (P038.RawChartCore.Stage R0 i K).prod
    ((P038.RawChartCore.Stage R2 i K).comap (orderedPart Ra R2 H))

def scalarStage : Stage R0 Ra R2 H i K →ₗ[ℝ] P038.RawChartCore.Stage R0 i K where
  toFun s := ⟨s.val.1,s.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensorStage : Stage R0 Ra R2 H i K →ₗ[ℝ] P038.RawChartCore.Stage R2 i K where
  toFun s := ⟨orderedPart Ra R2 H s.val.2,s.property.2⟩
  map_add' _ _ := by apply Subtype.ext; exact map_add (orderedPart Ra R2 H) _ _
  map_smul' _ _ := by apply Subtype.ext; exact map_smul (orderedPart Ra R2 H) _ _

def nativeField (s : Stage R0 Ra R2 H i K) (x : A.Model) :
    P038.TargetCoefficientEnergy.Fibre A.dimension (V i) :=
  (s.val.1.val i x,s.val.2.val.val i x)

theorem nativeField_zero_outside (s : Stage R0 Ra R2 H i K) (x : A.Model) (hx : x ∉ K) :
    nativeField R0 Ra R2 H i K s x = 0 := by
  apply Prod.ext
  · exact s.property.1.1 x hx
  · ext w
    exact congrArg (fun T : NativeOrdered A.dimension 2 (V i) => T w) (s.property.2.1 x hx)

theorem nativeField_smooth_on (s : Stage R0 Ra R2 H i K) :
    ContDiffOn ℝ ∞ (nativeField R0 Ra R2 H i K s) (A.domain i) :=
  (NativeCompactCore.core_smooth s.val.1 i).prodMk (NativeCompactCore.core_smooth s.val.2.val i)

variable {r : ℕ} (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (L : P038.TargetCoefficientEnergy.Fibre A.dimension (V i) ≃L[ℝ] NativeE r)

def field (s : Stage R0 Ra R2 H i K) (x : A.Model) : NativeE r :=
  L (nativeField R0 Ra R2 H i K s x)

theorem field_zero_outside (s : Stage R0 Ra R2 H i K) (x : A.Model) (hx : x ∉ K) :
    field R0 Ra R2 H i K L s x = 0 := by
  change L (nativeField R0 Ra R2 H i K s x) = 0
  rw [nativeField_zero_outside R0 Ra R2 H i K s x hx,map_zero]

include hK in
theorem field_compact (s : Stage R0 Ra R2 H i K) : HasCompactSupport (field R0 Ra R2 H i K L s) :=
  HasCompactSupport.intro hK (field_zero_outside R0 Ra R2 H i K L s)

include hK hKU in
theorem field_smooth (s : Stage R0 Ra R2 H i K) : ContDiff ℝ ∞ (field R0 Ra R2 H i K L s) := by
  apply NativeCompactTestStages.contDiff_of_compact_inside (A.domain_open i) hK hKU
  · exact L.contDiff.comp_contDiffOn (nativeField_smooth_on R0 Ra R2 H i K s)
  · exact field_zero_outside R0 Ra R2 H i K L s

def schwartz : Stage R0 Ra R2 H i K →ₗ[ℝ] SchwartzMap A.Model (NativeE r) where
  toFun s := (field_compact R0 Ra R2 H i K hK L s).toSchwartzMap (field_smooth R0 Ra R2 H i K hK hKU L s)
  map_add' s t := by
    apply SchwartzMap.ext
    intro x
    change L (nativeField R0 Ra R2 H i K s x + nativeField R0 Ra R2 H i K t x) = _
    exact L.map_add _ _
  map_smul' c s := by
    apply SchwartzMap.ext
    intro x
    change L (c • nativeField R0 Ra R2 H i K s x) = _
    exact L.map_smul _ _

def graphCore (m : ℕ) : Stage R0 Ra R2 H i K →ₗ[ℝ] SchwartzGraphCore A.dimension r m :=
  schwartz R0 Ra R2 H i K hK hKU L

def graph (m : ℕ) : Stage R0 Ra R2 H i K →ₗ[ℝ] SchwartzGraphCompletion A.dimension r m :=
  UniformSpace.Completion.toComplL.toLinearMap.comp (graphCore R0 Ra R2 H i K hK hKU L m)

theorem graph_zero_ae (m : ℕ) (s : Stage R0 Ra R2 H i K) :
    (fun x => NativeWeakJetFaithfulness.completedWeakSlot A.dimension r m (zeroJetIndex A.dimension m)
      (graph R0 Ra R2 H i K hK hKU L m s) x) =ᵐ[volume] field R0 Ra R2 H i K L s := by
  change (fun x => (NativeWeakJetFaithfulness.completedWeakJet A.dimension r m
    ((graphCore R0 Ra R2 H i K hK hKU L m s) : SchwartzGraphCompletion A.dimension r m)).slot
    (zeroJetIndex A.dimension m) x) =ᵐ[volume] _
  rw [NativeWeakJetFaithfulness.completedWeakJet_zero_core]
  exact (schwartz R0 Ra R2 H i K hK hKU L s).coeFn_toLp 2 volume

theorem graph_energy_bounds (m : ℕ) (s : Stage R0 Ra R2 H i K) :
    ‖graph R0 Ra R2 H i K hK hKU L m s‖^2 ≤
        (∫ x, P038.FlatJetEnergy.energy A.dimension r m (field R0 Ra R2 H i K L s) x) ∧
      (∫ x, P038.FlatJetEnergy.energy A.dimension r m (field R0 Ra R2 H i K L s) x) ≤
        (m+1:ℕ) * ‖graph R0 Ra R2 H i K hK hKU L m s‖^2 :=
  P038.FlatJetEnergy.original_core_bounds A.dimension r m (graphCore R0 Ra R2 H i K hK hKU L m s)

include hK hKU in
theorem graph_energy_integrable (m : ℕ) (s : Stage R0 Ra R2 H i K) :
    Integrable (P038.FlatJetEnergy.energy A.dimension r m (field R0 Ra R2 H i K L s)) volume :=
  P038.FlatJetEnergy.schwartz_energy_integrable A.dimension r m (schwartz R0 Ra R2 H i K hK hKU L s)
end P038.TargetChartCore
