import GeometryTensorJetEnergy
import GeometryCompactJetSupport
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeWeakJetFaithfulness
namespace P038.RawChartCore
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V} {q r : ℕ} (Rq : NativeOrderedTensorData A V Adj q)
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (L : NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE r)

abbrev Stage := NativeCompactTestStages.nativeChartStage Rq.toNativeLinearTransport i K

def field (s : Stage Rq i K) : A.Model → NativeE r := fun x => L (s.val.val i x)

@[simp] theorem field_apply (s : Stage Rq i K) (x : A.Model) :
    field Rq i K L s x = L (s.val.val i x) := rfl

theorem field_zero_outside (s : Stage Rq i K) (x : A.Model) (hx : x ∉ K) :
    field Rq i K L s x = 0 := by
  rw [field_apply,s.property.1 x hx,map_zero]

include hK in
theorem field_compact (s : Stage Rq i K) : HasCompactSupport (field Rq i K L s) :=
  HasCompactSupport.intro hK (field_zero_outside Rq i K L s)

include hK hKU in
theorem field_smooth (s : Stage Rq i K) : ContDiff ℝ ∞ (field Rq i K L s) := by
  apply NativeCompactTestStages.contDiff_of_compact_inside (A.domain_open i) hK hKU
  · exact L.contDiff.comp_contDiffOn (NativeCompactCore.core_smooth s.val i)
  · exact field_zero_outside Rq i K L s

/-- Literal compact native field, put in Schwartz space using its proved
smoothness and its original compact support. -/
def schwartz : Stage Rq i K →ₗ[ℝ] SchwartzMap A.Model (NativeE r) where
  toFun s := (field_compact Rq i K hK L s).toSchwartzMap (field_smooth Rq i K hK hKU L s)
  map_add' s t := by
    apply SchwartzMap.ext
    intro x
    change L (s.val.val i x + t.val.val i x) = L (s.val.val i x) + L (t.val.val i x)
    exact L.map_add (s.val.val i x) (t.val.val i x)
  map_smul' c s := by
    apply SchwartzMap.ext
    intro x
    change L (c • s.val.val i x) = c • L (s.val.val i x)
    exact L.map_smul c (s.val.val i x)

@[simp] theorem schwartz_apply (s : Stage Rq i K) (x : A.Model) :
    schwartz Rq i K hK hKU L s x = field Rq i K L s x := rfl

def graphCore (m : ℕ) : Stage Rq i K →ₗ[ℝ] SchwartzGraphCore A.dimension r m :=
  schwartz Rq i K hK hKU L

/-- The original E03 graph completion insertion, applied to the same field. -/
def graph (m : ℕ) : Stage Rq i K →ₗ[ℝ] SchwartzGraphCompletion A.dimension r m :=
  UniformSpace.Completion.toComplL.toLinearMap.comp (graphCore Rq i K hK hKU L m)

@[simp] theorem graph_core (m : ℕ) (s : Stage Rq i K) :
    graph Rq i K hK hKU L m s =
      ((graphCore Rq i K hK hKU L m s) : SchwartzGraphCompletion A.dimension r m) := rfl

/-- The same native field is the literal zero-slot representative. -/
theorem graph_zero_ae (m : ℕ) (s : Stage Rq i K) :
    (fun x => completedWeakSlot A.dimension r m (zeroJetIndex A.dimension m)
      (graph Rq i K hK hKU L m s) x) =ᵐ[volume] field Rq i K L s := by
  change (fun x => (completedWeakJet A.dimension r m
    ((graphCore Rq i K hK hKU L m s) : SchwartzGraphCompletion A.dimension r m)).slot
    (zeroJetIndex A.dimension m) x) =ᵐ[volume] field Rq i K L s
  rw [completedWeakJet_zero_core]
  exact (schwartz Rq i K hK hKU L s).coeFn_toLp 2 volume

theorem graph_energy_bounds (m : ℕ) (s : Stage Rq i K) :
    ‖graph Rq i K hK hKU L m s‖^2 ≤
        (∫ x, P038.FlatJetEnergy.energy A.dimension r m (field Rq i K L s) x) ∧
      (∫ x, P038.FlatJetEnergy.energy A.dimension r m (field Rq i K L s) x) ≤
        (m+1:ℕ) * ‖graph Rq i K hK hKU L m s‖^2 :=
  P038.FlatJetEnergy.original_core_bounds A.dimension r m (graphCore Rq i K hK hKU L m s)

include hK hKU in
theorem graph_energy_integrable (m : ℕ) (s : Stage Rq i K) :
    Integrable (P038.FlatJetEnergy.energy A.dimension r m (field Rq i K L s)) volume :=
  P038.FlatJetEnergy.schwartz_energy_integrable A.dimension r m (schwartz Rq i K hK hKU L s)

end P038.RawChartCore
