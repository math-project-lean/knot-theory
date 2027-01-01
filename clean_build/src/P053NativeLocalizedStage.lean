import P053E28NativeReconstruction
import GeometryStageInstances

/-! Exact raw ordered chart localization and finite synthesis. The already
proved original native scalar action is reused. Draft, not a verified output. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxErrors 10
open Set Function
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace P053.NativeLocalizedStage
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} (Rq : NativeOrderedTensorData A V B q)
local notation "F" => fun j => NativeOrdered A.dimension q (V j)
local notation "Core" => NativeCompactCore.Core A F Rq.toNativeLinearTransport
local instance : AddCommGroup Core :=
  P038.StageInstances.linearCoreAddGroup Rq.toNativeLinearTransport
local instance (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (P038.RawChartCore.Stage Rq i K) :=
  P038.StageInstances.orderedAddGroup Rq i K
local instance (i : A.Chart) (K : Set A.Model) :
    Module ℝ (P038.RawChartCore.Stage Rq i K) :=
  P038.StageInstances.orderedModule Rq i K

variable (i : A.Chart) (K : Set A.Model) (rho : M → ℝ)
  (hrho : ∀ j, ContDiffOn ℝ ∞ (fun z => rho (A.projection j z)) (A.domain j))
  (hcoord : ∀ z ∈ A.domain i, z ∉ K → rho (A.projection i z) = 0)
  (hsupp : tsupport rho ⊆ A.projection i '' K)

/-- A literal scalar cutoff with its original coordinate and projected
supports produces the original compact chart stage. Local chart orders and
all deck compatibility are unchanged. It introduces no new field. -/
def localize : Core →ₗ[ℝ] P038.RawChartCore.Stage Rq i K where
  toFun s := ⟨P053E28.nativeScalar A F Rq.toNativeLinearTransport rho hrho s, by
    constructor
    · intro z hzK
      change rho (A.projection i z) • s.val i z = 0
      by_cases hz : z ∈ A.domain i
      · rw [hcoord z hz hzK,zero_smul]
      · rw [s.property.2.2.2 i z hz,smul_zero]
    · intro j z hz hp
      change rho (A.projection j z) • s.val j z = 0
      have hr : rho (A.projection j z) = 0 := by
        by_contra h
        exact hp (hsupp (subset_tsupport rho h))
      rw [hr,zero_smul]⟩
  map_add' s t := Subtype.ext
    ((P053E28.nativeScalar A F Rq.toNativeLinearTransport rho hrho).map_add s t)
  map_smul' c s := Subtype.ext
    ((P053E28.nativeScalar A F Rq.toNativeLinearTransport rho hrho).map_smul c s)

@[simp] theorem localize_readback (s : Core) (j : A.Chart) (z : A.Model) :
    (localize Rq i K rho hrho hcoord hsupp s).val.val j z =
      rho (A.projection j z) • s.val j z := rfl

section Finite
variable {ι : Type w} [Fintype ι]
  (chart : ι → A.Chart) (compactSet : ι → Set A.Model)

/-- Synthesis is the finite sum of the same raw native cores. Its values
may be outside the global signed submodule; the physical factorization is
recovered after applying it to the actual localization of a physical core. -/
def reconstruct : ((j : ι) → P038.RawChartCore.Stage Rq (chart j) (compactSet j)) →ₗ[ℝ] Core where
  toFun a := ∑ j, (a j).val
  map_add' a b := by
    simp only [Submodule.coe_add,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]

@[simp] theorem reconstruct_readback
    (a : (j : ι) → P038.RawChartCore.Stage Rq (chart j) (compactSet j))
    (i : A.Chart) (z : A.Model) :
    (reconstruct Rq chart compactSet a).val i z = ∑ j, (a j).val.val i z := by
  simp only [reconstruct,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Finset.sum_apply]

variable (cutoff : ι → M → ℝ)
  (hcutoff : ∀ j i, ContDiffOn ℝ ∞ (fun z => cutoff j (A.projection i z)) (A.domain i))
  (hcoordinate : ∀ j z, z ∈ A.domain (chart j) → z ∉ compactSet j →
    cutoff j (A.projection (chart j) z) = 0)
  (hsupport : ∀ j, tsupport (cutoff j) ⊆ A.projection (chart j) '' compactSet j)
  (band : M → ℝ)
  (hband : ∀ i, ContDiffOn ℝ ∞ (fun z => band (A.projection i z)) (A.domain i))
  (hpartition : ∀ p, ∑ j, cutoff j p = band p)

include hpartition in
theorem reconstruct_localize (s : Core) :
    reconstruct Rq chart compactSet (fun j =>
      localize Rq (chart j) (compactSet j)
        (cutoff j) (hcutoff j) (hcoordinate j) (hsupport j) s) =
      P053E28.nativeScalar A F Rq.toNativeLinearTransport band hband s := by
  apply NativeCompactCore.ext
  intro i z
  simp only [reconstruct_readback,localize_readback,P053E28.nativeScalar_apply]
  rw [← Finset.sum_smul,hpartition]

end Finite
end P053.NativeLocalizedStage
end
