import CutRows
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open Knot036.Chart
open GG29Construction

universe u v

open P053E28
variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {A : NativeAtlasData M} (L : NativeAtlasLaws A)
    {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F)
local notation "𝒞" => NativeCompactCore.Core A F R
local notation "φ" => compactAtlasChi A univ isCompact_univ
local notation "ix" => patch A

def portion (l : Label A) (s : 𝒞) : 𝒞 :=
  nativeScalarCore A F R (fun p => (φ) l p ^ 2)
    (fun i => (compactAtlasChi_smooth A univ isCompact_univ L.lift_complete l i).pow 2) s

theorem portion_read (l : Label A) (s : 𝒞) (i : A.Chart) (z : A.Model) :
    (portion L R l s).val i z = (φ) l (A.projection i z) ^ 2 • s.val i z := by
  exact nativeScalarCore_apply A F R _ _ s i z

theorem portion_sum (s : 𝒞) : ∑ l : Label A, portion L R l s = s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let ev : ↥(𝒞) →ₗ[ℝ] F i := {
    toFun := fun t => t.val i z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change ev (∑ l : Label A, portion L R l s) = ev s
  rw [map_sum]
  refine (Finset.sum_congr rfl (fun l _ => portion_read L R l s i z)).trans ?_
  rw [← Finset.sum_smul,compactAtlasChi_square_sum A univ isCompact_univ _ (mem_univ _),one_smul]
  rfl

theorem portion_off (l : Label A) (s : 𝒞) (i : A.Chart)
    (z : A.Model) (h : A.projection i z ∉ A.projection ((ix) l) '' tsupport (factor A l)) :
    (portion L R l s).val i z = 0 := by
  have hχ : (φ) l (A.projection i z) = 0 := by
    by_contra hn
    obtain ⟨y,hy,he⟩ := compactAtlasChi_support A univ isCompact_univ l (subset_tsupport _ hn)
    have hy' := (compactAtlasCutoffs A univ isCompact_univ l).inner.carrier_subset hy
    refine h ⟨y,subset_tsupport _ ?_,he⟩
    change factor A l y ≠ 0
    have hr : factor A l y = (φ) l (A.projection ((ix) l) y) :=
      compactAtlasNativeChi_readback A univ isCompact_univ l y hy'
    change A.projection ((ix) l) y = A.projection i z at he
    rw [hr,he]
    exact hn
  rw [portion_read,hχ,zero_pow (by decide : 2 ≠ 0),zero_smul]

theorem portion_support (l : Label A) (s : 𝒞) :
    tsupport ((portion L R l s).val ((ix) l)) ⊆ tsupport (factor A l) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  change (portion L R l s).val ((ix) l) z ≠ 0 at hz
  by_cases hu : z ∈ A.domain ((ix) l)
  · apply subset_tsupport
    intro hv
    have h0 : (φ) l (A.projection ((ix) l) z) = 0 :=
      (compactAtlasNativeChi_readback A univ isCompact_univ l z hu).symm.trans hv
    exact hz (by rw [portion_read,h0,zero_pow (by decide : 2 ≠ 0),zero_smul])
  · exact (hz ((portion L R l s).property.2.2.2 _ _ hu)).elim

#print axioms portion
#print axioms portion_read
#print axioms portion_sum
#print axioms portion_off
#print axioms portion_support
end Knot036.Coh
end
