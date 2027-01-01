import GP031061WeightedParameterFormSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Manifold ContDiff Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold I4 ∞ X]
structure RealizedPatch (X : Type*) [TopologicalSpace X] [ChartedSpace V X]
    (R : X → (Fin 2 → V) → Prop) where
  U : TopologicalSpace.Opens X
  form : X→TopForm
  ray : ∀q∈U,∀w,0<form q w ↔ R q w
  weighted : ∀ (ψ : X→ℝ),ContMDiff I4 𝓘(ℝ,ℝ) ∞ ψ → tsupport ψ ⊆ U →
    ∀a : X, let e := extChartAt I4 a
      ContDiffOn ℝ ∞ (fun z=>ψ (e.symm z)*form (e.symm z) (chartFrame a z)) e.target
def realizedByMap {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I4 ∞ M] [T2Space M]
    {R : X→(Fin 2→V)→Prop} (U : TopologicalSpace.Opens X) (O : SmoothOrientation (n:=2) M)
    (f : X→M) (hf : ContMDiffOn I4 I4 ∞ f U)
    (h : ∀q∈U,∀ w,0<localOrientationForm O f q w ↔ R q w) : RealizedPatch X R :=
  ⟨U,localOrientationForm O f,h,weightedLocalOrientation_chartSmooth O f U U.isOpen hf⟩

theorem compactRealization [T2Space X] [SigmaCompactSpace X] [CompactSpace X]
    (R : X→(Fin 2→V)→Prop) (pos : ∀q,∃w,R q w)
    (patches : ∀q : X,∃ C : RealizedPatch X R,q∈C.U) :
    ∃O : SmoothOrientation (n:=2) X, ∀q w,0<O.topForm q w ↔ R q w := by
  classical
  choose C hC using patches
  have cover : (univ : Set X) ⊆ ⋃q : X,((C q).U : Set X) := fun q _=>mem_iUnion.mpr ⟨q,hC q⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun i=>(C i).U.isOpen) cover
  have finitecover : (univ : Set X) ⊆ ⋃i : t,((C i.val).U : Set X) := by
    intro a ha; obtain ⟨q,hq⟩ := mem_iUnion.mp (ht ha); obtain ⟨hq,h⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,h⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I4 isClosed_univ
    (fun i : t=>((C i.val).U : Set X)) (fun i=>(C i.val).U.isOpen) finitecover
  have hA (i : t) (q : X) (hi : w i q ≠ 0) := (C i.val).ray q (hw i (subset_tsupport _ hi))
  let O := smoothOrientationByPartition w (fun i=>(C i.val).form) R hA pos (fun i=>(C i.val).weighted (w i) (w i).contMDiff (hw i))
  exact ⟨O,partitionTopForm_positive w (fun i=>(C i.val).form) R hA⟩
#print axioms compactRealization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
