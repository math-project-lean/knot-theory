import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualGermAtInfinity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualData
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open SC01 SC03 SC05 GC01
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel SourceCapBranchedCarrier
/-- For any open-subspace model M in a compact Hausdorff ambient, compact
sets away from F\\M and neighborhoods of F\\M define the same germs.
No smooth extension or restriction to a fixed collar level is involved. -/
private theorem germ_compact_ambient {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    (M : Set F) (P : M → Prop) :
    (∃ K : Set M, IsCompact K ∧ ∀ p ∉ K, P p) ↔
    ∃ U : Set F, IsOpen U ∧ Mᶜ ⊆ U ∧ ∀ p : M, p.val ∈ U → P p := by
  constructor
  · rintro ⟨K,hK,hP⟩
    let Z := (Subtype.val : M → F) '' K
    refine ⟨Zᶜ, (hK.image continuous_subtype_val).isClosed.isOpen_compl,?_,?_⟩
    · intro p hp; rintro ⟨q,_,rfl⟩; exact hp q.property
    · intro p hp; apply hP p; intro hmk; exact hp ⟨p,hmk,rfl⟩
  · rintro ⟨U,hU,hB,hP⟩
    let Z := Uᶜ
    have hsub : Z ⊆ M := by intro p hp; by_contra hm; exact hp (hB hm)
    let f : Z → M := fun p => ⟨p.val,hsub p.property⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    letI : CompactSpace Z := isCompact_iff_compactSpace.mp hU.isClosed_compl.isCompact
    refine ⟨Set.range f,isCompact_range hf,?_⟩
    intro p hp; apply hP
    by_contra hn
    exact hp ⟨⟨p.val,hn⟩,Subtype.ext rfl⟩
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => CapFilledCarrier x d n
local notation "M" => ActualCapInterior x d n hn
local notation "O" => OmegaO x d n hn
local notation "B" => actualBoundary x d n hn
theorem quotient_eq_iff_boundary_germ (k : ℕ) (a b : O k) :
    piR x d n hn k a = piR x d n hn k b ↔
      ∃ U : Set F, IsOpen U ∧ B ⊆ U ∧ ∀ p : M, p.val ∈ U → a.val p = b.val p := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  rw [actualQuotient_eq_iff_sameGerm]
  exact germ_compact_ambient (capInteriorOpen x d n hn : Set F) (fun p => a.val p = b.val p)
#print axioms quotient_eq_iff_boundary_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
