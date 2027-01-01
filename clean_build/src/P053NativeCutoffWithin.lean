import CutoffsNested

/-! Construct the original finite-deck cutoffs inside a prescribed invariant
open subset of the SAME native chart. Used to preserve the original enlarged
guard in internal finite refinements. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 150000
open Set Function Filter
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.NativeCutoffWithin
open P038.Cutoffs
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (i : A.Chart)

theorem saturation_subset_open {V K : Set A.Model} (hKV : K ⊆ V)
    (hV : ∀ g : ZMod (A.order i), ∀ z ∈ V, A.deck i g z ∈ V) :
    deckSaturation A i K ⊆ V := by
  rintro z hz
  obtain ⟨g,y,hy,rfl⟩ := mem_iUnion.mp hz
  exact hV g y (hKV hy)

theorem exists_cutoff (V : Set A.Model) (hV : IsOpen V) (hVU : V ⊆ A.domain i)
    (hInv : ∀ g : ZMod (A.order i), ∀ z ∈ V, A.deck i g z ∈ V)
    (K : Set A.Model) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ c : NativeCutoff A i K, c.carrier ⊆ V := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  let Ks := deckSaturation A i K
  have hKU := hKV.trans hVU
  have hKs : IsCompact Ks := deckSaturation_compact A i hK hKU
  have hKsV : Ks ⊆ V := saturation_subset_open A i hKV hInv
  obtain ⟨ε,hε,hQc,hQe,hce,heV,f,η,Nf,Nη,hf,hη,hfQ,hηQ,hr,hNf,hNη,hKf,hcNη,hf1,hη1⟩ :=
    originalBumpPair hV hKs hKsV
  let Qc := NativeMollifiers.inflatedSupport A.dimension Ks ε
  have hQcV : Qc ⊆ V := hce.trans heV
  have hQcU := hQcV.trans hVU
  let χ := compactDeckAverage A i f
  let C := deckSaturation A i Qc
  let N := invariantNeighborhood A i Nf
  have hCN : tsupport χ ⊆ C := compactDeckAverage_support A i hQc hfQ hQcU
  have hN1 : ∀ z ∈ N, χ z = 1 := fun z hz => compactDeckAverage_one A i hf1 hz
  refine ⟨{
    value := χ
    carrier := C
    plateau := N
    compact_carrier := deckSaturation_compact A i hQc hQcU
    carrier_subset := deckSaturation_subset A i hQcU
    open_plateau := invariantNeighborhood_open A i hNf
    contains := subset_invariantNeighborhood A i hKU hKf
    plateau_subset := ?_
    smooth := compactDeckAverage_smooth A i hQc hQcU hf hfQ
    support_subset := hCN
    range := compactDeckAverage_range A i (fun z => ⟨(hr z).1,(hr z).2.1⟩)
    one := hN1
    invariant := fun g z hz => compactDeckAverage_invariant A i g hz },
    saturation_subset_open A i hQcV hInv⟩
  intro z hz
  apply hCN
  apply subset_tsupport χ
  change χ z ≠ 0
  rw [hN1 z hz]
  exact one_ne_zero

def cutoff (V : Set A.Model) (hV : IsOpen V) (hVU : V ⊆ A.domain i)
    (hInv : ∀ g : ZMod (A.order i), ∀ z ∈ V, A.deck i g z ∈ V)
    (K : Set A.Model) (hK : IsCompact K) (hKV : K ⊆ V) : NativeCutoff A i K :=
  (exists_cutoff A i V hV hVU hInv K hK hKV).choose

theorem cutoff_carrier (V : Set A.Model) (hV : IsOpen V) (hVU : V ⊆ A.domain i)
    (hInv : ∀ g : ZMod (A.order i), ∀ z ∈ V, A.deck i g z ∈ V)
    (K : Set A.Model) (hK : IsCompact K) (hKV : K ⊆ V) :
    (cutoff A i V hV hVU hInv K hK hKV).carrier ⊆ V :=
  (exists_cutoff A i V hV hVU hInv K hK hKV).choose_spec

#print axioms exists_cutoff
#print axioms cutoff_carrier
end P053.NativeCutoffWithin
