import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD03

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009SupportedPacket
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023

variable {Y : Type} [TopologicalSpace Y]

/-- This is the original AD03 constructor on the same literal supported species. -/
theorem supportedSmallPacket (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) (B : Set Y) :
    SmallApproximationPacket (supported K B) (supported_affine_closed K hK B)
      (subdivisionPacket (supported K B) (supported_affine_closed K hK B)) :=
  smallApproximationPacket _ _ _

theorem affineClosed_iSup {J : Type} (K : J → (Singular (Y:=Y)).Subcomplex)
    (hK : ∀ j, AffineClosed (K j)) : AffineClosed (⨆ j, K j) := by
  intro m k s hs v
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hs ⊢
  obtain ⟨j, hj⟩ := hs
  exact ⟨j, hK j s hj v⟩

/-- The support family is a union of allowed simplex subsets. No simplex crossing
    several supports is added by taking their union in the underlying space. -/
def supportFamilySpecies (K : (Singular (Y:=Y)).Subcomplex)
    {J : Type} (t : Finset J) (B : J → Set Y) : (Singular (Y:=Y)).Subcomplex :=
  ⨆ j : {j // j ∈ t}, supported K (B j.val)

theorem supportFamilySpecies_le (K : (Singular (Y:=Y)).Subcomplex)
    {J : Type} (t : Finset J) (B : J → Set Y) :
    supportFamilySpecies K t B ≤ K :=
  iSup_le (fun _ => inf_le_left)

theorem supportFamilySpecies_member (K : (Singular (Y:=Y)).Subcomplex)
    {J : Type} (t : Finset J) (B : J → Set Y) (q : ℕ)
    (s : (Singular (Y:=Y)).obj (Opposite.op ⦋q⦌)) :
    s ∈ (supportFamilySpecies K t B).obj (Opposite.op ⦋q⦌) ↔
      ∃ j ∈ t, s ∈ (supported K (B j)).obj (Opposite.op ⦋q⦌) := by
  simp only [supportFamilySpecies, Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨j, hj⟩, hs⟩
    exact ⟨j, hj, hs⟩
  · rintro ⟨j, hj, hs⟩
    exact ⟨⟨j, hj⟩, hs⟩

theorem supportFamily_affineClosed (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) {J : Type} (t : Finset J) (B : J → Set Y) :
    AffineClosed (supportFamilySpecies K t B) :=
  affineClosed_iSup _ (fun j => supported_affine_closed K hK (B j.val))

theorem supportFamilySmallPacket (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) {J : Type} (t : Finset J) (B : J → Set Y) :
    SmallApproximationPacket (supportFamilySpecies K t B)
      (supportFamily_affineClosed K hK t B)
      (subdivisionPacket (supportFamilySpecies K t B) (supportFamily_affineClosed K hK t B)) :=
  smallApproximationPacket _ _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009SupportedPacket
