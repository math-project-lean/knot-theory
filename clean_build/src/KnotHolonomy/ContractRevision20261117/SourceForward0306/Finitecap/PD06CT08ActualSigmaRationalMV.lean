import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01ActualIntegralCoverReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TauCeti
open scoped Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001
open DG08.CurrentMVShortExact DG01
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

local notation "Y" => TopCat.of (OriginalSigma x d G)
local notation "A" => ct01ActualRetained x d G
local notation "B" => (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G)
local notation "N" => ![A,B]
local notation "Q" => coeff
abbrev ct08QChain (X : Type) [TopologicalSpace X] :
    ChainComplex (ModuleCat ℚ) ℕ :=
  ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj Q).obj (TopCat.toSSet.obj (TopCat.of X))

/-- Signed native original-cover small chains with the EXACT coefficient
DG01 uses, not a separate rational carrier. -/
abbrev ct08ActualSigmaRationalMV :=
  signedPushoutComplex (currentSmallCoverChainPushout (X:=Y) A B).toCommSq

theorem ct08ActualSigmaRationalShortExact : (ct08ActualSigmaRationalMV x d G).ShortExact :=
  currentSmallCoverChainShortExact (X:=Y) A B

private theorem ct08SigmaRationalOpen : ∀ j : Fin 2, IsOpen (N j) := by
  intro j; fin_cases j
  · exact (ct01_actual_sigma_open_cover x d G).1
  · exact (ct01_actual_sigma_open_cover x d G).2.1.union (ct01_actual_sigma_open_cover x d G).2.2.1

private theorem ct08SigmaRationalUnion : (⋃ j : Fin 2,N j) = (univ : Set (OriginalSigma x d G)) := by
  apply eq_univ_of_forall
  intro p
  have h : p ∈ A ∪ B := by rw [(ct01_actual_sigma_open_cover x d G).2.2.2.2]; trivial
  rcases h with h|h
  · exact mem_iUnion.mpr ⟨0,h⟩
  · exact mem_iUnion.mpr ⟨1,h⟩

def ct08SigmaRationalSmallComparison (j : ℕ) :
    (ct08ActualSigmaRationalMV x d G).X₃.homology j ≅ (ct08QChain (OriginalSigma x d G)).homology j :=
  smallSingularHomologyIso (X:=Y) Q N (ct08SigmaRationalOpen x d G) (ct08SigmaRationalUnion x d G) j

def ct08SigmaActualRationalConnecting :
    (ct08QChain (OriginalSigma x d G)).homology 2 ⟶ (ct08ActualSigmaRationalMV x d G).X₁.homology 1 :=
  (ct08SigmaRationalSmallComparison x d G 2).inv ≫
    (ct08ActualSigmaRationalShortExact x d G).δ 2 1 rfl

theorem ct08SigmaActualRationalConnecting_mono
    (h : IsZero ((ct08ActualSigmaRationalMV x d G).X₂.homology 2)) :
    Mono (ct08SigmaActualRationalConnecting x d G) := by
  let S := ct08ActualSigmaRationalShortExact x d G
  letI : Mono (S.δ 2 1 rfl) := (S.homology_exact₃ 2 1 rfl).mono_g (h.eq_of_src _ _)
  unfold ct08SigmaActualRationalConnecting
  infer_instance

theorem ct08SigmaActualRationalConnecting_signed_zero :
    ct08SigmaActualRationalConnecting x d G ≫
      HomologicalComplex.homologyMap (ct08ActualSigmaRationalMV x d G).f 1 = 0 := by
  unfold ct08SigmaActualRationalConnecting
  rw [Category.assoc,(ct08ActualSigmaRationalShortExact x d G).δ_comp 2 1 rfl,comp_zero]

theorem ct08SigmaActualRationalConnecting_nonzero_value
    (h : IsZero ((ct08ActualSigmaRationalMV x d G).X₂.homology 2))
    (a : (ct08QChain (OriginalSigma x d G)).homology 2) (ha : a ≠ 0) :
    (ct08SigmaActualRationalConnecting x d G).hom a ≠ 0 := by
  intro z
  have inj := (ModuleCat.mono_iff_injective (ct08SigmaActualRationalConnecting x d G)).mp
    (ct08SigmaActualRationalConnecting_mono x d G h)
  exact ha (inj (z.trans (map_zero _).symm))

#print axioms ct08ActualSigmaRationalShortExact
#print axioms ct08SigmaActualRationalConnecting_mono
#print axioms ct08SigmaActualRationalConnecting_signed_zero
#print axioms ct08SigmaActualRationalConnecting_nonzero_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
