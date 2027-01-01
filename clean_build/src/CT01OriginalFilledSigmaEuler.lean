import CT01OriginalSigmaDegreeTwoBound
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceEuler
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031055 GP031058
open OriginalEulerCover
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Family.DoubleTwistSeifertGenusUpper
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

local notation "Q" => rationalCoefficient
local notation "Y" => OriginalSigma x d G
local notation "A" => ct01ActualRetained x d G
local notation "InC" => ct01ActualIncoming x d G
local notation "O" => ct01ActualOutgoing x d G
local notation "S" => ↥(A ∪ InC)
local notation "UU" => retainedSide x d G
local notation "VV" => incomingSide x d G
local notation "W" => ↥(UU ∩ VV)
local notation "J" => ↥((A ∪ InC) ∩ O)
local notation "T" => capAttachmentTimeOpen x d

private theorem first_filled_H1_zero : IsZero (HC S 1) := by
  let C := firstCover x d G
  letI := actual_incoming_disk_contractible
  letI : PathConnectedSpace VV := (firstIncomingHomeo x d G).symm.toHomotopyEquiv.pathConnectedSpace
  letI : PathConnectedSpace W := (firstAngular x d G).pathConnectedSpace
  have zV : IsZero (HC VV 1) :=
    ((firstIncomingHomeo x d G).toHomotopyEquiv.singularHomologyIso Q 1).isZero_iff.mpr
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace Q (TopCat.of physicalIncomingDisk) (by decide))
  let p : C(W,UU) := ContinuousMap.inclusion Set.inter_subset_left
  let q : C(W,VV) := ContinuousMap.inclusion Set.inter_subset_right
  letI : IsIso (hmap 1 p) := actual_incoming_overlap_to_retained_iso x d G 1
  letI : IsIso (hmap 0 q) := h0_map_connected_isIso q
  have ep : Epi (hmap 1 p) := inferInstance
  have mo : Mono (hmap 0 q) := inferInstance
  have mo' : Mono (mvF (X:=TopCat.of S) UU VV 0) :=
    mono_mvF_of_snd (X:=TopCat.of S) UU VV 0 mo
  exact mv_fill_disk_degree_one (X:=TopCat.of S) (U:=UU) (V:=VV) C.1 C.2.1 C.2.2 zV ep mo'

theorem first_filled_positive_homology_zero (n : ℕ) (hn : 0 < n) : IsZero (HC S n) := by
  by_cases h1 : n=1
  · subst n
    exact first_filled_H1_zero x d G
  by_cases h2 : n=2
  · subst n
    exact first_filled_H2_zero x d G
  let C := firstCover x d G
  letI := actual_incoming_disk_contractible
  have zV : IsZero (HC VV n) :=
    ((firstIncomingHomeo x d G).toHomotopyEquiv.singularHomologyIso Q n).isZero_iff.mpr
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace Q (TopCat.of physicalIncomingDisk) (by omega))
  have zU : IsZero (HC UU n) :=
    ((firstRetainedCircleEquiv x d G).singularHomologyIso Q n).isZero_iff.mpr
      (original_circle_above_one n (by omega))
  have zW : IsZero (HC W (n-1)) :=
    ((firstAngular x d G).singularHomologyIso Q (n-1)).isZero_iff.mp
      (original_circle_above_one (n-1) (by omega))
  exact mv_above_of_pieces_zero (X:=TopCat.of S) (U:=UU) (V:=VV) C.1 C.2.1 C.2.2
    n (n-1) (by omega) zU zV zW

theorem original_sigma_high_zero (n : ℕ) (hn : 3 ≤ n) : IsZero (HC Y n) := by
  let C := finalCover x d G
  refine mv_above_of_pieces_zero (X:=TopCat.of Y) (U:=A ∪ InC) (V:=O) C.1 C.2.1 C.2.2 n (n-1) (by omega)
    (first_filled_positive_homology_zero x d G n (by omega))
    (original_outgoing_positive_high_zero x d G n (by omega)) ?_
  exact ((finalAngular x d G).singularHomologyIso Q (n-1)).isZero_iff.mp
    (original_circle_above_one (n-1) (by omega))

theorem original_outgoing_actual_H1_finrank : Module.finrank ℚ (HC O 1) = 2 := by
  have genus : HasHomologicalGenus (sourceCapSurface x).core.carrier 1 := by
    unfold sourceCapSurface
    exact actualSurface_hasHomologicalGenus_one _ _
  exact ((actualOutgoingFullEquiv x d G).singularHomologyIso Q 1).toLinearEquiv.finrank_eq.trans
    (finrank_of_hasHomologicalGenus genus)

private theorem actual_retained_path_connected : PathConnectedSpace A :=
  (((firstRetainedCircleEquiv x d G).symm.trans
    (firstRetainedHomeo x d G).toHomotopyEquiv).trans
    (retainedInDivisor_open x d G).isEmbedding.toHomeomorph.toHomotopyEquiv).pathConnectedSpace

private theorem actual_incoming_path_connected : PathConnectedSpace InC := by
  letI := actual_incoming_disk_contractible
  exact (incomingDiskInDivisor_isOpenEmbedding x d G).isEmbedding.toHomeomorph.toHomotopyEquiv.pathConnectedSpace

private theorem pathConnected_union_for_cover {X : Type} [TopologicalSpace X]
    (U0 V0 : Set X) (hU : PathConnectedSpace U0) (hV : PathConnectedSpace V0)
    (p : X) (hu : p∈U0) (hv : p∈V0) :
    PathConnectedSpace (↥(U0 ∪ V0)) := by
  letI := hU
  letI := hV
  let w : ↥(U0 ∪ V0) := ⟨p,Or.inl hu⟩
  have j (a : ↥(U0 ∪ V0)) : Joined w a := by
    rcases a.property with au | av
    · have h := PathConnectedSpace.joined (⟨p,hu⟩ : U0) ⟨a.val,au⟩
      exact h.map (ContinuousMap.inclusion Set.subset_union_left : C(U0,↥(U0∪V0))).continuous
    · have h := PathConnectedSpace.joined (⟨p,hv⟩ : V0) ⟨a.val,av⟩
      exact h.map (ContinuousMap.inclusion Set.subset_union_right : C(V0,↥(U0∪V0))).continuous
  exact { nonempty := ⟨w⟩, joined := fun a b => (j a).symm.trans (j b) }

theorem original_sigma_actual_path_connected : PathConnectedSpace Y := by
  letI := actualGraphPathConnected
  let a := (actual_CT01_incoming_sigma_intersection x d G) (1,capTime x d)
  let b := (finalOverlapHomeo x d G) (1,capTime x d)
  have pa : PathConnectedSpace S := pathConnected_union_for_cover A InC
    (actual_retained_path_connected x d G) (actual_incoming_path_connected x d G)
    a.val a.property.2 a.property.1
  have ps : PathConnectedSpace (↥((A ∪ InC) ∪ O)) := pathConnected_union_for_cover (A∪InC) O
    pa (actualOutgoingGraphEquiv x d G).symm.pathConnectedSpace b.val b.property.1 b.property.2
  have eq := (finalCover x d G).2.2
  rw [eq] at ps
  letI : PathConnectedSpace (↥(univ : Set Y)) := ps
  exact { nonempty := ⟨b.val⟩,
          joined := fun a b' =>
      (PathConnectedSpace.joined (⟨a,Set.mem_univ a⟩ : ↥(univ : Set Y))
        ⟨b',Set.mem_univ b'⟩).map continuous_subtype_val }

theorem original_sigma_euler_low_three :
    (1:ℤ) - (Module.finrank ℚ (HC Y 1) : ℤ) + (Module.finrank ℚ (HC Y 2) : ℤ) = 0 := by
  let C := finalCover x d G
  letI : PathConnectedSpace J := (finalAngular x d G).pathConnectedSpace
  letI := actualGraphPathConnected
  letI : PathConnectedSpace O := (actualOutgoingGraphEquiv x d G).symm.pathConnectedSpace
  let q : C(J,O) := ContinuousMap.inclusion Set.inter_subset_right
  letI : IsIso (hmap 0 q) := h0_map_connected_isIso q
  have mo : Mono (hmap 0 q) := inferInstance
  have mo' : Mono (mvF (X:=TopCat.of Y) (A ∪ InC) O 0) :=
    mono_mvF_of_snd (X:=TopCat.of Y) (A ∪ InC) O 0 mo
  let f := mvF (X:=TopCat.of Y) (A ∪ InC) O 1
  let g := mvG (X:=TopCat.of Y) (A ∪ InC) O 1
  let δ := originalSigmaDegreeTwoConnecting x d G
  have e₁ := TopCat.mayerVietoris_exact₁ (X:=TopCat.of Y) (U:=A ∪ InC) (V:=O) Q C.1 C.2.1 C.2.2 2 1 rfl
  have e₂ := TopCat.mayerVietoris_exact₂ (X:=TopCat.of Y) (U:=A ∪ InC) (V:=O) Q C.1 C.2.1 C.2.2 1
  have w₁ : δ ≫ f = 0 := TopCat.mayerVietorisδ_toBiprod (X:=TopCat.of Y) (U:=A ∪ InC) (V:=O) Q C.1 C.2.1 C.2.2 2 1 rfl
  have w₂ : f ≫ g = 0 := SSet.mayerVietorisToBiprod_fromBiprod Q
    ((TopCat.commSq_ofHom_inter (X:=TopCat.of Y) (A ∪ InC) O).map TopCat.toSSet) 1
  have zS := first_filled_positive_homology_zero x d G 1 (by decide)
  let a : (HC S 1 ⊞ HC O 1) ≅ HC O 1 :=
    { hom := biprod.snd
      inv := biprod.inr
      hom_inv_id := by
        have h : (biprod.fst : (HC S 1 ⊞ HC O 1) ⟶ HC S 1) = 0 := zS.eq_of_tgt _ _
        have e : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr =
            𝟙 (HC S 1 ⊞ HC O 1) := biprod.total
        simpa [h] using e
      inv_hom_id := biprod.inr_snd }
  have rk := a.toLinearEquiv.finrank_eq.trans (original_outgoing_actual_H1_finrank x d G)
  exact actual_euler_of_rank_nullity δ f g w₁ w₂ e₁ e₂
    (originalSigmaDegreeTwoConnecting_mono x d G)
    (mv_g_epi_of_next_mono (X:=TopCat.of Y) (U:=A ∪ InC) (V:=O) C.1 C.2.1 C.2.2 1 0 rfl mo')
    (original_final_overlap_H1_finrank x d G) rk

/-- Same native finite-band correction: one vertex bowl, two genuine band edges. -/
def originalRetainedBandEuler : ℤ :=
  (Fintype.card (Vertex : Type) : ℤ) - (Fintype.card Edge : ℤ)

theorem originalRetainedBandEuler_eq : originalRetainedBandEuler = -1 := by
  have v : Fintype.card (Vertex : Type) = 1 := by decide
  have e : Fintype.card Edge = 2 := by decide
  norm_num [originalRetainedBandEuler,v,e]

def originalFilledEulerCutoff (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.range N, (-1 : ℤ)^k * (Module.finrank ℚ (HC Y k) : ℤ)

theorem originalFilledEulerFormula (N : ℕ) (hN : 3 ≤ N) :
    originalFilledEulerCutoff x d G N =
      TopologyData.surfaceEuler (d:=d.disk) + 1 + originalRetainedBandEuler := by
  letI := original_sigma_actual_path_connected x d G
  rw [original_contract_surfaceEuler_zero d.disk,originalRetainedBandEuler_eq]
  norm_num
  induction N, hN using Nat.le_induction with
  | base =>
    have e := original_sigma_euler_low_three x d G
    have h0 := h0_finrank_connected Y
    simpa [originalFilledEulerCutoff,Finset.sum_range_succ,h0,sub_eq_add_neg] using e
  | succ k hk ih =>
    letI := ModuleCat.subsingleton_of_isZero (original_sigma_high_zero x d G k (by omega))
    have z : Module.finrank ℚ (HC Y k) = 0 := Module.finrank_zero_of_subsingleton
    unfold originalFilledEulerCutoff at ih ⊢
    rw [Finset.sum_range_succ,z]
    simpa only [Nat.cast_zero,mul_zero,add_zero] using ih

theorem originalFilledEulerScalarIff (N : ℕ) (hN : 3 ≤ N) (c : ℤ) :
    originalFilledEulerCutoff x d G N = TopologyData.surfaceEuler (d:=d.disk) + 1 + c ↔
      c = originalRetainedBandEuler := by
  rw [originalFilledEulerFormula x d G N hN]
  omega

#print axioms first_filled_positive_homology_zero
#print axioms original_sigma_high_zero
#print axioms original_sigma_euler_low_three
#print axioms originalFilledEulerFormula
#print axioms originalFilledEulerScalarIff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
