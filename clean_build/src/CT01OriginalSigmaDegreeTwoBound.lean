import CT01OriginalSigmaEulerMVTopology
import CT01OriginalSigmaEulerTrim
import CT01OriginalEulerGraphRanks
import CT01SigmaEulerMVLinear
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
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031055 GP031058
open OriginalEulerCover
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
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

def firstAngular : ContinuousMap.HomotopyEquiv Circle W :=
  angularHomotopyEquiv (convex_Ioo (𝕜 := ℝ) 0 _) (firstOverlapHomeo x d G) (capTime x d)

def finalAngular : ContinuousMap.HomotopyEquiv Circle J :=
  angularHomotopyEquiv (convex_Ioo (𝕜 := ℝ) 0 _) (finalOverlapHomeo x d G) (capTime x d)

def actualOutgoingFullEquiv :
    ContinuousMap.HomotopyEquiv O ((sourceCapSurface x).core.carrier) :=
  (finalOutgoingTrimHomeo x d G).toHomotopyEquiv.trans (actualTrimHomotopyEquiv x d)

def actualOutgoingGraphEquiv : ContinuousMap.HomotopyEquiv O Graph :=
  (actualOutgoingFullEquiv x d G).trans
    (surfaceGraphEquiv x.m (lt_of_lt_of_le (by decide : (0:ℕ)<2) x.hm))

theorem actual_incoming_overlap_to_retained_iso (n : ℕ) :
    IsIso (hmap n (ContinuousMap.inclusion (Set.inter_subset_left (t:=VV) (s:=UU)))) := by
  let p : C(W,UU) := ContinuousMap.inclusion Set.inter_subset_left
  let e := firstAngular x d G
  let f := firstRetainedCircleEquiv x d G
  have h : f.toFun.comp (p.comp e.toFun) = ContinuousMap.id Circle :=
    ContinuousMap.ext (first_retained_angle_comp x d G)
  have hh : (TopCat.ofHom e.toFun ≫ TopCat.ofHom p) ≫ TopCat.ofHom f.toFun =
      𝟙 (TopCat.of Circle) := congrArg TopCat.ofHom h
  letI : IsIso (hmap n e.toFun) := by
    change IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj Q).map (TopCat.ofHom e.toFun))
    rw [←e.singularHomologyIso_hom Q n]
    infer_instance
  letI : IsIso (hmap n f.toFun) := by
    change IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj Q).map (TopCat.ofHom f.toFun))
    rw [←f.singularHomologyIso_hom Q n]
    infer_instance
  have eq : (hmap n e.toFun ≫ hmap n p) ≫ hmap n f.toFun = 𝟙 _ := by
    rw [←(HFun n).map_comp,←(HFun n).map_comp,hh,(HFun n).map_id]
  letI : IsIso ((hmap n e.toFun ≫ hmap n p) ≫ hmap n f.toFun) := by
    rw [eq]
    infer_instance
  letI : IsIso (hmap n e.toFun ≫ hmap n p) :=
    IsIso.of_isIso_comp_right (hmap n e.toFun ≫ hmap n p) (hmap n f.toFun)
  exact IsIso.of_isIso_comp_left (hmap n e.toFun) (hmap n p)

theorem actual_incoming_disk_contractible : ContractibleSpace (physicalIncomingDisk : Type) := by
  let E := EuclideanSpace ℝ (Fin 2)
  change ContractibleSpace (Metric.ball (0:E) 1)
  exact (convex_ball (0:E) 1).contractibleSpace ⟨0,Metric.mem_ball_self (by norm_num)⟩

theorem first_filled_H2_zero : IsZero (HC S 2) := by
  let C := firstCover x d G
  letI := actual_incoming_disk_contractible
  have zV : IsZero (HC VV 2) :=
    ((firstIncomingHomeo x d G).toHomotopyEquiv.singularHomologyIso Q 2).isZero_iff.mpr
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace Q (TopCat.of physicalIncomingDisk) (by decide))
  have zU : IsZero (HC UU 2) :=
    ((firstRetainedCircleEquiv x d G).singularHomologyIso Q 2).isZero_iff.mpr
      (original_circle_above_one 2 (by decide))
  letI := actual_incoming_overlap_to_retained_iso x d G 1
  have M : Mono (hmap 1 (ContinuousMap.inclusion (Set.inter_subset_left (t:=VV) (s:=UU)))) :=
    inferInstance
  exact mv_fill_disk_degree_two (X:=TopCat.of S) (U:=UU) (V:=VV) C.1 C.2.1 C.2.2 zU zV M

theorem original_outgoing_positive_high_zero (n : ℕ) (hn : 2 ≤ n) : IsZero (HC O n) :=
  ((actualOutgoingGraphEquiv x d G).singularHomologyIso Q n).isZero_iff.mpr
    (actual_two_band_graph_above_one n hn)

def originalSigmaDegreeTwoConnecting : HC Y 2 ⟶ HC J 1 :=
  let C := finalCover x d G
  mvD C.1 C.2.1 C.2.2 2 1 rfl

theorem originalSigmaDegreeTwoConnecting_mono :
    Mono (originalSigmaDegreeTwoConnecting x d G) := by
  let C := finalCover x d G
  exact mv_δ_mono_of_pieces_zero C.1 C.2.1 C.2.2 2 1 rfl
    (first_filled_H2_zero x d G)
    (original_outgoing_positive_high_zero x d G 2 (by decide))

theorem original_final_overlap_H1_finrank : Module.finrank ℚ (HC J 1) = 1 :=
  (((finalAngular x d G).singularHomologyIso Q 1).toLinearEquiv.symm.trans
    originalCircleRationalH1).finrank_eq.trans (by simp)

/-- The canonical exact Mayer–Vietoris connecting map, normalized by the
actual outgoing collar angle, linearly embeds H₂ of original Σ into ℚ. -/
def originalSigmaH2IntoQ : HC Y 2 →ₗ[ℚ] ℚ :=
  ((((finalAngular x d G).singularHomologyIso Q 1).toLinearEquiv.symm.trans
    originalCircleRationalH1).toLinearMap).comp (originalSigmaDegreeTwoConnecting x d G).hom

theorem originalSigmaH2IntoQ_injective :
    Injective (originalSigmaH2IntoQ x d G) :=
  ((((finalAngular x d G).singularHomologyIso Q 1).toLinearEquiv.symm.trans
    originalCircleRationalH1).injective).comp
      ((ModuleCat.mono_iff_injective _).mp (originalSigmaDegreeTwoConnecting_mono x d G))

theorem original_sigma_actual_H2_finrank_le_one : Module.finrank ℚ (HC Y 2) ≤ 1 :=
  finite_rank_upper_of_mono (originalSigmaDegreeTwoConnecting x d G)
    (originalSigmaDegreeTwoConnecting_mono x d G) (original_final_overlap_H1_finrank x d G)


#print axioms first_filled_H2_zero
#print axioms originalSigmaDegreeTwoConnecting_mono
#print axioms originalSigmaH2IntoQ_injective
#print axioms original_sigma_actual_H2_finrank_le_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
