import CT01OriginalSigmaEulerMVTopology
import CT01OriginalSigmaEulerTrim
import CT01OriginalEulerGraphRanks
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalIntegralDegreeTwo
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031055 GP031058
open OriginalEulerCover
open OriginalEulerRanks (circle_split_into_actual_two_band_graph actualTrimHomotopyEquiv)
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261109.SourceGraphHigherHomology
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open KnotHolonomy.Topology.FiniteMultigraphTreeCover
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

local notation "ZZ" => integralSingularCoefficients
abbrev HFunZ (n : ℕ) := (singularHomologyFunctor (ModuleCat ℤ) n).obj ZZ
abbrev HCZ (X : Type) [TopologicalSpace X] (n : ℕ) := (HFunZ n).obj (TopCat.of X)
abbrev hmapZ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X,Y)) :=
  (HFunZ n).map (TopCat.ofHom f)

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

theorem actual_incoming_overlap_to_retained_Z_iso (n : ℕ) :
    IsIso (hmapZ n (ContinuousMap.inclusion (Set.inter_subset_left (t:=VV) (s:=UU)))) := by
  let p : C(W,UU) := ContinuousMap.inclusion Set.inter_subset_left
  let e := firstAngular x d G
  let f := firstRetainedCircleEquiv x d G
  have h : f.toFun.comp (p.comp e.toFun) = ContinuousMap.id Circle :=
    ContinuousMap.ext (first_retained_angle_comp x d G)
  have hh : (TopCat.ofHom e.toFun ≫ TopCat.ofHom p) ≫ TopCat.ofHom f.toFun =
      𝟙 (TopCat.of Circle) := congrArg TopCat.ofHom h
  letI : IsIso (hmapZ n e.toFun) := by
    change IsIso (((singularHomologyFunctor (ModuleCat ℤ) n).obj ZZ).map (TopCat.ofHom e.toFun))
    rw [←e.singularHomologyIso_hom ZZ n]
    infer_instance
  letI : IsIso (hmapZ n f.toFun) := by
    change IsIso (((singularHomologyFunctor (ModuleCat ℤ) n).obj ZZ).map (TopCat.ofHom f.toFun))
    rw [←f.singularHomologyIso_hom ZZ n]
    infer_instance
  have eq : (hmapZ n e.toFun ≫ hmapZ n p) ≫ hmapZ n f.toFun = 𝟙 _ := by
    rw [←(HFunZ n).map_comp,←(HFunZ n).map_comp,hh,(HFunZ n).map_id]
  letI : IsIso ((hmapZ n e.toFun ≫ hmapZ n p) ≫ hmapZ n f.toFun) := by
    rw [eq]
    infer_instance
  letI : IsIso (hmapZ n e.toFun ≫ hmapZ n p) :=
    IsIso.of_isIso_comp_right (hmapZ n e.toFun ≫ hmapZ n p) (hmapZ n f.toFun)
  exact IsIso.of_isIso_comp_left (hmapZ n e.toFun) (hmapZ n p)

theorem actual_incoming_disk_contractible : ContractibleSpace (physicalIncomingDisk : Type) := by
  let E := EuclideanSpace ℝ (Fin 2)
  change ContractibleSpace (Metric.ball (0:E) 1)
  exact (convex_ball (0:E) 1).contractibleSpace ⟨0,Metric.mem_ball_self (by norm_num)⟩

/-- Integral graph H₂ on the true finite endpoint quotient, before transport
to the actual full and original open outgoing Seifert cap. -/
theorem actualGraphH2Z_isZero : IsZero (HCZ Graph 2) :=
  graph_homologyTwo_isZero ZZ source target bouquetTree PUnit.unit

/-- The literal circle is a split subspace of the first genuine edge;
higher vanishing is computed on the integral chain functor itself. -/
theorem actualCircleH2Z_isZero : IsZero (HCZ Circle 2) := by
  obtain ⟨i,p,e⟩ := circle_split_into_actual_two_band_graph
  let F := HFunZ 2
  have z := actualGraphH2Z_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 (F.obj (TopCat.of Circle)) = 0
  rw [← F.map_id,←show TopCat.ofHom i ≫ TopCat.ofHom p = 𝟙 _ from congrArg TopCat.ofHom e,
    F.map_comp,z.eq_of_tgt (F.map (TopCat.ofHom i)) 0,zero_comp]

theorem first_filled_H2Z_zero : IsZero (HCZ S 2) := by
  let C := firstCover x d G
  letI := actual_incoming_disk_contractible
  have zV : IsZero (HCZ VV 2) :=
    ((firstIncomingHomeo x d G).toHomotopyEquiv.singularHomologyIso ZZ 2).isZero_iff.mpr
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ZZ (TopCat.of physicalIncomingDisk) (by decide))
  have zU : IsZero (HCZ UU 2) :=
    ((firstRetainedCircleEquiv x d G).singularHomologyIso ZZ 2).isZero_iff.mpr
      actualCircleH2Z_isZero
  letI := actual_incoming_overlap_to_retained_Z_iso x d G 1
  let i := TopCat.toSSet.map (TopCat.ofHom
    (ContinuousMap.inclusion (Set.inter_subset_left (t:=VV) (s:=UU))))
  let j := TopCat.toSSet.map (TopCat.ofHom
    (ContinuousMap.inclusion (Set.inter_subset_right (t:=VV) (s:=UU))))
  have hp : Mono (SSet.homologyMap i ZZ 1) := by
    change Mono (hmapZ 1 (ContinuousMap.inclusion (Set.inter_subset_left (t:=VV) (s:=UU))))
    infer_instance
  letI := hp
  letI : Mono (SSet.mayerVietorisToBiprod ZZ i j 1) :=
    mono_of_mono_fac (SSet.mayerVietorisToBiprod_fst ZZ i j 1)
  have zero : TopCat.mayerVietorisδ (X:=TopCat.of S) (U:=UU) (V:=VV) ZZ C.1 C.2.1 C.2.2 2 1 rfl = 0 := by
    apply (cancel_mono (SSet.mayerVietorisToBiprod ZZ i j 1)).mp
    simpa only [zero_comp] using
      TopCat.mayerVietorisδ_toBiprod (X:=TopCat.of S) (U:=UU) (V:=VV) ZZ C.1 C.2.1 C.2.2 2 1 rfl
  apply (TopCat.mayerVietoris_exact₃ (X:=TopCat.of S) (U:=UU) (V:=VV) ZZ C.1 C.2.1 C.2.2 2 1 rfl).isZero_X₂
  · apply biprod.hom_ext'
    · exact zU.eq_of_src _ _
    · exact zV.eq_of_src _ _
  · exact zero

theorem original_outgoing_H2Z_isZero : IsZero (HCZ O 2) :=
  ((actualOutgoingGraphEquiv x d G).singularHomologyIso ZZ 2).isZero_iff.mpr
    actualGraphH2Z_isZero

def originalSigmaDegreeTwoConnectingZ : HCZ Y 2 ⟶ HCZ J 1 :=
  let C := finalCover x d G
  TopCat.mayerVietorisδ (X:=TopCat.of Y) (U:=A ∪ InC) (V:=O) ZZ C.1 C.2.1 C.2.2 2 1 rfl

theorem originalSigmaDegreeTwoConnectingZ_mono : Mono (originalSigmaDegreeTwoConnectingZ x d G) := by
  let C := finalCover x d G
  have s := first_filled_H2Z_zero x d G
  have o := original_outgoing_H2Z_isZero x d G
  apply (TopCat.mayerVietoris_exact₃ (X:=TopCat.of Y) (U:=A ∪ InC) (V:=O) ZZ C.1 C.2.1 C.2.2 2 1 rfl).mono_g
  apply biprod.hom_ext'
  · exact s.eq_of_src _ _
  · exact o.eq_of_src _ _

/-- Literal integral H₂ of the same OriginalSigma injects into ℤ. This uses
the genuine integral MV connecting map and the actual positive Circle H₁
coordinates, with no deduction from the rational Betti numbers. -/
def originalSigmaH2IntoZ : integralSingularHomology 2 Y →ₗ[ℤ] ℤ :=
  ((((finalAngular x d G).singularHomologyIso ZZ 1).toLinearEquiv.symm.trans
    circleH1CoordinatesZ).toLinearMap).comp (originalSigmaDegreeTwoConnectingZ x d G).hom

theorem originalSigmaH2IntoZ_injective : Injective (originalSigmaH2IntoZ x d G) :=
  ((((finalAngular x d G).singularHomologyIso ZZ 1).toLinearEquiv.symm.trans
    circleH1CoordinatesZ).injective).comp
      ((ModuleCat.mono_iff_injective _).mp (originalSigmaDegreeTwoConnectingZ_mono x d G))

/-- A nonzero actual integer coordinate dominates any integral subgroup of ℤ:
cross multiplication avoids dividing, passing to ℚ, or assuming finite rank. -/
theorem originalSigmaH2NonzeroIntMap_injective
    (L : integralSingularHomology 2 Y →ₗ[ℤ] ℤ)
    (z : integralSingularHomology 2 Y) (hz : L z ≠ 0) : Injective L := by
  let P := originalSigmaH2IntoZ x d G
  have hi := originalSigmaH2IntoZ_injective x d G
  apply (LinearMap.ker_eq_bot.mp _)
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  have pz (r : ℤ) (w : integralSingularHomology 2 Y) : P (r • w) = r • P w :=
    map_zsmul P.toAddMonoidHom r w
  have lz (r : ℤ) (w : integralSingularHomology 2 Y) : L (r • w) = r • L w :=
    map_zsmul L.toAddMonoidHom r w
  have eq : P z • a = P a • z := by
    apply hi
    change P (P z • a) = P (P a • z)
    rw [pz,pz]
    exact mul_comm _ _
  have h := congrArg L eq
  rw [lz,lz,ha,smul_zero] at h
  have k : P a = 0 := (smul_eq_zero.mp h.symm).resolve_right hz
  exact hi (k.trans (map_zero P).symm)

/-- A verified +1 on the actual restriction coordinate supplies an integral
linear equivalence, not merely a rational one or an upper rank bound. -/
def originalSigmaH2NormalizedBy
    (L : integralSingularHomology 2 Y →ₗ[ℤ] ℤ)
    (z : integralSingularHomology 2 Y) (hz : L z = 1) :
    integralSingularHomology 2 Y ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective L ⟨originalSigmaH2NonzeroIntMap_injective x d G L z (by rw [hz]; decide),
    fun q => ⟨q • z,by
      have e : L (q • z) = q • L z := map_zsmul L.toAddMonoidHom q z
      rw [e,hz]
      exact mul_one q⟩⟩

#print axioms actualGraphH2Z_isZero
#print axioms actualCircleH2Z_isZero
#print axioms first_filled_H2Z_zero
#print axioms originalSigmaDegreeTwoConnectingZ_mono
#print axioms originalSigmaH2IntoZ_injective
#print axioms originalSigmaH2NonzeroIntMap_injective
#print axioms originalSigmaH2NormalizedBy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalIntegralDegreeTwo
