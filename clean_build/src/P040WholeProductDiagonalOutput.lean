import P040GlobalPositiveProductFamily
import P040OriginalWholeProductClass
import DG07ActualNormalizedReceiver

universe uRaw36

/-! An independently selected actual whole-diagonal PD05 family, whose
restrictions can be compared with every compact supported family. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 P040DG03 P040DG06 P040DG06Glue PD05 PD06
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => doubleTop x d n hn
local notation "T" => originalTube x d n hn raw
local instance : T2Space Y := GC01.actualAuxiliaryDouble_hausdorff x d n hn

def wholeProductTubeClass : (relQ (tubeDiagonalPair T)).homology 8 :=
  (tubeToDiagonalIso x d n hn T (originalTube_open x d n hn raw)
    (originalTube_diagonal_subset x d n hn raw)).inv.hom
      ((absoluteRestriction (Y × Y) 8 (originalDiagonal x d n hn)).hom
        (originalWholeProductClass x d n hn raw))

theorem wholeProductTubeClass_ambient :
    (TopPair.singularHomologyMap (tubeToDiagonalPair x d n hn T) coeff 8).hom
      (wholeProductTubeClass x d n hn raw) =
        (absoluteRestriction (Y × Y) 8 (originalDiagonal x d n hn)).hom
          (originalWholeProductClass x d n hn raw) :=
  ConcreteCategory.congr_hom
    (tubeToDiagonalIso x d n hn T (originalTube_open x d n hn raw)
      (originalTube_diagonal_subset x d n hn raw)).inv_hom_id _

theorem wholeProductTubeClass_positive :
    OriginalPositiveProductClass x d n hn T (wholeProductTubeClass x d n hn raw) := by
  refine ⟨fun p => ?_⟩
  rw [tubePointRestriction_factor]
  change supportRestriction 8 _
    ((TopPair.singularHomologyMap (tubeToDiagonalPair x d n hn T) coeff 8).hom
      (wholeProductTubeClass x d n hn raw)) = _
  rw [wholeProductTubeClass_ambient]
  change supportRestriction 8 _ (supportRestriction 8 _
    ((absoluteToUnivSupport (Y × Y) 8).hom.hom (originalWholeProductClass x d n hn raw))) = _
  rw [supportRestriction_comp]
  exact originalWholeProductClass_positive x d n hn raw (p,p)

def wholeProductCycle : (relQ (tubeDiagonalPair T)).cycles 8 :=
  Classical.choose (homologyCycle_exists (tubeDiagonalPair T) (wholeProductTubeClass x d n hn raw))

theorem wholeProductCycle_class :
    ((relQ (tubeDiagonalPair T)).homologyπ 8).hom (wholeProductCycle x d n hn raw) =
      wholeProductTubeClass x d n hn raw :=
  Classical.choose_spec (homologyCycle_exists (tubeDiagonalPair T) (wholeProductTubeClass x d n hn raw))

def wholeProductRepresentative : (awQChains (TopCat.of T)).X 8 :=
  Classical.choose (absoluteRepresentative_exists (tubeDiagonalPair T) (wholeProductCycle x d n hn raw))

theorem wholeProductRepresentative_readback :
    (pairπ (tubeDiagonalPair T) 8).hom (wholeProductRepresentative x d n hn raw) =
      ((relQ (tubeDiagonalPair T)).iCycles 8).hom (wholeProductCycle x d n hn raw) :=
  Classical.choose_spec (absoluteRepresentative_exists (tubeDiagonalPair T) (wholeProductCycle x d n hn raw))

local notation "τ" => originalTubeThomCochain x d n hn raw
local notation "hτ" => originalTubeThomCochain_closed x d n hn raw
local notation "z" => wholeProductCycle x d n hn raw
local notation "c" => wholeProductRepresentative x d n hn raw
local notation "read" => wholeProductRepresentative_readback x d n hn raw

theorem wholeProductCycle_positive :
    OriginalPositiveProductClass x d n hn T (((relQ (tubeDiagonalPair T)).homologyπ 8).hom z) := by
  rw [wholeProductCycle_class]
  exact wholeProductTubeClass_positive x d n hn raw

theorem wholeProductCap_closed :
    ((awQChains (TopCat.of T)).d 4 3).hom (tubeThomCap T τ c) = 0 :=
  originalTubeThomCap_closed T τ hτ z c read

theorem wholeProductProjection_normalization :
    Absolute.relCy4 Y (((qPush (tubeFirst T)).f 4).hom (tubeThomCap T τ c))
      (projectedCycle_closed (tubeFirst T) _ (wholeProductCap_closed x d n hn raw)) =
        PD11.originalDoubleFundamentalClass x d n hn := by
  have h := originalProjectionNormalization_of_positive x d n hn raw z c read
    (wholeProductCycle_positive x d n hn raw)
  unfold projectedRelativeCapClass relativeCapCycle at h
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk] at h
  exact h

def wholeDiagonalCapOutput : OriginalDG06DiagonalOutput x d n hn where
  tube := T
  tube_open := originalTube_open x d n hn raw
  diagonal_mem := originalTube_diagonal x d n hn raw
  normal_path := originalTubeProjectionHomotopy x d n hn raw
  thom := τ
  thom_closed := hτ
  product_support_cycle := z
  product_representative := c
  product_readback := read
  cap_closed := wholeProductCap_closed x d n hn raw
  projection_normalization := wholeProductProjection_normalization x d n hn raw
  radial_support := originalTube_compact_support x d n hn raw

def wholeNormalizedDG06Output : OriginalNormalizedDG06Output x d n hn where
  core := wholeDiagonalCapOutput x d n hn raw
  thom_normalization := originalDG03ThomNormalization x d n hn raw
  product_normalization := wholeProductCycle_positive x d n hn raw

theorem wholeNormalizedDG06Output_ambient :
    (TopPair.singularHomologyMap (tubeToDiagonalPair x d n hn T) coeff 8).hom
      (((relQ (tubeDiagonalPair T)).homologyπ 8).hom
        (wholeNormalizedDG06Output x d n hn raw).core.product_support_cycle) =
      (absoluteRestriction (Y × Y) 8 (originalDiagonal x d n hn)).hom
        (originalWholeProductClass x d n hn raw) := by
  change (TopPair.singularHomologyMap _ coeff 8).hom
    (((relQ (tubeDiagonalPair T)).homologyπ 8).hom z) = _
  rw [wholeProductCycle_class]
  exact wholeProductTubeClass_ambient x d n hn raw

theorem wholeP035_call (A B : OriginalH2 x d n hn) :
    ActualDG07SC24Result x d n hn (wholeNormalizedDG06Output x d n hn raw) A B :=
  actualSC24_DG07_receiver x d n hn raw (wholeNormalizedDG06Output x d n hn raw) A B

#print axioms wholeProductTubeClass_positive
#print axioms wholeNormalizedDG06Output
#print axioms wholeNormalizedDG06Output_ambient
#print axioms wholeP035_call
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
