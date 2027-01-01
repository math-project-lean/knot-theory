import P040ProjectedCapPointReadback
import P040OriginalPointExt
import P040DG03OriginalThomNormalization

universe uRaw36

/-! The computed original tube Thom cap projects to the independently
fixed positive PD11 fundamental class of the same closed double. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 P040DG03 P040DG06Product P040DG06Glue
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : T2Space (doubleTop x d n hn) := GC01.actualAuxiliaryDouble_hausdorff x d n hn
local notation "Y" => doubleTop x d n hn
local notation "T" => originalTube x d n hn raw
local notation "τ" => originalTubeThomCochain x d n hn raw
local notation "hτ" => originalTubeThomCochain_closed x d n hn raw
local notation "z" => originalTubeProductCycle x d n hn raw
local notation "c" => originalTubeProductRepresentative x d n hn raw
local notation "read" => originalTubeProductRepresentative_readback x d n hn raw

def originalTubeBoxGeometry : NormalBoxGeometry Y (originalPositiveChart x d n hn) T :=
  positiveNormalBoxGeometry Y (originalPositiveChart x d n hn) (originalPositiveChart_mem x d n hn)
    T (originalTube_open x d n hn raw) (originalTube_diagonal x d n hn raw)

theorem originalProjectedCapClass_normalization :
    projectedRelativeCapClass Y τ hτ z c read = PD11.originalDoubleFundamentalClass x d n hn := by
  apply originalDouble_homology4_ext x d n hn
  intro p
  have h := projectedRelativeCap_point_readback Y (originalPositiveChart x d n hn)
    (originalPositiveChart_mem x d n hn) (originalTubeBoxGeometry x d n hn raw)
    τ hτ z c read (originalTube_open x d n hn raw) p (originalTube_diagonal x d n hn raw p)
    ((originalTubeProductCycle_positive x d n hn raw).original_mu8 p) (by
      let G := (originalTubeBoxGeometry x d n hn raw).normalFiberGeometry Y
        (originalPositiveChart x d n hn) (originalPositiveChart_mem x d n hn)
      exact (congrArg (TopPair.singularCohomologyMap (originalNormalFiberPair x d n hn G p) 4).hom
        (originalTubeThomCochain_class x d n hn raw)).trans
          (originalNormalFiber_class x d n hn raw G p))
  exact h.trans ((originalPositiveChart_same_fundamental x d n hn) ⟨p,mem_univ p⟩).symm

theorem originalProjectedCapClass_readback :
    projectedRelativeCapClass Y τ hτ z c read =
      Absolute.relCy4 Y
        (((qPush (tubeFirst T)).f 4).hom (tubeThomCap T τ c))
        (projectedCycle_closed (tubeFirst T) _ (originalTubeProductCap_closed x d n hn raw)) := by
  unfold projectedRelativeCapClass relativeCapCycle
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  rfl

/-- Exactly the original receiving contract's projection field. -/
theorem originalTubeProjection_normalization :
    Absolute.relCy4 Y
      (((qPush (tubeFirst T)).f 4).hom (tubeThomCap T τ c))
      (projectedCycle_closed (tubeFirst T) _ (originalTubeProductCap_closed x d n hn raw)) =
        PD11.originalDoubleFundamentalClass x d n hn :=
  (originalProjectedCapClass_readback x d n hn raw).symm.trans
    (originalProjectedCapClass_normalization x d n hn raw)

#print axioms originalTubeBoxGeometry
#print axioms originalProjectedCapClass_normalization
#print axioms originalTubeProjection_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
