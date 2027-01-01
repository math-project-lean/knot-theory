import P053N12OriginalPhysicalFamilyCompatibility
import P053E29RawOriginalAllJets
import I13OriginalCovariantCore

/-! The existing I13 first covariant core on the unchanged original atlas.
Only its deck/arrow proof is specialized: actual physical transport and
full-axis continuity provide it without a positive-orientation atlas law. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalCovariantCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactCore NativeFiniteJets
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalAllJets
open KnotHolonomy.P036NativePhysicalFamilyCompatibility
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
variable {q : ℕ}
  (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) q)
  (Rn : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) (q+1))
local notation "Conn" => originalNativeConnection S hS
local notation "hCol" => originalNativeConnection_colour_smooth S hS
local notation "hGam" => originalNativeConnection_tangent_smooth S hS
local notation "family" => I13OriginalCovariantCore.firstCovariantFamily (C := Conn) (Rq:=Rq)
local notation "hsmooth" => I13OriginalCovariantCore.firstCovariantFamily_smooth
  (C := Conn) (hA := hCol) (hΓ := hGam) (Rq:=Rq)

theorem firstFamily_compatible (s : OriginalCore S q Rq) :
    Compatible (originalNativeAtlas S) (fun i => NativeOrdered 4 (q+1) (OriginalNativeColour S i))
      Rn.toNativeLinearTransport (family s) := by
  letI := S.completion.ambientT2
  apply family_compatible S (jet S ⟨physicalTensor S Rq s, physicalTensor_smooth S Rq s⟩ 1).val
    (family s) (hsmooth s) _ Rn
  intro i z v
  rw [I13OriginalCovariantCore.firstCovariantFamily_on (C := Conn) (Rq:=Rq) s i z.val z.property.1]
  exact (physical_all_jets S hS Rq s 1 i z v).symm

def firstCore (s : OriginalCore S q Rq) : OriginalCore S (q+1) Rn := by
  letI := S.completion.ambientT2
  exact ⟨family s, hsmooth s, firstFamily_compatible S hS Rq Rn s,
    I13OriginalCovariantCore.firstCovariantFamily_compactSupport
      (C := Conn) (hA := hCol) (hΓ := hGam) (Rq:=Rq) s,
    by intro i x hx; simp only [I13OriginalCovariantCore.firstCovariantFamily, if_neg hx]⟩

theorem firstCore_read (s : OriginalCore S q Rq) (i : OriginalNativeChart S) (x : Model 4)
    (hx : x ∈ (originalNativeAtlas S).domain i) :
    (firstCore S hS Rq Rn s).val i x = orderedCovariantTensor Conn i (s.val i) x := by
  letI := S.completion.ambientT2
  exact I13OriginalCovariantCore.firstCovariantFamily_on (C := Conn) (Rq:=Rq) s i x hx

def firstLinear : OriginalCore S q Rq →ₗ[ℝ] OriginalCore S (q+1) Rn where
  toFun := firstCore S hS Rq Rn
  map_add' s t := by
    letI := S.completion.ambientT2
    apply NativeCompactCore.ext_on
    intro i x hx
    change (firstCore S hS Rq Rn (s+t)).val i x =
      (firstCore S hS Rq Rn s).val i x + (firstCore S hS Rq Rn t).val i x
    rw [firstCore_read, firstCore_read, firstCore_read] <;> try exact hx
    exact orderedCovariantTensorJet_add Conn s t hCol hGam 1 i x hx
  map_smul' c s := by
    letI := S.completion.ambientT2
    apply NativeCompactCore.ext_on
    intro i x hx
    change (firstCore S hS Rq Rn (c • s)).val i x = c • (firstCore S hS Rq Rn s).val i x
    rw [firstCore_read, firstCore_read] <;> try exact hx
    exact orderedCovariantTensorJet_smul Conn s hCol hGam c 1 i x hx

/-- The produced core's physical tensor is the actual original covariant
derivative with all original reference and Levi-Civita corrections. -/
theorem firstCore_physical (s : OriginalCore S q Rq) :
    physicalTensor S Rn (firstCore S hS Rq Rn s) =
      (jet S ⟨physicalTensor S Rq s, physicalTensor_smooth S Rq s⟩ 1).val := by
  apply tensor_eq_of_nativeRead_center S
  intro p v
  rw [physicalTensor_nativeRead S Rn, firstCore_read S hS Rq Rn s _ _ (regularCenter_mem S p)]
  exact (physical_all_jets S hS Rq s 1 (Sum.inr p) (regularCenterLift S p) v).symm

/-- Literal original I13 data, conditional comparison only. The actual
constructor above requires no such larger atlas-law input. -/
theorem firstCore_eq_original (L : NativeAtlasLaws (originalNativeAtlas S))
    (BL : NativeAdjointLaws (originalNativeAtlas S) L (OriginalNativeColour S) (originalNativeAdjoint S))
    (s : OriginalCore S q Rq) :
    firstCore S hS Rq Rn s = (letI := S.completion.ambientT2; I13OriginalCovariantCore.firstCovariantCore
      (L:=L) (BL:=BL) (C := Conn) (hA := hCol) (hΓ := hGam)
      (hCov:=originalNativeConnection_firstArrow S hS) (Rq:=Rq) (Rn:=Rn) s) := rfl

#print axioms firstFamily_compatible
#print axioms firstLinear
#print axioms firstCore_physical
end KnotHolonomy.P036OriginalCovariantCore
