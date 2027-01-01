import FastBound
import LocalRestriction
import NativePiece

/-! The two presentations of the native triples give exactly the same
zero-order Hilbert norms. No adjoint law for the rotation is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 15360
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 360000
set_option linter.unusedSectionVars false
namespace Knot036.Neck
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open P053N12OriginalChannelDifferential
open Excision Excision.Piece

universe u v w z
variable (C : OriginalNativeAnalyticChannel.{u,v})
  (D : Bool → OriginalNativeAnalyticChannel.{w,z})
  (b : NativeAdjointLaws C.atlas C.atlasLaws C.colour C.adjoint)
  (c : ∀ i, NativeAdjointLaws (D i).atlas (D i).atlasLaws (D i).colour (D i).adjoint)
local notation "B0" => NativeGraph.piece C b
local notation "Z0" => (fun s : Bool => NativeGraph.piece (D s) (c s))
local notation "Q0" => assemble (B0) (Z0)


theorem plus_source (a : PlusSourceCore C D) :
    ‖(Q0).J ((Q0).src a)‖ = ‖plusSourceInsertion 0 C D a‖ := by
  have h := value_norm_sq (B0) (Z0) a
  have g := plusSourceInsertion_norm_sq 0 C D a
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  k036_done h.trans g.symm


theorem plus_target (a : PlusTargetCore C D) :
    ‖(Q0).tgt a‖ = ‖plusTargetInsertion 0 C D a‖ := by
  have h := triple_norm_sq (B0).tgt (fun i => ((Z0) i).tgt) a
  have g := plusTargetInsertion_norm_sq 0 C D a
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  k036_done h.trans g.symm

#print axioms plus_source
#print axioms plus_target
end Knot036.Neck
end
