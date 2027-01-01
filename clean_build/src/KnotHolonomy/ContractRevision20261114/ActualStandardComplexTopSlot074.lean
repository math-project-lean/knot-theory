import KnotHolonomy.ContractRevision20261114.NormedCompactTopTraceOne074

/-!
SOURCE-FIRST / UNBUILT. The ALREADY constructed actual continuous Alt4_C
standardComplexVolume is evaluated on EVERY ordered4tuple, not only on
the standard frame. The existing Orientation.volumeForm_robust gives
the literal basis determinant. Degenerate frames are allowed and give0.
No arbitrary higher-form carrier or orientation normalization is assumed.

This is the determinant top-slot part of Gram-density coupling only.
It does not yet identify arbitrary tau with its coordinate coefficient,
construct an actual positive g-frame or identify Basis.det with the
unread Matrix coordinate API. Those exact adapters remain separate.
No1/n/ordinaryfullaxisvolume/Raw replacement/physicalL2/PD claim.
ChildLean/import/guard/probe/PC/network/download/transfer0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ContractRevision20261114.ActualStandardComplexTopSlot074
open KnotHolonomy.Dots.SharedGeometry
open NormedCompactTopTraceOne074

/-- Literal actual Alt4 evaluation, with the same ordered E4 basis and
no extra scale. This is stronger than evaluation on the single frame. -/
theorem standardComplexVolume_apply_tuple (v : Fin 4 → E4) :
    standardComplexVolume v =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v • (1 : ℂ) := by
  letI : Fact (Module.finrank ℝ E4 = 4) := ⟨finrank_euclideanSpace_fin⟩
  let e : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let o : Orientation ℝ E4 (Fin 4) := e.toBasis.orientation
  change o.volumeForm v • (1 : ℂ) = e.toBasis.det v • (1 : ℂ)
  rw [o.volumeForm_robust e rfl]

end KnotHolonomy.ContractRevision20261114.ActualStandardComplexTopSlot074
