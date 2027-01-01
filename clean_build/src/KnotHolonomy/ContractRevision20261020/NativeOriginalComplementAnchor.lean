import KnotHolonomy.FullContracts20261013.ASDGeometry

/-! An actual point in the original completed complement, supplied by
its outgoing collar and the genuine nonempty knot complement. -/
noncomputable section
set_option autoImplicit false
open Set

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K}

def nativeOriginalComplementAnchor (G : Completion.Geometry d) : ASDGeometry.Complement G := by
  let p := KnotHolonomy.Family.KnotComplement.chosenPoint K
  let t : Completion.PositiveTime := ⟨1,by change (0 : ℝ) < 1; norm_num⟩
  refine ⟨Completion.outerOpenEnd d (p.val,t),?_⟩
  intro h
  have hp : (p.val,t) ∈ Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d) := h
  rw [G.outerOpenEnd_surface_preimage] at hp
  exact p.property hp

end KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
