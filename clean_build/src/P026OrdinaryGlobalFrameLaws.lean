import P026MetricLie
import P026OrdinaryGlobalFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261026 NativeActualSectionUnitaryFrame
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeOrbifoldLiftRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

open GG28Construction
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldCommutator

theorem actualOriginalFrame_bracket (q : Complement G) (a b : AdjointModel) :
    actualOriginalFrame E q (nativeBracket a b) =
      actualCommutator (E.Fiber q) (actualOriginalFrame E q a) (actualOriginalFrame E q b) := by
  exact nativeUnitaryAdjointConjugate_commutator _ _ _

theorem actualRetainedFrame_bracket {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega) (z : Model 4) (a b : AdjointModel) :
    actualRetainedFrame E C z (nativeBracket a b) =
      nativeBracket (actualRetainedFrame E C z a) (actualRetainedFrame E C z b) := by
  classical
  by_cases hz : z ∈ OffAxisSource ν C.chart
  · rw [actualRetainedFrame_read E C ⟨z,hz⟩,
      actualRetainedFrame_read E C ⟨z,hz⟩, actualRetainedFrame_read E C ⟨z,hz⟩,
      actualOriginalFrame_bracket, orbifold_actualCommutator]
    rfl
  · simp only [actualRetainedFrame, dite_eq_right hz]
    rfl

theorem actualRetainedFrame_inverse_bracket {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega) (z : Model 4) (a b : AdjointModel) :
    (actualRetainedFrame E C z).symm (nativeBracket a b) =
      nativeBracket ((actualRetainedFrame E C z).symm a) ((actualRetainedFrame E C z).symm b) := by
  apply (actualRetainedFrame E C z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, actualRetainedFrame_bracket,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

theorem actualRetainedFrame_orientation {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega) (z : Model 4) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun i => actualRetainedFrame E C z (v i)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (actualRetainedFrame_bracket E C z) v

theorem actualRetainedFrame_inverse_orientation {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega) (z : Model 4) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun i => (actualRetainedFrame E C z).symm (v i)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (actualRetainedFrame_inverse_bracket E C z) v

theorem actualRetainedFrame_inverse_read {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega) (z : OffAxisSource ν C.chart) (a : AdjointModel) :
    actualOriginalFrame E (coverPoint ν C.chart z) ((actualRetainedFrame E C z.val).symm a) =
      (C.fiberIsometry z).symm a := by
  apply (C.fiberIsometry z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← actualRetainedFrame_read,
    LinearIsometryEquiv.apply_symm_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
