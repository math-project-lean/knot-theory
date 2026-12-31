import KnotHolonomy.ProofExecution20261021.Task0304OriginalIntegerKernelSelfPairTerminal
import KnotHolonomy.ProofExecution20261020.Task0304PhysicalGaussAnisotropy
import KnotHolonomy.ProofExecution20261020.Task0304ActualOrdinarySignature
import KnotHolonomy.ProofExecution20261021.Task0304SliceGenusZeroReduction
import KnotHolonomy.ProofExecution20261021.Task0304ClassicalSeifertWitnessPushIn
import KnotHolonomy.ProofExecution20261021.Task0304SurfaceBoundsConsequences
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
원래 03.04의 Input에서 여섯 Output을 모두 조립하는 얇은 연결이다.
임의 universe와 모든 broad witness, 원래 정수 H1 및 고정 Gauss form을 유지한다.
terminal의 실제 정리를 직접 적용하며 그 결론을 새 provider 입력으로 받지 않는다.
이 초안의 strict 검증·독립 검토·정규 연결 전에는 원래 전체 완료를 주장하지 않는다.
-/
noncomputable section
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304FullOriginalContract

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.ProofExecution20261020.Task0304PhysicalGaussAnisotropy
open KnotHolonomy.ProofExecution20261020.Task0304ActualOrdinarySignature
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304SliceGenusZeroReduction
open KnotHolonomy.ProofExecution20261021.Task0304ClassicalSeifertWitnessPushIn
open KnotHolonomy.ProofExecution20261021.Task0304SurfaceBoundsConsequences
open KnotHolonomy.ProofExecution20261021.Task0304OriginalIntegerKernelSelfPairTerminal

/-- 원래 입력과 임의 universe의 여섯 출력 전체를 그대로 보존한다. -/
theorem full_original_contract :
    KnotHolonomy.ProofContracts20261013.Classical.Task0304.Contract.{u} := by
  classical
  intro hInput
  have hNoZero : NoClassicalSliceGenusZeroGoal.{u} := by
    intro m h2 w gr0
    have hm : 0 < m := lt_of_lt_of_le (by decide : (0 : ℕ) < 2) h2
    let e : (Plane × Plane) ≃L[ℝ] E4 :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Plane, E4])
    let c : Plane ≃L[ℝ] ℂ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Plane])
    let P := chosen_ball_safe_packet m hm h2 w
    obtain ⟨z, hz, hself⟩ :=
      original_genus_zero_has_nonzero_gauss_self_pair_zero
        e c m hm h2 w P gr0
    exact hz ((gaussBilinearForm_self_eq_zero_iff m hm h2 z).mp hself)
  have hsig : ActualSurfaceOrdinarySignatureGoal :=
    ordinaryComputation_contract hInput.1
  have hslice : AllSliceSignatureBoundGoal.{u} :=
    (all_slice_signature_bound_iff_no_classical_slice_genus_zero hsig).mpr hNoZero
  have hseifert : AllSeifertSignatureBoundGoal.{u} :=
    allSeifertSignatureBound_of_allSliceSignatureBound hslice
  have hgen := genus_consequences_of_surface_bounds hInput.2.2 hslice hseifert
  exact ⟨hsig, hslice, hseifert, hgen.1, hgen.2.1, hgen.2.2⟩

end KnotHolonomy.ProofExecution20261021.Task0304FullOriginalContract
