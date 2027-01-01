import SC25PositiveScalarLocal
import SC25CorrectedGeneratorNormalization

/-! The actual corrected coordinate axes act with the original signed
local degree on the original literal cube. Positive radial scaling is
handled by the already proved positive-linear local-degree theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

 theorem signInteger_neg (s : ℝ) (hs : s ^ 2 = 1) :
    PD06.signInteger (-s) = -PD06.signInteger s := by
  have hc : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  rcases hc with rfl | rfl <;> norm_num [PD06.signInteger]

 theorem correctedClockAxes_signed_unit (s : ℝ) (hs : s ^ 2 = 1) :
    integralRelativeHomologyMap 4 (PD06.correctedClockAxes s hs : C(PD04.V 4,PD04.V 4))
      (PD05.linearPreservesPuncture (PD06.correctedClockAxes s hs))
      (PD06.signInteger s • PD04.literalFourClass) = PD04.literalFourClass := by
  have h := PD06.correctedClockAxes_recovers_unit s hs
  simpa only [signInteger_neg s hs, neg_zsmul,zsmul_neg,neg_neg] using h

 theorem scaledClamp_signed_unit (s : ℝ) (hs : s ^ 2 = 1)
    (r : ℝ) (hr : 0 < r) (p : PD04.V 4) (hp : ∀ i : Fin 4, |p.ofLp i| < 1) :
    let A := positiveScalarEquiv (E:=PD04.V 4) r hr.ne'
    let J := PD06.correctedClockAxes s hs
    let g := (J : C(PD04.V 4,PD04.V 4)).comp
      ((A : C(PD04.V 4,PD04.V 4)).comp (PD06.centeredClamp p))
    let hg := (PD05.linearPreservesPuncture J).comp
      ((PD05.linearPreservesPuncture A).comp (PD06.centeredClamp_avoids p hp))
    integralRelativeHomologyMap 4 g hg
      (PD06.signInteger s • PD06.wallCubeClass) = PD04.literalFourClass := by
  let A := positiveScalarEquiv (E:=PD04.V 4) r hr.ne'
  let J := PD06.correctedClockAxes s hs
  have h1 := integralRelativeHomologyMap_comp 4 (PD06.centeredClamp p)
    (A : C(PD04.V 4,PD04.V 4)) (PD06.centeredClamp_avoids p hp)
    (PD05.linearPreservesPuncture A)
  have h2 := integralRelativeHomologyMap_comp 4
    ((A : C(PD04.V 4,PD04.V 4)).comp (PD06.centeredClamp p))
    (J : C(PD04.V 4,PD04.V 4))
    ((PD05.linearPreservesPuncture A).comp (PD06.centeredClamp_avoids p hp))
    (PD05.linearPreservesPuncture J)
  change integralRelativeHomologyMap 4 _ _ _ = _
  rw [h2,h1]
  change integralRelativeHomologyMap 4 (J : C(PD04.V 4,PD04.V 4)) _
    (integralRelativeHomologyMap 4 (A : C(PD04.V 4,PD04.V 4)) _
      (integralRelativeHomologyMap 4 (PD06.centeredClamp p) _
        (PD06.signInteger s • PD06.wallCubeClass))) = _
  rw [map_zsmul,PD06.actualClamp_literalFourClass p hp]
  have hA := positiveScalarEquiv_local_id (E:=PD04.V 4) r hr 4 (by norm_num [PD04.V])
  rw [hA]
  exact correctedClockAxes_signed_unit s hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
