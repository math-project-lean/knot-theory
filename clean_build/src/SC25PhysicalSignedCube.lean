import SC25SignedLinearCube

/-! A literal chart cube with the original calibrated sign, evaluated by
its original corrected physical point chart. The geometric clock is an
actual coordinate equality and all relative-map conditions are proved. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

variable {X : Type} [TopologicalSpace X] [T1Space X]

 theorem physicalSignedCube_unit (e : OpenPartialHomeomorph X GC02.DoubleCoordinates)
    (g : C(PD04.V 4,X)) (sub : ∀ z, g z ∈ e.source)
    (q : X) (hq : q ∈ e.source) (s : ℝ) (hs : s ^ 2 = 1)
    (r : ℝ) (hr : 0 < r)
    (clock : ∀ z, e (g z) - e q = GC01.tangentNormalSplit4 (r • PD06.clamped4 z)) :
    let Q := PD05.convertChartModel GC01.tangentNormalSplit4.symm
      (PD05.signedNativePointChart e s hs)
    ∃ (hg : MapsTo (⇑g) PD06.wall {q}ᶜ) (hQ : q ∈ Q.source),
      PD05.physicalChartToZero 4 Q q hQ
        (integralRelativeHomologyMap 4 g hg
          (PD06.signInteger s • PD06.wallCubeClass)) = PD04.literalFourClass := by
  let Q := PD05.convertChartModel GC01.tangentNormalSplit4.symm
    (PD05.signedNativePointChart e s hs)
  let J := PD06.correctedClockAxes s hs
  let A := positiveScalarEquiv (E:=PD04.V 4) r hr.ne'
  let T := (J : C(PD04.V 4,PD04.V 4)).comp
    ((A : C(PD04.V 4,PD04.V 4)).comp (PD06.centeredClamp 0))
  have hp : ∀ i : Fin 4, |(0 : PD04.V 4).ofLp i| < 1 := by intro i; norm_num
  have hT : MapsTo (⇑T) PD06.wall {0}ᶜ :=
    (PD05.linearPreservesPuncture J).comp
      ((PD05.linearPreservesPuncture A).comp (PD06.centeredClamp_avoids 0 hp))
  have hread (z : PD04.V 4) : Q (g z) - Q q = T z := by
    change GC01.tangentNormalSplit4.symm ((PD05.actualPointOrientationCorrectionIso s hs) (e (g z))) -
      GC01.tangentNormalSplit4.symm ((PD05.actualPointOrientationCorrectionIso s hs) (e q)) = _
    rw [← map_sub,← map_sub,clock]
    change J (r • PD06.clamped4 z) = J (r • (PD06.clamped4 z - 0))
    rw [sub_zero]
  have hg : MapsTo (⇑g) PD06.wall {q}ᶜ := by
    intro z hz heq
    have ht := hT hz
    change T z ≠ 0 at ht
    apply ht
    rw [← hread z,mem_singleton_iff.mp heq,sub_self]
  have hQ : q ∈ Q.source := by
    simpa [Q,PD05.convertChartModel,PD05.signedNativePointChart] using hq
  have hsub : ∀ z, g z ∈ Q.source := by
    intro z
    simpa [Q,PD05.convertChartModel,PD05.signedNativePointChart] using sub z
  refine ⟨hg,hQ,?_⟩
  have hm := physicalChart_map_readback 4 Q q hQ g hsub PD06.wall hg
  have he : centeredChartComposition Q q g hsub = T := by
    apply ContinuousMap.ext
    intro z
    change PD04.shift (Q q) 0 (Q (g z)) = T z
    simpa [PD04.shift,sub_eq_add_neg] using hread z
  have hz := congrArg (fun L => L (PD06.signInteger s • PD06.wallCubeClass)) hm
  dsimp only [LinearMap.comp_apply] at hz
  calc
    _ = (integralRelativeHomologyMap 4 (centeredChartComposition Q q g hsub)
        (centeredChartComposition_avoids Q q hQ g hsub PD06.wall hg))
        (PD06.signInteger s • PD06.wallCubeClass) := hz
    _ = (integralRelativeHomologyMap 4 T hT)
        (PD06.signInteger s • PD06.wallCubeClass) := by
      exact congrArg (fun L => L (PD06.signInteger s • PD06.wallCubeClass))
        (integralRelativeHomologyMap.congr_simp 4 _ _ he
          (centeredChartComposition_avoids Q q hQ g hsub PD06.wall hg))
    _ = PD04.literalFourClass := scaledClamp_signed_unit s hs r hr 0 hp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
