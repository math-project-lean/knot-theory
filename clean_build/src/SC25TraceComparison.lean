import SC25OriginalCubeComparison
import SC25LocalTraceFromCube

universe uRaw36

/-! The original integral is evaluated on the unchanged original PD06 /
PD11 relative fundamental class. The local positive cube is identified
with that class before its exact SC22 integral is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter Topology CategoryTheory Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
open SC01 SC09 SC20Actual

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem topEvaluation_eq_originalTrace (a : Erel x d n hn 4) :
    topEvaluation x d n hn raw a = actualTF x d n hn a.val := by
  letI := capFilledChartedSpace x d n hn
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  let p := P029SC28.DoubleDeck.fixedCapPoint x d n
  have hp := P029SC28.DoubleDeck.fixedCapPoint_interior x d n hn
  let e := extChartAt (𝓡∂4) p
  let c := e p
  obtain ⟨r,hr,ht,hs,hb⟩ := exists_calibrated_coordinateCube x d n hn p hp
  let U := chartBox x d n hn p (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2))
  let O := Uᶜ
  have hti : coordinateBox (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2)) ⊆ e.target :=
    fun w hw => ht (coordinateCube_mono c (r/2) r (by linarith) hw)
  have hUout : U ⊆ (GC01.actualBoundary x d n hn)ᶜ := by
    rintro y ⟨w,hw,hwy⟩
    exact hb ⟨w,coordinateCube_mono c (r/2) r (by linarith) hw,hwy⟩
  have hBO : GC01.actualBoundary x d n hn ⊆ O := by
    intro y hy hU
    exact hUout hU hy
  have hclass := originalFundamental_centeredCube x d n hn p hp r hr ht hb hBO
  let hm := centeredChartCube_mapsTo x d n hn p c r hr ht
  let hw := centeredChartCube_wall_avoids x d n hn p c r hr ht
  letI := innerChartBox_quasiIso x d n hn p c r hr ht
  have hsignsq : (filledSign x d n p c)^2 = 1 := by
    have h := (canonicalDoubleGenerators_laws x d n hn).2.1 (Sum.inl (true,p))
      (canonicalDoubleGenerators x d n hn (Sum.inl (true,p))
        (GC01.inclusion (GC01.actualBoundary x d n hn) true p))
    rw [canonicalInteriorCalibration_eq x d n hn p hp] at h
    exact h
  have hsign := signInteger_real (filledSign x d n p c) hsignsq
  apply topEvaluation_eq_originalTrace_of_supported_calibration x d n hn raw p hp U
    (chartBox_center_mem_nhds x d n hn p (r/2) (by positivity)) ?_ a
  intro u K hK hKU hKS hu0
  have hcoordinate (y : SC01.Filled x d n) (hy : y ∈ K) :
      e y ∈ coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) :=
    coordinateCube_mono c (r/2) r (by linarith)
      ((chartBox_mem_iff x d n hn p _ _ hti y (hKS hy)).mp (hKU hy))
  apply localTrace_of_signed_cube x d n hn raw p (centeredCubeOrigin c r) (2*r) (by positivity)
    hm O hBO hw (PD06.signInteger (filledSign x d n p c)) hclass u K hK
    (fun y hy => hu0 y (fun hyK => hy (hKU hyK))) hKS hu0
  · intro y hy
    have h := hcoordinate y hy
    rw [← centeredCube_image c r hr] at h
    obtain ⟨w,hw,heq⟩ := h
    exact ⟨w,hw,heq.symm⟩
  · intro y hy
    exact (hs (e y) (hcoordinate y hy)).trans hsign.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
