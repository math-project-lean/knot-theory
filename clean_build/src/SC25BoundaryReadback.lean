import SC25RationalImageCycle
import SC25BoundaryClockComparison
import SC25TopLocalDetection

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold
open SourceCapFilledHausdorff

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (SC01.Filled x d n) := capFilled_t2Space x d n

def boundaryLocalRead (p : GC01.actualBoundary x d n hn) :
    RationalTopHomology x d n hn →ₗ[ℚ]
      PD05.supportH 3 {p} :=
  ((PD05.supportPair {p}).singularHomologyπ DG01.coeff 3).hom.comp
    ((DG01.actualCapPair x d n hn).singularHomologyδ DG01.coeff 4 3 rfl).hom

/-- The retained physical cut readback determines the boundary local class
itself, since the original cut-local inclusion is an excision isomorphism.
This is stated for the literal original three-cube cycle, with its chain
readback explicit. -/
theorem physicalBoundaryCubeRead_local
    (p : GC01.actualBoundary x d n hn)
    (f : C(PD04.V 3, GC01.actualBoundary x d n hn))
    (hf : MapsTo (⇑f) {0}ᶜ {p}ᶜ)
    (T : Set (GC01.ActualAuxiliaryDouble x d n hn))
    (inside : p.val ∈ interior (GC01.inclusion (GC01.actualBoundary x d n hn) true ⁻¹' T))
    (β : ℤ)
    (z : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)))
    (hread : PD06.physicalBoundaryCubeRead x d n hn p f T β z)
    (c₃ : (integralRelativeChains ({0} : Set (PD04.V 3))ᶜ).cycles 3)
    (hc₃ : ((integralRelativeChains ({0} : Set (PD04.V 3))ᶜ).iCycles 3).hom c₃ =
      ((integralRelativeChainSequence ({0} : Set (PD04.V 3))ᶜ).g.f 3).hom
        (KnotHolonomy.FullContracts20261013.ExceptionalPairing.cubeChain 3 PD06.threeOriginal)) :
    boundaryLocalRead x d n hn p ((PD06.clipToRelative x d n hn 4).hom z) =
    (DG01.RationalCap.integerToRationalRelativeH {p}ᶜ 3).hom
      (integralRelativeHomologyMap 3 f hf
        (β • ((integralRelativeChains ({0} : Set (PD04.V 3))ᶜ).homologyπ 3).hom c₃)) := by
  let B := GC01.actualBoundary x d n hn
  let K := GC01.inclusion B true ⁻¹' T
  let D := PD06.cutDenom B K
  let a := PD06.boundaryInCut B K p
  let j : C(B,D) := ⟨PD06.boundaryInCut B K, continuous_subtype_val.subtype_mk _⟩
  have hj : MapsTo (⇑j) {p}ᶜ {a}ᶜ := by
    intro b hb he
    have hval : (j b).val = a.val :=
      congrArg (fun q : D => q.val) (mem_singleton_iff.mp he)
    exact hb (Subtype.ext hval)
  let F := PD06.boundaryClockIntoCut B T f
  have hF : F = j.comp f := by ext y; rfl
  have hFa : MapsTo (⇑F) {0}ᶜ {a}ᶜ := by rw [hF]; exact hj.comp hf
  let w' := rationalImageCycle 3 F hFa (β • c₃)
  obtain ⟨w,hw,hclass⟩ := hread
  have hcβ : ((integralRelativeChains ({0} : Set (PD04.V 3))ᶜ).iCycles 3).hom
      (β • c₃) =
    ((integralRelativeChainSequence ({0} : Set (PD04.V 3))ᶜ).g.f 3).hom
      (β • KnotHolonomy.FullContracts20261013.ExceptionalPairing.cubeChain 3 PD06.threeOriginal) := by
    rw [map_zsmul,hc₃,map_zsmul]
  have hv := rationalImageCycle_value 3 F hFa (β • c₃)
    (β • KnotHolonomy.FullContracts20261013.ExceptionalPairing.cubeChain 3 PD06.threeOriginal) hcβ
  have hww : w = w' := by
    apply (ModuleCat.mono_iff_injective
      (((DG01.RationalCap.qSubsetPair {a}ᶜ).chainComplex DG01.coeff).iCycles 3)).mp inferInstance
    exact hw.trans (by simpa only [map_zsmul] using hv.symm)
  letI := PD06.localBoundaryCut_isIso B K p inside 3
  apply (ModuleCat.mono_iff_injective
    (TopPair.singularHomologyMap (PD06.cutLocalInclusion B K p) DG01.coeff 3)).mp inferInstance
  change (TopPair.singularHomologyMap (PD06.cutLocalInclusion B K p) DG01.coeff 3).hom
      (boundaryLocalRead x d n hn p ((PD06.clipToRelative x d n hn 4).hom z)) = _
  rw [show (TopPair.singularHomologyMap (PD06.cutLocalInclusion B K p) DG01.coeff 3).hom
      (boundaryLocalRead x d n hn p ((PD06.clipToRelative x d n hn 4).hom z)) =
        (((DG01.RationalCap.qSubsetPair {a}ᶜ).chainComplex DG01.coeff).homologyπ 3).hom w from hclass,
    hww]
  change (((DG01.RationalCap.qSubsetPair {a}ᶜ).chainComplex DG01.coeff).homologyπ 3).hom
      (rationalImageCycle 3 F hFa (β • c₃)) = _
  rw [rationalImageCycle_class,map_zsmul]
  have hcomp := integralRelativeHomologyMap_comp 3 f j hf hj
  have hmap : integralRelativeHomologyMap 3 F hFa =
      integralRelativeHomologyMap 3 j hj ∘ₗ integralRelativeHomologyMap 3 f hf := by
    rw [← hcomp]
    exact integralRelativeHomologyMap.congr_simp 3 F (j.comp f) hF hFa
  rw [hmap]
  exact rationalImageClass_natural 3 j hj
    (integralRelativeHomologyMap 3 f hf
      (β • ((integralRelativeChains ({0} : Set (PD04.V 3))ᶜ).homologyπ 3).hom c₃))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
