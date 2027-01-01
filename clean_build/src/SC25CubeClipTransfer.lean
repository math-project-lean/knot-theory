import SC25OriginalClipReadback
import SC25ChartCubeClassReadback

/-! Literal original cube maps commute with the original cut shadow and
upper-cap maps. The existing native closed-clip excision then transports
the SAME original class; no injectivity or equality is postulated. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

 theorem filledCube_to_cut (T : Set (GC01.ActualAuxiliaryDouble x d n hn))
    (G : C(PD04.V 4,SC01.Filled x d n))
    (hG : MapsTo (⇑(PD06.capShellMaps (GC01.actualBoundary x d n hn) G true))
      PD06.wall Tᶜ) :
    MapsTo (⇑G) PD06.wall
      (PD06.cutDenom (GC01.actualBoundary x d n hn)
        (GC01.inclusion (GC01.actualBoundary x d n hn) true ⁻¹' T)) := by
  intro y hy
  exact Or.inr (hG hy)

 theorem original_cube_clip_on_cut (T : Set (GC01.ActualAuxiliaryDouble x d n hn))
    (cf : T ⊆ range (GC01.inclusion (GC01.actualBoundary x d n hn) true))
    (G : C(PD04.V 4,SC01.Filled x d n))
    (hG : MapsTo (⇑(PD06.capShellMaps (GC01.actualBoundary x d n hn) G true))
      PD06.wall Tᶜ)
    (z : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)))
    (s : ℤ)
    (hz : (PD05.supportRestriction 4 cf) z =
      (DG01.RationalCap.integerToRationalRelativeH Tᶜ 4).hom
        (integralRelativeHomologyMap 4
          (PD06.capShellMaps (GC01.actualBoundary x d n hn) G true) hG
          (s • PD06.wallCubeClass))) :
    (TopPair.singularHomologyMap
      (PD06.leftToSmall (DG01.firstCopyTop x d n hn) (GC01.actualBoundary x d n hn) T)
      DG01.coeff 4).hom ((PD06.clipToRelative x d n hn 4).hom z) =
    (DG01.RationalCap.integerToRationalRelativeH
      (PD06.cutDenom (GC01.actualBoundary x d n hn)
        (GC01.inclusion (GC01.actualBoundary x d n hn) true ⁻¹' T)) 4).hom
      (integralRelativeHomologyMap 4 G (filledCube_to_cut x d n hn T G hG)
        (s • PD06.wallCubeClass)) := by
  let B := GC01.actualBoundary x d n hn
  let D := GC01.ActualAuxiliaryDouble x d n hn
  let g := PD06.capShellMaps B G true
  let N := range (GC01.inclusion B false)
  have hid : MapsTo (⇑(ContinuousMap.id D)) Tᶜ (N ∪ Tᶜ) := fun _ h => Or.inr h
  have hi := PD06.physicalIncl_cut_mapsTo B T
  have hg := filledCube_to_cut x d n hn T G hG
  have h1 := integralRelativeHomologyMap_comp 4 g (ContinuousMap.id D) hG hid
  have h2 := integralRelativeHomologyMap_comp 4 G (PD06.physicalIncl B) hg hi
  have hm : integralRelativeHomologyMap 4 (ContinuousMap.id D) hid ∘ₗ
        integralRelativeHomologyMap 4 g hG =
      integralRelativeHomologyMap 4 (PD06.physicalIncl B) hi ∘ₗ
        integralRelativeHomologyMap 4 G hg := by
    rw [← h1,← h2]
    have he : (ContinuousMap.id D).comp g = (PD06.physicalIncl B).comp G := by
      apply ContinuousMap.ext
      intro y
      rfl
    exact integralRelativeHomologyMap.congr_simp 4
      ((ContinuousMap.id D).comp g) ((PD06.physicalIncl B).comp G) he (hid.comp hG)
  apply PD06.actualCap_upper_is_chosen_rational_class x d n hn T cf z
    (integralRelativeHomologyMap 4 g hG (s • PD06.wallCubeClass))
    (integralRelativeHomologyMap 4 G hg (s • PD06.wallCubeClass)) hz
  change integralRelativeHomologyMap 4 (ContinuousMap.id D) hid
      (integralRelativeHomologyMap 4 g hG (s • PD06.wallCubeClass)) =
    integralRelativeHomologyMap 4 (PD06.physicalIncl B) hi
      (integralRelativeHomologyMap 4 G hg (s • PD06.wallCubeClass))
  exact congrArg (fun L => L (s • PD06.wallCubeClass)) hm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
