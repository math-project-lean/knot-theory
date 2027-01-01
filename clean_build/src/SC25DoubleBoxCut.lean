import SC25DoubleBoxSupport
import SC25CubeClipTransfer
import SC25RationalImageCycle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

theorem firstCopy_image_preimage {X : Type} [TopologicalSpace X] (B K : Set X) :
    GC01.inclusion B true ⁻¹' (GC01.inclusion B true '' K) = K := by
  ext y
  constructor
  · rintro ⟨z,hz,he⟩
    exact (GC01.inclusion_injective B true he) ▸ hz
  · intro hy
    exact ⟨y,hy,rfl⟩

theorem cutDenom_firstCopy_support {X : Type} [TopologicalSpace X] (B K : Set X)
    (hBK : B ⊆ Kᶜ) :
    PD06.cutDenom B (GC01.inclusion B true ⁻¹' (GC01.inclusion B true '' K)) = Kᶜ := by
  rw [firstCopy_image_preimage]
  change B ∪ Kᶜ = Kᶜ
  exact union_eq_right.mpr hBK

theorem capShellMaps_support_avoids {X : Type} [TopologicalSpace X] (B K : Set X)
    (G : C(PD04.V 4,X)) (hw : MapsTo (⇑G) PD06.wall Kᶜ) :
    MapsTo (⇑(PD06.capShellMaps B G true)) PD06.wall (GC01.inclusion B true '' K)ᶜ := by
  intro y hy hK
  obtain ⟨z,hz,he⟩ := hK
  exact hw hy ((GC01.inclusion_injective B true he) ▸ hz)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The native closed-cut output is the same ordinary support quotient
used by SC20/AD06 when the compact support is inside the filled interior. -/
theorem original_cube_clip_on_support (K : Set (SC01.Filled x d n))
    (hBK : GC01.actualBoundary x d n hn ⊆ Kᶜ)
    (G : C(PD04.V 4,SC01.Filled x d n)) (hw : MapsTo (⇑G) PD06.wall Kᶜ)
    (z : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)))
    (s : ℤ)
    (hz : PD05.supportRestriction 4
      (show GC01.inclusion (GC01.actualBoundary x d n hn) true '' K ⊆
        range (GC01.inclusion (GC01.actualBoundary x d n hn) true) from image_subset_range _ _) z =
      (DG01.RationalCap.integerToRationalRelativeH
        (GC01.inclusion (GC01.actualBoundary x d n hn) true '' K)ᶜ 4).hom
        (integralRelativeHomologyMap 4
          (PD06.capShellMaps (GC01.actualBoundary x d n hn) G true)
          (capShellMaps_support_avoids (GC01.actualBoundary x d n hn) K G hw)
          (s • PD06.wallCubeClass))) :
    (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn Kᶜ hBK) SC20Actual.rationalCoeff) 4).hom
        ((PD06.clipToRelative x d n hn 4).hom z) =
      s • (DG01.RationalCap.integerToRationalRelativeH Kᶜ 4).hom
        (integralRelativeHomologyMap 4 G hw PD06.wallCubeClass) := by
  have h := original_cube_clip_on_cut x d n hn
    (GC01.inclusion (GC01.actualBoundary x d n hn) true '' K)
    (image_subset_range _ _) G
    (capShellMaps_support_avoids (GC01.actualBoundary x d n hn) K G hw) z s hz
  let B := GC01.actualBoundary x d n hn
  let T := GC01.inclusion B true '' K
  let D := PD06.cutDenom B (GC01.inclusion B true ⁻¹' T)
  have hDO : D ⊆ Kᶜ := by
    rw [show D = Kᶜ from cutDenom_firstCopy_support B K hBK]
  let I : C(SC01.Filled x d n,SC01.Filled x d n) := ContinuousMap.id _
  let J := DG01.RationalCap.subsetMap I hDO
  let L := PD06.leftToSmall (DG01.firstCopyTop x d n hn) B T
  let E := DG01.RationalCap.subsetMap I hBK
  have hfactor : L ≫ J = E := by
    apply TopPair.hom_ext_of_fst
    rfl
  let H := TopPair.singularHomologyFunctor DG01.coeff 4
  have hmaps : H.map L ≫ H.map J = H.map E := by
    rw [← H.map_comp,hfactor]
  have hlhs := ConcreteCategory.congr_hom hmaps ((PD06.clipToRelative x d n hn 4).hom z)
  have hh := congrArg (H.map J).hom h
  have hGD := filledCube_to_cut x d n hn T G (capShellMaps_support_avoids B K G hw)
  have hn := rationalImageClass_natural 4 I hDO
    (integralRelativeHomologyMap 4 G hGD (s • PD06.wallCubeClass))
  have hcomp : integralRelativeHomologyMap 4 I hDO ∘ₗ integralRelativeHomologyMap 4 G hGD =
      integralRelativeHomologyMap 4 G hw := by
    rw [← integralRelativeHomologyMap_comp 4 G I hGD hDO]
    exact integralRelativeHomologyMap.congr_simp 4 (I.comp G) G (by ext y; rfl)
      (fun _ hy => hDO (hGD hy))
  have hc := congrArg (fun M => M (s • PD06.wallCubeClass)) hcomp
  have hvalue : (DG01.RationalCap.integerToRationalRelativeH Kᶜ 4).hom
      (integralRelativeHomologyMap 4 I hDO
        (integralRelativeHomologyMap 4 G hGD (s • PD06.wallCubeClass))) =
      s • (DG01.RationalCap.integerToRationalRelativeH Kᶜ 4).hom
        (integralRelativeHomologyMap 4 G hw PD06.wallCubeClass) := by
    change _ = _
    exact (congrArg (DG01.RationalCap.integerToRationalRelativeH Kᶜ 4).hom hc).trans
      (by rw [map_zsmul,map_zsmul])
  exact ((hlhs.symm.trans hh).trans hn.symm).trans hvalue

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
