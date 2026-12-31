import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineExteriorTrivialization

/-! # Genuine comparison bundles over the same actual open site image -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalLineImageInclusion (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiffMap (𝓡∂ 4) (𝓡∂ 4) (globalLocalSiteImage d y) (GlobalBlowup d) ∞ :=
  ⟨Subtype.val, contMDiff_subtype_val⟩

def globalLineImageCoordinates (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiffMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalLocalSiteImage d y) LocalBlowup ∞ :=
  ⟨fun q => globalFormSiteInverse d y q.val, by
    have he : (fun q : globalLocalSiteImage d y => globalFormSiteInverse d y q.val) =
        globalFormSiteCoordinates d y := funext (globalFormSiteInverse_on_image d y)
    rw [he]
    exact globalFormSiteCoordinates_smooth d y⟩

abbrev GlobalSiteRestrictedFiber (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  (globalLineImageInclusion d y : globalLocalSiteImage d y → GlobalBlowup d) *ᵖ (GlobalSiteLineFiber d y)

abbrev GlobalSitePulledLocalFiber (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  (globalLineImageCoordinates d y : globalLocalSiteImage d y → LocalBlowup) *ᵖ BlowupLineFiber

instance globalSitePulledLocalFiberBundle (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    FiberBundle ℂ (GlobalSitePulledLocalFiber d y) :=
  FiberBundle.pullback (F := ℂ) (E := BlowupLineFiber) (globalLineImageCoordinates d y)

instance globalSitePulledLocalRealVectorBundle (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    VectorBundle ℝ ℂ (GlobalSitePulledLocalFiber d y) :=
  VectorBundle.pullback (𝕜 := ℝ) (F := ℂ) (E := BlowupLineFiber) (globalLineImageCoordinates d y)

instance globalSitePulledLocalContMDiffVectorBundle (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiffVectorBundle ∞ ℂ (GlobalSitePulledLocalFiber d y) (𝓡∂ 4) :=
  ContMDiffVectorBundle.pullback ℂ BlowupLineFiber (𝓡∂ 4) (globalLineImageCoordinates d y)

abbrev GlobalSiteRestrictedTotal (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  Bundle.TotalSpace ℂ (GlobalSiteRestrictedFiber d y)

abbrev GlobalSitePulledLocalTotal (d : ImmersedDisk K) (y : ActualDoublePoint d) :=
  Bundle.TotalSpace ℂ (GlobalSitePulledLocalFiber d y)

instance globalSiteRestrictedNormedAddCommGroup (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : NormedAddCommGroup (GlobalSiteRestrictedFiber d y q) :=
  inferInstanceAs (NormedAddCommGroup (GlobalSiteLineFiber d y q.val))

instance globalSiteRestrictedNormedSpaceComplex (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : NormedSpace ℂ (GlobalSiteRestrictedFiber d y q) :=
  inferInstanceAs (NormedSpace ℂ (GlobalSiteLineFiber d y q.val))

instance globalSiteRestrictedNormedSpaceReal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : NormedSpace ℝ (GlobalSiteRestrictedFiber d y q) :=
  inferInstanceAs (NormedSpace ℝ (GlobalSiteLineFiber d y q.val))

instance globalSitePulledLocalNormedAddCommGroup (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : NormedAddCommGroup (GlobalSitePulledLocalFiber d y q) :=
  inferInstanceAs (NormedAddCommGroup (BlowupLineFiber (globalFormSiteInverse d y q.val)))

instance globalSitePulledLocalNormedSpaceComplex (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : NormedSpace ℂ (GlobalSitePulledLocalFiber d y q) :=
  inferInstanceAs (NormedSpace ℂ (BlowupLineFiber (globalFormSiteInverse d y q.val)))

instance globalSitePulledLocalNormedSpaceReal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : NormedSpace ℝ (GlobalSitePulledLocalFiber d y q) :=
  inferInstanceAs (NormedSpace ℝ (BlowupLineFiber (globalFormSiteInverse d y q.val)))

instance globalSitePulledLocalChartedSpace (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ChartedSpace (ModelProd (EuclideanHalfSpace 4) ℂ) (GlobalSitePulledLocalTotal d y) :=
  FiberBundle.chartedSpace (F := ℂ) (E := GlobalSitePulledLocalFiber d y)
    (B := globalLocalSiteImage d y) (HB := EuclideanHalfSpace 4)

def globalSiteRestrictedTrivialization (d : ImmersedDisk K) (y : ActualDoublePoint d) (i : Option Bool) :
    Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : GlobalSiteRestrictedTotal d y → globalLocalSiteImage d y) :=
  (globalSiteLineTrivialization d y i).pullback (globalLineImageInclusion d y)

def globalSitePulledLocalTrivialization (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    Bundle.Trivialization ℂ (Bundle.TotalSpace.proj : GlobalSitePulledLocalTotal d y → globalLocalSiteImage d y) :=
  (blowupLineTrivialization b).pullback (globalLineImageCoordinates d y)

instance globalSiteRestrictedTrivialization_memAtlas (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) : MemTrivializationAtlas (globalSiteRestrictedTrivialization d y i) :=
  ⟨⟨globalSiteLineTrivialization d y i, inferInstance, rfl⟩⟩

instance globalSitePulledLocalTrivialization_memAtlas (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) : MemTrivializationAtlas (globalSitePulledLocalTrivialization d y b) :=
  ⟨⟨blowupLineTrivialization b, inferInstance, rfl⟩⟩

def globalSiteRestrictedLift (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    GlobalSiteRestrictedTotal d y → GlobalSiteLineTotal d y :=
  Bundle.Pullback.lift (globalLineImageInclusion d y)

def globalSitePulledLocalLift (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    GlobalSitePulledLocalTotal d y → BlowupLineTotal :=
  Bundle.Pullback.lift (globalLineImageCoordinates d y)

end KnotHolonomy.Dots.Development.ImmersedCobordism
