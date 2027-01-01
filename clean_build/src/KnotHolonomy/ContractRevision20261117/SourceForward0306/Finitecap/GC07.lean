import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ClosedSurfaceCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalCapClippedCover
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC02 GC03
variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]
structure GC07Data (m : ℕ) (G : FibreTensor (M:=Y) I) (F M collar : Set Y) (height : Y → ℝ) where
  centers : Finset F
  ball : F → Set Y
  literal : ∀ p, ∃ e : GC07.OrdinaryChart (M:=Y) I m, GC07.IsNativeBallAt I G e p.val (ball p)
  open_ball : ∀ p, IsOpen (ball p)
  contains_center : ∀ p : F, p.val ∈ ball p
  closure_inside : ∀ p : F, p.val ∈ M → closure (ball p) ⊆ M
  closure_collar : ∀ p : F, p.val ∉ M → closure (ball p) ⊆ collar
  cover_F : F ⊆ ⋃ p ∈ centers, ball p
  cover_M : M ⊆ ⋃ p ∈ centers, ball p
  intersections : ∀ J : Set F, J.Nonempty → let U := ⋂ p ∈ J, ball p
    GC07.GeodesicBallLaws (m:=m) I G U ∧ GC07.GeodesicBallLaws (m:=m) I G (U ∩ F) ∧
    GC07.GeodesicBallLaws (m:=m) I G (U ∩ M)
  boundary_height : ∀ J : Set F, ∀ p ∈ J, p.val ∉ M → ∀ c : ℝ → Y, GC07.NativeGeo (m:=m) I G c →
    MapsTo c (Icc 0 1) (⋂ q ∈ J,ball q) → ∀ t ∈ Icc (0:ℝ) 1,
    height (c t) = (1-t)*height (c 0)+t*height (c 1) ∧ (c 0 ∈ M → c 1 ∈ M → 0 < height (c t))
namespace GC07
theorem build_closed_GC07 {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
    (dim : Module.finrank ℝ E = 2) {P : Type*} (physical : P) :
    let D := buildGC02 (M:=Y) (B:=Y) 𝓘(ℝ,E) 𝓘(ℝ,E) (Or.inl dim) none physical
    Nonempty (GC07Data 𝓘(ℝ,E) 2 D.metric univ univ ∅ (fun _ => 0)) := by
  intro D
  obtain ⟨e,S,a,_,_,balls,cover,inter⟩ := closed_surface_finite_cover (Y:=Y) dim physical
  exact ⟨⟨a,S,fun p => ⟨_,(balls p).1⟩,fun p => (balls p).2.1,fun p => (balls p).2.2,
    fun _ _ => subset_univ _,fun _ h => (h (mem_univ _)).elim,cover,cover,
    fun J hj => ⟨inter J hj,by simpa using inter J hj,by simpa using inter J hj⟩,
    fun _ p _ hp => (hp (mem_univ _)).elim⟩⟩
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

private theorem restrictedConsumerAtlasClasses {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _, hK, hT, _⟩ := H
  exact ⟨hA,hK,hT⟩

theorem build_cap_GC07
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (b₀ : actualBoundary x d n hn) {Physical : Type*} (gphysical : Physical) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (restrictedConsumerAtlasClasses W).1
    letI := (restrictedConsumerAtlasClasses W).2.1
    letI := (restrictedConsumerAtlasClasses W).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    ∃ (C : SignedProductCollarData (M := M) (B := B) DoubleModel BoundaryModel)
      (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
      (hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4),
      let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical

      ∃ (C' : SignedProductCollarData (M := M) (B := B) DoubleModel BoundaryModel)
        (hB : FibreTensor (M := B) BoundaryModel),
        C'.radius = C.radius / 2 ∧
        (∀ q ∈ C'.toProduct.source, D.metric q = genericSignedCollarProductPullback DoubleModel BoundaryModel C'.toProduct hB q) ∧
        D.retainedPhysical = gphysical ∧ Nonempty (GC07Data DoubleModel 4 D.metric
          (range (inclusion B true)) (range (actualInteriorInclusion x d n hn)) C'.toProduct.source
          (fun y => (C'.toProduct y).2)) := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (restrictedConsumerAtlasClasses W).1
  letI := (restrictedConsumerAtlasClasses W).2.1
  letI := (restrictedConsumerAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  classical
  obtain ⟨C,γ,hd,C',hB,h0,rad,src,tar,read,inv,fin,pull,phys,L,S,a,balls,cover,inter⟩ :=
    originalCap_full_clipped_cover x d n hn b₀ gphysical
  let F := range (inclusion B true)
  let U := range (actualInteriorInclusion x d n hn)
  have uf : U ⊆ F := by rintro _ ⟨z,rfl⟩; exact ⟨z.val,rfl⟩
  refine ⟨C,γ,hd,C',hB,rad,pull,phys,⟨⟨a,S,fun p => ⟨_,(balls p).1⟩,fun p => (balls p).2.1,
    fun p => (balls p).2.2.1,fun p => (balls p).2.2.2.1,?_,cover,uf.trans cover,?_,?_⟩⟩⟩
  · exact fun p hp q hq => ((balls p).2.2.2.2 hp hq).1
  · intro j hj; exact ⟨(inter j hj).1,(inter j hj).2.1,(inter j hj).2.2.1⟩
  · intro j p hp; exact (inter j ⟨p,hp⟩).2.2.2 p hp
#print axioms build_closed_GC07
#print axioms build_cap_GC07
end GC07
end KnotHolonomy.ContractRevision20261117.SourceForward0306
