import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10NativeChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10ClosedFourCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11OriginalActualBoundaryPoint

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open GC02 GC03 GC04 GC05 GC06 GC07
universe u

/-- Finite local data in the exact Euclidean model used by PD04 and PD09.
The native supplier below uses only its retained GC07 selected balls. -/
def NativeStarCover (Y : Type u) [TopologicalSpace Y] (U : Set Y) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (s : Finset ι) (V : ι → Set Y),
    (∀ i, IsOpen (V i)) ∧ (⋃ i ∈ s, V i) = U ∧
    ∀ J : Set ι, J.Nonempty → (⋂ i ∈ J, V i).Nonempty →
      ∃ e : OpenPartialHomeomorph (⋂ i ∈ J, V i) (PD04.V 4),
        e.source = univ ∧ (0 : PD04.V 4) ∈ e.target ∧ StarConvex ℝ 0 e.target

section NativeSupplier
variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]

/-- The index is the finite subtype of the SAME selected native centers;
each member is the SAME ball clipped by the original open interior. -/
theorem gc07_native_star_cover (G : FibreTensor (M:=Y) I)
    {F U collar : Set Y} {height : Y → ℝ}
    (Z : GC07Data I 4 G F U collar height) (hU : IsOpen U) :
    NativeStarCover Y U := by
  classical
  let ι := ↥Z.centers
  let V : ι → Set Y := fun i => Z.ball i.val ∩ U
  have openV (i : ι) : IsOpen (V i) := (Z.open_ball i.val).inter hU
  refine ⟨ι,inferInstance,Finset.univ,V,openV,?_,?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
      exact hy.2
    · intro hy
      obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (Z.cover_M hy)
      exact mem_iUnion₂.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,hyi,hy⟩
  · intro J hJ hW
    obtain ⟨i₀,hi₀⟩ := hJ
    let A : Set F := Subtype.val '' J
    have hA : A.Nonempty := ⟨i₀.val,⟨i₀,hi₀,rfl⟩⟩
    have eqW : (⋂ i ∈ J, V i) = (⋂ p ∈ A, Z.ball p) ∩ U := by
      ext y
      simp only [mem_iInter,mem_inter_iff]
      constructor
      · intro h
        refine ⟨?_,(h i₀ hi₀).2⟩
        rintro p ⟨i,hi,rfl⟩
        exact (h i hi).1
      · rintro ⟨h,hu⟩ i hi
        exact ⟨h i.val ⟨i,hi,rfl⟩,hu⟩
    have op : IsOpen (⋂ i ∈ J, V i) :=
      J.toFinite.isOpen_biInter (fun i _ => openV i)
    have inside : (⋂ i ∈ J, V i) ⊆ Z.ball i₀.val := by
      intro y hy
      exact (mem_iInter₂.mp hy i₀ hi₀).1
    have geo : GeodesicBallLaws (m:=4) I G (⋂ i ∈ J, V i) := by
      rw [eqW]
      exact (Z.intersections A hA).2.2
    obtain ⟨e,he⟩ := Z.literal i₀.val
    exact native_subset_euclidean_chart I G e i₀.val.val (Z.ball i₀.val)
      (⋂ i ∈ J, V i) he inside op hW geo
end NativeSupplier

section Closed
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Closed dimension-four branch using the original GC02/GC07 supplier,
with the caller's physical payload retained by that supplier. -/
theorem original_closed_native_star_cover (dim : Module.finrank ℝ E = 4)
    {Physical : Type*} (physical : Physical) : NativeStarCover Y univ := by
  let D := buildGC02 (M:=Y) (B:=Y) 𝓘(ℝ,E) 𝓘(ℝ,E) (Or.inr dim) none physical
  obtain ⟨Z⟩ := original_closed_four_GC07 (Y:=Y) dim physical
  exact gc07_native_star_cover 𝓘(ℝ,E) D.metric Z isOpen_univ
end Closed

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01

private theorem actualNativeAtlasClasses {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩

/-- The original positive-copy interior, covered by the retained native
balls intersected with that exact interior. No boundary point is assumed. -/
theorem original_cap_native_star_cover
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) {Physical : Type*} (physical : Physical) :
    NativeStarCover (ActualAuxiliaryDouble x d n hn)
      (range (actualInteriorInclusion x d n hn)) := by
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let Y := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (actualNativeAtlasClasses W).1
  letI := (actualNativeAtlasClasses W).2.1
  letI := (actualNativeAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨C,γ,hd,C',hB,rad,pull,phys,⟨Z⟩⟩ :=
    build_cap_GC07 x d n hn (GC11.originalBoundaryAxisPoint x d n hn) physical
  exact gc07_native_star_cover DoubleModel
    (buildGC02 DoubleModel BoundaryModel hd (some C) physical).metric Z
      (actualInteriorInclusion_open_range x d n hn)

/-- The same actual original double has the closed four-dimensional
native chart cover. -/
theorem original_double_native_star_cover
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) {Physical : Type*} (physical : Physical) :
    NativeStarCover (ActualAuxiliaryDouble x d n hn) univ := by
  let W := actualGC01Data x d n hn
  letI := W.atlas
  letI := (actualNativeAtlasClasses W).1
  letI := (actualNativeAtlasClasses W).2.1
  letI := (actualNativeAtlasClasses W).2.2
  exact original_closed_native_star_cover (E:=DoubleCoordinates)
    (Y:=ActualAuxiliaryDouble x d n hn)
    (by simp [DoubleCoordinates,Module.finrank_prod]) physical

#print axioms gc07_native_star_cover
#print axioms original_closed_native_star_cover
#print axioms original_cap_native_star_cover
#print axioms original_double_native_star_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
