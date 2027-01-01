import P009RelativeNative
import P009SupportedPacket

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial BigOperators Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009SupportedPacket
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable {Y : Type} [TopologicalSpace Y]

instance subsetSingularInclusion_mono (B : Set Y) : Mono (subsetSingularInclusion B) :=
  inferInstanceAs (Mono (TopPair.toSSetPair.obj (TopPair.ofSubset (X:=TopCat.of Y) B)).hom)

theorem subsetBoundaryAffineClosed (B : Set Y) (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) : AffineClosed (boundarySpecies (subsetSingularInclusion B) K) := by
  change AffineClosed ((K.preimage (subsetSingularInclusion B)).image (subsetSingularInclusion B))
  rw [subset_boundary_species_eq]
  exact supported_affine_closed K hK B

theorem subsetBoundarySmallPacket (B : Set Y) (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) :
    SmallApproximationPacket (boundarySpecies (subsetSingularInclusion B) K)
      (subsetBoundaryAffineClosed B K hK)
      (subdivisionPacket _ (subsetBoundaryAffineClosed B K hK)) :=
  smallApproximationPacket _ _ _

theorem subset_relative_quasiIso (B : Set Y) (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) (P : SubdivisionPacket K hK) (AK : SmallApproximationPacket K hK P)
    {m : ℕ} (U : Fin m → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (nativeRelativeAugmentation (subsetSingularInclusion B) K U) :=
  nativeRelativeAugmentation_quasiIso (subsetSingularInclusion B) K U hK
    (subsetBoundaryAffineClosed B K hK) P (subdivisionPacket _ (subsetBoundaryAffineClosed B K hK))
    AK (subsetBoundarySmallPacket B K hK) hU hcov

theorem ordinary_relative_quasiIso (B : Set Y)
    {m : ℕ} (U : Fin m → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (nativeOrdinaryRelativeAugmentation (subsetSingularInclusion B) U) := by
  letI := subset_relative_quasiIso B (⊤ : (Singular (Y:=Y)).Subcomplex)
    ordinary_affine_closed (subdivisionPacket _ ordinary_affine_closed) ordinarySmallPacket U hU hcov
  unfold nativeOrdinaryRelativeAugmentation
  infer_instance

theorem native_relative_quasiIso (A : NativeAtlasData Y) (B : Set Y)
    {m : ℕ} (U : Fin m → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (nativeRelativeAugmentation (subsetSingularInclusion B) (nativeSingular A) U) :=
  subset_relative_quasiIso B (nativeSingular A) (native_affine_closed SC20.actual AD01Data.actual A)
    (AD02Data.actual.native A) (AD03Data.actual.native A) U hU hcov

theorem smooth_relative_quasiIso
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] (B : Set Y)
    {m : ℕ} (U : Fin m → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (nativeRelativeAugmentation (subsetSingularInclusion B)
      (smoothSingularSubcomplex (Y:=Y) I) U) :=
  subset_relative_quasiIso B (smoothSingularSubcomplex (Y:=Y) I)
    (smooth_affine_closed (Y:=Y) I SC20.actual AD01Data.actual)
    (AD02Data.actual.smooth (Y:=Y) I) (AD03Data.actual.smooth (Y:=Y) I) U hU hcov

def filledSmoothRelativeAugmentation (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n)) :
    nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn) U ⟶ filledSmoothRelativeQChains x d n hn :=
  nativeRelativeAugmentation (subsetSingularInclusion (filledBoundary x d n hn))
    (filledSmoothSingular x d n hn) U

theorem filled_smooth_relative_quasiIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (filledSmoothRelativeAugmentation x d n hn U) := by
  letI := capFilledChartedSpace x d n hn
  exact smooth_relative_quasiIso (𝓡∂ 4) (filledBoundary x d n hn) U hU hcov

def filledOrdinaryRelativeAugmentation (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n)) :
    nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U ⟶ filledRelativeQChains x d n hn :=
  nativeOrdinaryRelativeAugmentation (subsetSingularInclusion (filledBoundary x d n hn)) U

theorem filled_ordinary_relative_quasiIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (filledOrdinaryRelativeAugmentation x d n hn U) :=
  ordinary_relative_quasiIso (filledBoundary x d n hn) U hU hcov

def filledSmoothRelativeHomologyIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ) :
    (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn) U).homology q ≅
        (filledSmoothRelativeQChains x d n hn).homology q := by
  letI := filled_smooth_relative_quasiIso x d n hn U hU hcov
  exact isoOfQuasiIsoAt (filledSmoothRelativeAugmentation x d n hn U) q

def filledOrdinaryRelativeHomologyIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ) :
    (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U).homology q ≅
        (filledRelativeQChains x d n hn).homology q := by
  letI := filled_ordinary_relative_quasiIso x d n hn U hU hcov
  exact isoOfQuasiIsoAt (filledOrdinaryRelativeAugmentation x d n hn U) q

theorem filledSmoothRelativeAugmentation_π (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n)) :
    relativeTotalπ U (boundaryLE (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn)) ≫ filledSmoothRelativeAugmentation x d n hn U =
      speciesFullAugmentation (filledSmoothSingular x d n hn) U ≫
        (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff :=
  nativeRelativeAugmentation_π _ _ _

#print axioms ordinary_relative_quasiIso
#print axioms native_relative_quasiIso
#print axioms filled_smooth_relative_quasiIso
#print axioms filled_ordinary_relative_quasiIso
#print axioms filledSmoothRelativeAugmentation_π

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
