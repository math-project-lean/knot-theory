import P009Augmentation
import P009Applications
import P009RelativeApplications
import P009SupportSums
import P009RelativeWitnesses
import P009RelativeHorizontal
import P009RelativeSupportFamily
import P009RelativeSupportIdentity
import P009RelativeTotalSums
import P009RelativeSmallWitnesses

/-! Original P009 / C0306-261 / AD05.

The data below collects proved results on the original rational, unnormalized
species, finite ordered intersections, signed total and original pair quotients.
No conclusion of AD05 is an input to its actual constructor.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial BigOperators Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Augmentation P009Applications P009Relative
open P009SupportedPacket
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

/-- The whole original AD05 certificate, on its fixed original AD03 input. -/
structure AD05Data : Prop where
  originalAD03 : AD03Data SC20.actual AD01Data.actual AD02Data.actual
  horizontal : ∀ {Y : Type} [TopologicalSpace Y]
    (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y),
    (∀ q, actualHorizontalHomotopy K U 0 q ≫ actualHorizontalBoundary K U 0 q = 𝟙 _) ∧
    (∀ p q, actualHorizontalHomotopy K U (p+1) q ≫ actualHorizontalBoundary K U (p+1) q +
      actualHorizontalBoundary K U p q ≫ actualHorizontalHomotopy K U p q = 𝟙 _) ∧
    (∀ B p q, actualOrderedSupportForget K U B p q ≫ actualHorizontalHomotopy K U p q =
      actualOrderedSupportHomotopy K U B p q ≫ actualOrderedSupportForget K U B (p+1) q)
  smallEquivalence : ∀ {Y : Type} [TopologicalSpace Y]
    (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y),
      QuasiIso (actualTotalToSmall K U)
  relativeHorizontal : ∀ {Y : Type} [TopologicalSpace Y]
    (K L : (Singular (Y:=Y)).Subcomplex) (h : K ≤ L)
    {m : ℕ} (U : Fin m → Set Y),
      (∀ q, relativeHorizontalHomotopy U h 0 q ≫ P009Relative.relativeHorizontal U h 0 q = 𝟙 _) ∧
      (∀ p q, relativeHorizontalHomotopy U h (p+1) q ≫ P009Relative.relativeHorizontal U h (p+1) q +
        P009Relative.relativeHorizontal U h p q ≫ relativeHorizontalHomotopy U h p q = 𝟙 _)
  supportFamilyRows : ∀ {Y : Type} [TopologicalSpace Y]
    (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y)
    {J : Type} (t : Finset J) (B : J → Set Y) (p q : ℕ),
      (rowInclusion U (supportFamilySpecies_le K t B) p q).hom.range =
        ⨆ j : {j // j ∈ t}, (actualOrderedSupportForget K U (B j.val) p q).hom.range
  supportFamilyTotals : ∀ {Y : Type} [TopologicalSpace Y]
    (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y)
    {J : Type} (t : Finset J) (B : J → Set Y) (q : ℕ),
      (totalInclusionLinear U (supportFamilySpecies_le K t B) q).range =
        ⨆ j : {j // j ∈ t}, (actualTotalSupportForget K U (B j.val) q).range
  smallCycles : ∀ {Y : Type} [TopologicalSpace Y]
    (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y)
    (q : ℕ) (c : (chains (smallSpecies K U)).X q),
      ((chains (smallSpecies K U)).d q (q-1)).hom c = 0 →
      ∃ z : actualTotal K U q, actualTotalCycle K U q z ∧ actualTotalE K U q z = c
  smallFillings : ∀ {Y : Type} [TopologicalSpace Y]
    (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y)
    (q : ℕ) (z : actualTotal K U q), actualTotalCycle K U q z →
    ∀ b : (chains (smallSpecies K U)).X (q+1),
      ((chains (smallSpecies K U)).d (q+1) q).hom b = actualTotalE K U q z →
      ∃ a : actualTotal K U (q+1), actualTotalD K U q a = z ∧ actualTotalE K U (q+1) a = b
  relativeSmallCycles : ∀ {Y : Type} [TopologicalSpace Y]
    (K L : (Singular (Y:=Y)).Subcomplex) (h : K ≤ L)
    {m : ℕ} (U : Fin m → Set Y) (q : ℕ)
    (c : ((smallPair U h).chainComplex rationalCoeff).X q),
      (((smallPair U h).chainComplex rationalCoeff).d q (q-1)).hom c = 0 →
      ∃ z : (relativeTotal U h).X q,
        ((relativeTotal U h).d q (q-1)).hom z = 0 ∧
        ((relativeAugmentation U h).f q).hom z = c
  relativeSmallFillings : ∀ {Y : Type} [TopologicalSpace Y]
    (K L : (Singular (Y:=Y)).Subcomplex) (h : K ≤ L)
    {m : ℕ} (U : Fin m → Set Y) (q : ℕ) (z : (relativeTotal U h).X q),
      ((relativeTotal U h).d q (q-1)).hom z = 0 →
      ∀ b : ((smallPair U h).chainComplex rationalCoeff).X (q+1),
        (((smallPair U h).chainComplex rationalCoeff).d (q+1) q).hom b =
          ((relativeAugmentation U h).f q).hom z →
        ∃ a : (relativeTotal U h).X (q+1),
          ((relativeTotal U h).d (q+1) q).hom a = z ∧
          ((relativeAugmentation U h).f (q+1)).hom a = b
  ordinaryAbsolute : ∀ {Y : Type} [TopologicalSpace Y] {m : ℕ} (U : Fin m → Set Y),
    (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) → QuasiIso (ordinaryFullAugmentation U)
  nativeAbsolute : ∀ {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y)
    {m : ℕ} (U : Fin m → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
      QuasiIso (speciesFullAugmentation (nativeSingular A) U)
  ordinaryRelative : ∀ {Y : Type} [TopologicalSpace Y] (B : Set Y)
    {m : ℕ} (U : Fin m → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
      QuasiIso (nativeOrdinaryRelativeAugmentation (subsetSingularInclusion B) U)
  nativeRelative : ∀ {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y) (B : Set Y)
    {m : ℕ} (U : Fin m → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
      QuasiIso (nativeRelativeAugmentation (subsetSingularInclusion B) (nativeSingular A) U)
  filledSmoothAbsolute : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n)),
      (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
        QuasiIso (speciesFullAugmentation (filledSmoothSingular x d n hn) U)
  filledSmoothRelative : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n)),
      (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
        QuasiIso (filledSmoothRelativeAugmentation x d n hn U)
  filledOrdinaryRelative : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n)),
      (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
        QuasiIso (filledOrdinaryRelativeAugmentation x d n hn U)
  originalSmoothQuotient : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n)),
      relativeTotalπ U (boundaryLE (subsetSingularInclusion (filledBoundary x d n hn))
        (filledSmoothSingular x d n hn)) ≫ filledSmoothRelativeAugmentation x d n hn U =
        speciesFullAugmentation (filledSmoothSingular x d n hn) U ≫
          (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff

namespace AD05Data

theorem actual : AD05Data where
  originalAD03 := AD03Data.actual
  horizontal := by
    intro Y _ K m U
    exact actual_finite_horizontal_packet K U
  smallEquivalence := by
    intro Y _ K m U
    exact actualTotalToSmall_quasiIso K U
  relativeHorizontal := by
    intro Y _ K L h m U
    exact ⟨relative_augmented_horizontal_contraction U h, relative_horizontal_contraction U h⟩
  supportFamilyRows := by
    intro Y _ K m U J t B p q
    exact original_supportFamily_row_image U K t B p q
  supportFamilyTotals := by
    intro Y _ K m U J t B q
    exact original_supportFamily_total_image U K t B q
  smallCycles := by
    intro Y _ K m U
    exact actual_cycle_onto K U
  smallFillings := by
    intro Y _ K m U
    exact actual_filling_injection K U
  relativeSmallCycles := by
    intro Y _ K L h m U
    exact relative_small_cycle_lift_exact U h
  relativeSmallFillings := by
    intro Y _ K L h m U
    exact relative_small_filling_lift_exact U h
  ordinaryAbsolute := ordinary_full_quasiIso
  nativeAbsolute := native_full_quasiIso
  ordinaryRelative := ordinary_relative_quasiIso
  nativeRelative := native_relative_quasiIso
  filledSmoothAbsolute := filled_smooth_full_quasiIso
  filledSmoothRelative := filled_smooth_relative_quasiIso
  filledOrdinaryRelative := filled_ordinary_relative_quasiIso
  originalSmoothQuotient := filledSmoothRelativeAugmentation_π

end AD05Data

namespace AD05

def smallHomologyIso {Y : Type} [TopologicalSpace Y]
    (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y) (q : ℕ) :
    (actualTotalChain K U).homology q ≅ (chains (smallSpecies K U)).homology q :=
  actualAugmentationHomologyIso K U q

def smoothRelativeHomologyIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ) :
    (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn) U).homology q ≅
      (filledSmoothRelativeQChains x d n hn).homology q :=
  filledSmoothRelativeHomologyIso x d n hn U hU hcov q

def ordinaryRelativeHomologyIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ) :
    (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U).homology q ≅
      (filledRelativeQChains x d n hn).homology q :=
  filledOrdinaryRelativeHomologyIso x d n hn U hU hcov q

theorem original_complete : AD05Data := AD05Data.actual

end AD05

end KnotHolonomy.ContractRevision20261117.SourceForward0306
