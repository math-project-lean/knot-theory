import SC25SupportChartBox

/-! Literal support pairs and their original restriction maps. The native
ordinary and admissible quotients are connected by actual pair isomorphisms. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace
open SC20Actual P013Local P009Applications P022SelectedSupport

def ordinarySupportedPairIso {Y : Type} [TopologicalSpace Y] (O : Set Y) :
    ordinarySSetPair O ≅ supportedPair (⊤ : (AD02Reentry1015.Singular (Y:=Y)).Subcomplex) O :=
  MorphismProperty.Arrow.isoMk (ordinarySupportIso O)
    (SSet.Subcomplex.topIso (AD02Reentry1015.Singular (Y:=Y))).symm (by ext q s; rfl)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev nativeSupportPair (O : Set (SC01.Filled x d n)) : SSetPair :=
  (ordinarySSetPair O).restrict (filledSmoothSingular x d n hn)

def supportNativeIso (O : Set (SC01.Filled x d n)) :
    nativeSupportPair x d n hn O ≅ supportPair x d n hn O :=
  MorphismProperty.Arrow.isoMk (supportIso (filledSmoothSingular x d n hn) O)
    (Iso.refl _) (by ext q s; rfl)

def nativeSupportComparison (O : Set (SC01.Filled x d n)) :
    nativeSupportPair x d n hn O ⟶ ordinarySSetPair O :=
  (ordinarySSetPair O).restrictι (filledSmoothSingular x d n hn)

theorem supportNative_square (O : Set (SC01.Filled x d n)) :
    nativeSupportComparison x d n hn O ≫ (ordinarySupportedPairIso O).hom =
      (supportNativeIso x d n hn O).hom ≫
        supportedComparison (show filledSmoothSingular x d n hn ≤ ⊤ from le_top) O := by
  apply MorphismProperty.Arrow.Hom.ext <;> ext q s <;> rfl

theorem nativeSupportComparison_chartBox_quasiIso (p : SC01.Filled x d n) (V : Set E4)
    (hopen : IsOpen V) (hconv : Convex ℝ V) (v : V)
    (hV : letI := capFilledChartedSpace x d n hn
      V ⊆ (extChartAt (𝓡∂4) p).target) (a b : Fin 4 → ℝ)
    (hbox : coordinateBox a b ⊆ V) :
    QuasiIso (SSetPair.chainComplexMap
      (nativeSupportComparison x d n hn (chartBox x d n hn p a b)ᶜ) rationalCoeff) := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  let O := (chartBox x d n hn p a b)ᶜ
  letI := filled_chartBox_comparison x d n hn p V hopen hconv v hV a b hbox
  apply (quasiIso_iff_comp_right (F.map (nativeSupportComparison x d n hn O))
    (F.map (ordinarySupportedPairIso O).hom)).mp
  rw [← F.map_comp, supportNative_square, F.map_comp]
  infer_instance

def ordinaryEnlargeMap (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O) :
    TopPair.toSSetPair.obj (filledBoundaryPair x d n hn) ⟶ ordinarySSetPair O :=
  TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 (TopCat.of (SC01.Filled x d n))) hBO)

def smoothEnlargeMap (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O) :
    filledSmoothBoundaryPair x d n hn ⟶ nativeSupportPair x d n hn O :=
  SSetPair.restrictMap (ordinaryEnlargeMap x d n hn O hBO) (by intro q s hs; exact hs)

theorem enlarged_comparison_square (O : Set (SC01.Filled x d n))
    (hBO : GC01.actualBoundary x d n hn ⊆ O) :
    smoothEnlargeMap x d n hn O hBO ≫ nativeSupportComparison x d n hn O =
      filledSmoothBoundaryInclusion x d n hn ≫ ordinaryEnlargeMap x d n hn O hBO := by
  apply MorphismProperty.Arrow.Hom.ext <;> ext q s <;> rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
