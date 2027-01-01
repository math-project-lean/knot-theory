import P009RelativeApplications

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059 P009Applications
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable {Y : Type} [TopologicalSpace Y] {A : SSet}

theorem nativeTopRelativeChainIso_π (f : A ⟶ Singular (Y:=Y)) [Mono f] :
    ((SSetPair.of f).restrict ⊤).chainComplexπ rationalCoeff ≫ (nativeTopRelativeChainIso f).hom =
      ordinaryTopChainIso.hom ≫ (SSetPair.of f).chainComplexπ rationalCoeff :=
  (SSetPair.chainComplexπ_naturality rationalCoeff (nativeTopPairIso f).hom).symm

theorem nativeOrdinaryRelativeAugmentation_π (f : A ⟶ Singular (Y:=Y)) [Mono f]
    {m : ℕ} (U : Fin m → Set Y) :
    relativeTotalπ U (boundaryLE f ⊤) ≫ nativeOrdinaryRelativeAugmentation f U =
      ordinaryFullAugmentation U ≫ (SSetPair.of f).chainComplexπ rationalCoeff := by
  unfold nativeOrdinaryRelativeAugmentation ordinaryFullAugmentation
  rw [← Category.assoc, nativeRelativeAugmentation_π, Category.assoc,
    nativeTopRelativeChainIso_π, ← Category.assoc]

theorem filledOrdinaryRelativeAugmentation_π (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n)) :
    relativeTotalπ U (boundaryLE (subsetSingularInclusion (filledBoundary x d n hn)) ⊤) ≫
      filledOrdinaryRelativeAugmentation x d n hn U =
        ordinaryFullAugmentation U ≫
          (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff :=
  nativeOrdinaryRelativeAugmentation_π _ _

theorem filled_smooth_relative_cycle_lift (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (q : ℕ) (c : (filledSmoothRelativeQChains x d n hn).X q)
    (hc : ((filledSmoothRelativeQChains x d n hn).d q (q-1)).hom c = 0) :
    ∃ z : (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn) U).X q,
      ((nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
        (filledSmoothSingular x d n hn) U).d q (q-1)).hom z = 0 ∧
      ∃ b : (filledSmoothRelativeQChains x d n hn).X (q+1),
        c - ((filledSmoothRelativeAugmentation x d n hn U).f q).hom z =
          ((filledSmoothRelativeQChains x d n hn).d (q+1) q).hom b := by
  letI := filled_smooth_relative_quasiIso x d n hn U hU hcov
  exact P009Bridge.cycle_lift_of_quasiIso (filledSmoothRelativeAugmentation x d n hn U) q c hc

theorem filled_smooth_relative_filling_lift (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (q : ℕ) (z : (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn) U).X q)
    (hz : ((nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn) U).d q (q-1)).hom z = 0)
    (b : (filledSmoothRelativeQChains x d n hn).X (q+1))
    (hb : ((filledSmoothRelativeQChains x d n hn).d (q+1) q).hom b =
      ((filledSmoothRelativeAugmentation x d n hn U).f q).hom z) :
    ∃ a : (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn) U).X (q+1),
      ((nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
        (filledSmoothSingular x d n hn) U).d (q+1) q).hom a = z := by
  letI := filled_smooth_relative_quasiIso x d n hn U hU hcov
  exact P009Bridge.filling_lift_of_quasiIso (filledSmoothRelativeAugmentation x d n hn U) q z hz b hb

theorem filled_ordinary_relative_cycle_lift (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (q : ℕ) (c : (filledRelativeQChains x d n hn).X q)
    (hc : ((filledRelativeQChains x d n hn).d q (q-1)).hom c = 0) :
    ∃ z : (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn)) ⊤ U).X q,
      ((nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn)) ⊤ U).d q (q-1)).hom z = 0 ∧
      ∃ b : (filledRelativeQChains x d n hn).X (q+1),
        c - ((filledOrdinaryRelativeAugmentation x d n hn U).f q).hom z =
          ((filledRelativeQChains x d n hn).d (q+1) q).hom b := by
  letI := filled_ordinary_relative_quasiIso x d n hn U hU hcov
  exact P009Bridge.cycle_lift_of_quasiIso (filledOrdinaryRelativeAugmentation x d n hn U) q c hc

theorem filled_ordinary_relative_filling_lift (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (q : ℕ) (z : (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn)) ⊤ U).X q)
    (hz : ((nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn)) ⊤ U).d q (q-1)).hom z = 0)
    (b : (filledRelativeQChains x d n hn).X (q+1))
    (hb : ((filledRelativeQChains x d n hn).d (q+1) q).hom b =
      ((filledOrdinaryRelativeAugmentation x d n hn U).f q).hom z) :
    ∃ a : (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn)) ⊤ U).X (q+1),
      ((nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn)) ⊤ U).d (q+1) q).hom a = z := by
  letI := filled_ordinary_relative_quasiIso x d n hn U hU hcov
  exact P009Bridge.filling_lift_of_quasiIso (filledOrdinaryRelativeAugmentation x d n hn U) q z hz b hb

#print axioms nativeOrdinaryRelativeAugmentation_π
#print axioms filled_smooth_relative_cycle_lift
#print axioms filled_smooth_relative_filling_lift
#print axioms filled_ordinary_relative_cycle_lift
#print axioms filled_ordinary_relative_filling_lift

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
