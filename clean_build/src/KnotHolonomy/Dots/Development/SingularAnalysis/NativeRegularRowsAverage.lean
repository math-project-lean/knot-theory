import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCartesianRowsLinearity
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularRowsDeck
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckAverage

/-! Genuine finite operator averaging, with differentiability and exact
original-A deck commutation proved before the weak-test application. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm CompatibleCover
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual Cartesian operator commutes with the normalized finite average
on every smooth test. This is an equality of literal coefficient functions. -/
theorem nativeCartesianRows_regular_average (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) :
    nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
      (regularDeckAverage K hn ell F) =
    regularDeckAverage K hn ell
      (nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F) := by
  let := nativeDeckFintype hn
  let S : nativeTubeSourceOpen K → RealForm := fun x =>
    ∑ c : deckSubgroup n,regularDeckTestAction K ell c F x
  have hS : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ S := by
    apply contMDiff_finsetSum
    intro c _
    exact regularDeckTestAction_contMDiff K ell c F hF
  have hsum : regularDeckAverage K hn ell F = (Fintype.card (deckSubgroup n) : ℝ)⁻¹ • S := rfl
  rw [hsum,nativeCartesianRows_smul K _ _ _ S hS]
  have hd : nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) S =
      fun x => ∑ c : deckSubgroup n,
        regularDeckTestAction K ell c
          (nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F) x := by
    rw [show S = (fun x => ∑ c : deckSubgroup n,regularDeckTestAction K ell c F x) from rfl,
      nativeCartesianRows_finsetSum K _ _ (Finset.univ : Finset (deckSubgroup n))
        (fun c : deckSubgroup n => regularDeckTestAction K ell c F)
        (fun (c : deckSubgroup n) _ => regularDeckTestAction_contMDiff K ell c F hF)]
    funext x
    apply Finset.sum_congr rfl
    intro c _
    exact congrFun (nativeCartesianRows_regular_deck K n ell c c.property A hA F hF) x
  rw [hd]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
