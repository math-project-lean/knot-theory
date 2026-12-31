import KnotHolonomy.ProofExecution20261021.Task0304ActualOriginalW0CompactCoreComparison
import KnotHolonomy.ProofExecution20261021.Task0304SameOneCompactCoreClass
import Batteries.Tactic.OpenPrivate

/-! A relative class for one already selected collar and its literal half-core.
The global core class and its normalized point quotients are constructed from
that exact core, then transported through the actual relative H3 isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Manifold ContDiff _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

open private collarHalfNeighborhood actual_collar_half_core_strong_retract
  m766CoeffQ m766ActualULiftQ_left_h2_h3_of_actualHomotopyRetraction
  m766ActualULiftQComparison m766RelativeChains m766RelativeChains_projection
  from KnotHolonomy.ProofExecution20261021.Task0304ActualOriginalW0CompactCoreComparison

namespace KnotHolonomy.ProofExecution20261021.Task0304SameCollarRelativeClass

/-- The literal complement of the half-collar has one relative boundary class
with a nonzero actual normalized puncture germ at each of its points. -/
theorem same_collar_relative_class_with_all_core_germs :
  ∀ {W0 : Type u} [TopologicalSpace W0] [T2Space W0] [CompactSpace W0]
    [ChartedSpace (EuclideanHalfSpace 3) W0] [IsManifold (𝓡∂ 3) ∞ W0]
    (e : (Plane × Plane) ≃L[ℝ] E4)
    (incl0 : W0 → E4)
    (hIncl : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl0)
    (hRank : ∀ z : W0, Function.Injective
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z))
    (alpha0 : W0 → (E4 →L[ℝ] ℝ))
    (hAlpha : Continuous alpha0) (hAlphaNZ : ∀ z : W0, alpha0 z ≠ 0)
    (hAnn : ∀ z : W0, (alpha0 z).comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z) = 0)
    (Sigma : Type u) [TopologicalSpace Sigma]
    (rho : ℝ) (hRho : 0 < rho) (V : Set W0) (hV : IsOpen V),
  let A : Set W0 := ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0
  ∀ (b : Sigma ≃ₜ ↥A)
    (C : (Sigma × ↥(Set.Ico (0 : ℝ) rho)) ≃ₜ ↥V)
    (hC0 : ∀ p : Sigma,
      (C (p,⟨0,le_rfl,hRho⟩)).val = (b p).val),
  let Ua : Set W0 :=
    (fun z : Sigma × ↥(Set.Ico (0 : ℝ) rho) => (C z).val) ''
      {z | z.2.val < rho / 2}
  let K : Set W0 := Uaᶜ
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let PA := actualSingularPair W0 A
  let Pq : W0 → SSetPair.{u} := fun q => actualSingularPair W0 ({q}ᶜ)
  let H3A : ModuleCat.{u} ℚ :=
    (PA.chainComplex (C := ModuleCat.{u} ℚ) R).homology (C := ModuleCat.{u} ℚ) 3
  IsOpen Ua ∧ IsCompact K ∧ A ⊆ Ua ∧
    K ⊆ ModelWithCorners.interior («I» := (𝓡∂ 3)) W0 ∧
    ∃ xi : H3A,
      ∃ rA : ∀ (q : W0), q ∈ K →
          (PA.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
            (Pq q).chainComplex (C := ModuleCat.{u} ℚ) R),
        (∀ (q : W0) (hq : q ∈ K),
          PA.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rA q hq =
            (Pq q).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
        (∀ (q : W0) (hq : q ∈ K),
          (HomologicalComplex.homologyMap (rA q hq) 3).hom xi ≠ 0) := by
  classical
  intro W0 _ _ _ _ _ e incl0 hIncl hRank alpha0 hAlpha hAlphaNZ hAnn
    Sigma _ rho hRho V hV A b C hC0 Ua K R PA Pq H3A
  obtain ⟨hAua,hUaOpen,hCoreCompact,retr,hRetr,Hcollar,hFixed⟩ :=
    actual_collar_half_core_strong_retract rho hRho A V hV b C hC0
  have hKInterior : K ⊆ ModelWithCorners.interior («I» := (𝓡∂ 3)) W0 := by
    intro q hq
    have hnot : q ∉ A := by
      intro hqA
      exact hq (hAua hqA)
    have hmem : q ∈ Aᶜ := hnot
    simpa only [A,ModelWithCorners.compl_boundary] using hmem
  obtain ⟨hLeft2,hLeft3⟩ :=
    m766ActualULiftQ_left_h2_h3_of_actualHomotopyRetraction
      W0 A Ua hAua retr hRetr Hcollar
  obtain ⟨J,hPi,hJ3,hLeft2',hDelta⟩ :=
    m766ActualULiftQComparison W0 A Ua hAua hLeft2 hLeft3
  have hCoreRaw :=
    KnotHolonomy.ProofExecution20261021.Task0304SameOneCompactCoreClass.same_one_compact_interior_positive_chart_class
      e incl0 hIncl hRank alpha0 hAlpha hAlphaNZ hAnn K hCoreCompact hKInterior
  dsimp only at hCoreRaw
  obtain ⟨n,Ki,ei,ci,ri,hUnion,hKi,hSource,hRadius,hImage,hTarget,hTransition,
    rX,hrX,eta,hEta⟩ := hCoreRaw
  let CoreData : Set W0 → Prop := fun U =>
    ∃ etaU : ((actualSingularPair W0 U).chainComplex
        (C := ModuleCat.{u} ℚ) R).homology (C := ModuleCat.{u} ℚ) 3,
      ∃ rU : ∀ (q : W0), q ∈ K →
          ((actualSingularPair W0 U).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
            (Pq q).chainComplex (C := ModuleCat.{u} ℚ) R),
        (∀ (q : W0) (hq : q ∈ K),
          (actualSingularPair W0 U).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫
              rU q hq = (Pq q).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
        (∀ (q : W0) (hq : q ∈ K),
          (HomologicalComplex.homologyMap (rU q hq) 3).hom etaU ≠ 0)
  have hCoreKc : CoreData Kᶜ := by
    refine ⟨eta,(fun q hq => rX {q} K (Set.singleton_subset_iff.mpr hq)),?_,?_⟩
    · intro q hq
      exact hrX {q} K (Set.singleton_subset_iff.mpr hq)
    · intro q hq
      exact hEta q hq
  have hKc : Kᶜ = Ua := compl_compl Ua
  have hCoreUa : CoreData Ua := Eq.mp (congrArg CoreData hKc) hCoreKc
  obtain ⟨etaU,rU,hrU,hEtaU⟩ := hCoreUa
  letI : IsIso (HomologicalComplex.homologyMap J 3) := hJ3
  let E := (asIso (HomologicalComplex.homologyMap J 3)).toLinearEquiv
  let xi : H3A := E.symm etaU
  have hJxi : (HomologicalComplex.homologyMap J 3).hom xi = etaU :=
    E.apply_symm_apply etaU
  have hApuncture : ∀ (q : W0), q ∈ K → A ⊆ ({q}ᶜ : Set W0) := by
    intro q hq a ha hsingle
    have haq : a = q := Set.mem_singleton_iff.mp hsingle
    subst a
    exact hq (hAua ha)
  let rA : ∀ (q : W0), q ∈ K →
      (PA.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
        (Pq q).chainComplex (C := ModuleCat.{u} ℚ) R) :=
    fun q hq => m766RelativeChains W0 A ({q}ᶜ) (hApuncture q hq) R
  have hrA : ∀ (q : W0) (hq : q ∈ K),
      PA.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rA q hq =
        (Pq q).chainComplexπ (C := ModuleCat.{u} ℚ) R := by
    intro q hq
    exact m766RelativeChains_projection W0 A ({q}ᶜ) (hApuncture q hq) R
  have hFactor : ∀ (q : W0) (hq : q ∈ K), rA q hq = J ≫ rU q hq := by
    intro q hq
    apply (cancel_epi (PA.chainComplexπ (C := ModuleCat.{u} ℚ) R)).1
    rw [← Category.assoc,hPi,hrU q hq,hrA q hq]
  have hGerm : ∀ (q : W0) (hq : q ∈ K),
      (HomologicalComplex.homologyMap (rA q hq) 3).hom xi =
        (HomologicalComplex.homologyMap (rU q hq) 3).hom etaU := by
    intro q hq
    rw [hFactor q hq,HomologicalComplex.homologyMap_comp]
    change (HomologicalComplex.homologyMap (rU q hq) 3).hom
        ((HomologicalComplex.homologyMap J 3).hom xi) = _
    rw [hJxi]
  refine ⟨hUaOpen,hCoreCompact,hAua,hKInterior,xi,rA,hrA,?_⟩
  intro q hq
  rw [hGerm q hq]
  exact hEtaU q hq

end KnotHolonomy.ProofExecution20261021.Task0304SameCollarRelativeClass
