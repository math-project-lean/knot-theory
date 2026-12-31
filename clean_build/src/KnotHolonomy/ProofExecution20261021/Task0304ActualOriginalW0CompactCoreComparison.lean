import KnotHolonomy.ProofExecution20261021.Task0304ActualRecoveredFactoryPositiveAtlas
import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Batteries.Tactic.OpenPrivate

/-! M766 SOURCE ONLY. ONE M619 retained original packet; its SAME W0/csW0/bC.
The actual M500 private collar supplies a compact-core pair comparison.
No global relative class, orientation normalization or native acceptance is claimed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function Filter CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace MeasureTheory MeasureTheory.Measure KnotHolonomy.Unknotting KnotHolonomy.Geometry SurfaceLocalGeometry KnotHolonomy.Handoff20261011.ClassicalGenusComparison KnotHolonomy.Handoff20261011.TargetConvention KnotHolonomy.Handoff20261011.IntegralSingularLoopClass KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace KnotHolonomy.Topology.CircleFundamentalGroup KnotHolonomy.Topology.ComplexLinearLocalWinding KnotHolonomy.Handoff20261011.IntegralHurewiczBackward KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint KnotHolonomy.Unknotting.SphereChart KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle IsManifold
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace BigOperators
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open private actual_positive_page_collar
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas

namespace M766CollarCompactCoreFragment

universe v
open scoped unitInterval

private abbrev CollarRadius (sigma : ℝ) := ↥(Set.Ico (0 : ℝ) sigma)

private def collarHalfNeighborhood
    {W : Type u} {Sigma : Type v}
    [TopologicalSpace W] [TopologicalSpace Sigma]
    (sigma : ℝ) (V : Set W)
    (C : (Sigma × CollarRadius sigma) ≃ₜ V) : Set W :=
  (fun z : Sigma × CollarRadius sigma => (C z).val) ''
    {z | z.2.val < sigma / 2}

/-- Internal collar contraction on the literal small collar and its compact complement.
The compactness/T2 context is retained from the intended fixed-W application.
The radial proof itself uses CompactSpace W only for the compact complement.
-/
private theorem actual_collar_half_core_strong_retract
    {W : Type u} {Sigma : Type v}
    [TopologicalSpace W] [CompactSpace W]
    [TopologicalSpace Sigma]
    (sigma : ℝ) (hSigma : 0 < sigma)
    (A V : Set W) (hV : IsOpen V)
    (b : Sigma ≃ₜ A)
    (C : (Sigma × CollarRadius sigma) ≃ₜ V)
    (hC0 : ∀ p : Sigma,
      (C (p, ⟨0, ⟨le_rfl, hSigma⟩⟩)).val = (b p).val) :
    let Ua := collarHalfNeighborhood sigma V C
    ∃ hAua : A ⊆ Ua,
      IsOpen Ua ∧ IsCompact Uaᶜ ∧
      ∃ retr : C(Ua, A),
        (∀ a : A, retr (ContinuousMap.inclusion hAua a) = a) ∧
        ∃ H : ContinuousMap.Homotopy
            ((ContinuousMap.inclusion hAua).comp retr) (ContinuousMap.id Ua),
          ∀ (t : I) (a : A),
            H (t, ContinuousMap.inclusion hAua a) = ContinuousMap.inclusion hAua a := by
  classical
  let D := Sigma × CollarRadius sigma
  let a : ℝ := sigma / 2
  let J : Set D := {z | z.2.val < a}
  let Ua : Set W := collarHalfNeighborhood sigma V C
  let zero : CollarRadius sigma := ⟨0, ⟨le_rfl, hSigma⟩⟩
  have ha0 : 0 < a := by
    dsimp [a]
    linarith
  have haSigma : a < sigma := by
    dsimp [a]
    linarith
  have hJ : IsOpen J := by
    exact (isOpen_Iio : IsOpen (Set.Iio a)).preimage
      (continuous_subtype_val.comp continuous_snd)
  have hUaOpen : IsOpen Ua := by
    exact (hV.isOpenMap_subtype_val.comp C.isOpenMap) J hJ
  have hUaV : Ua ⊆ V := by
    rintro x ⟨z, hz, rfl⟩
    exact (C z).property
  have hAua : A ⊆ Ua := by
    intro x hx
    obtain ⟨p, hp⟩ := b.surjective ⟨x, hx⟩
    refine ⟨(p, zero), ?_, ?_⟩
    · exact ha0
    · change (C (p, zero)).val = x
      calc
        (C (p, zero)).val = (b p).val := hC0 p
        _ = x := congrArg Subtype.val hp
  have hCoreCompact : IsCompact Uaᶜ := hUaOpen.isClosed_compl.isCompact
  let intoV : C(Ua, V) :=
    { toFun := fun x => ⟨x.val, hUaV x.property⟩
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let q : C(Ua, D) :=
    { toFun := fun x => C.symm (intoV x)
      continuous_toFun := C.symm.continuous.comp intoV.continuous }
  have hqSmall (x : Ua) : (q x).2.val < a := by
    obtain ⟨z, hz, hzx⟩ := x.property
    have hv : intoV x = C z := by
      apply Subtype.ext
      exact hzx.symm
    change (C.symm (intoV x)).2.val < a
    rw [hv, C.symm_apply_apply]
    exact hz
  have hCq (x : Ua) : (C (q x)).val = x.val := by
    change (C (C.symm (intoV x))).val = x.val
    exact congrArg Subtype.val (C.apply_symm_apply (intoV x))
  let incl : C(A, Ua) := ContinuousMap.inclusion hAua
  let retr : C(Ua, A) :=
    { toFun := fun x => b (q x).1
      continuous_toFun := b.continuous.comp (continuous_fst.comp q.continuous) }
  have hqIncl (x : A) : q (incl x) = (b.symm x, zero) := by
    apply C.injective
    apply Subtype.ext
    calc
      (C (q (incl x))).val = x.val := hCq (incl x)
      _ = (b (b.symm x)).val := by rw [b.apply_symm_apply]
      _ = (C (b.symm x, zero)).val := (hC0 (b.symm x)).symm
  have hRetrIncl (x : A) : retr (incl x) = x := by
    change b (q (incl x)).1 = x
    rw [hqIncl x]
    exact b.apply_symm_apply x
  have hScaledBounds (t : I) (x : Ua) :
      0 ≤ (1 - (t : ℝ)) * (q x).2.val ∧
        (1 - (t : ℝ)) * (q x).2.val < a := by
    have hr0 : 0 ≤ (q x).2.val := (q x).2.property.1
    have hc0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have hle : (1 - (t : ℝ)) * (q x).2.val ≤ (q x).2.val := by
      calc
        (1 - (t : ℝ)) * (q x).2.val ≤ 1 * (q x).2.val :=
          mul_le_mul_of_nonneg_right (by linarith [t.property.1]) hr0
        _ = (q x).2.val := one_mul _
    exact ⟨mul_nonneg hc0 hr0, lt_of_le_of_lt hle (hqSmall x)⟩
  have hRadialContinuous : Continuous
      (fun tx : I × Ua => (1 - (tx.1 : ℝ)) * (q tx.2).2.val) := by
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp
        (continuous_snd.comp (q.continuous.comp continuous_snd)))
  let scaledRadius : C(I × Ua, CollarRadius sigma) :=
    { toFun := fun tx =>
        ⟨(1 - (tx.1 : ℝ)) * (q tx.2).2.val,
          ⟨(hScaledBounds tx.1 tx.2).1,
            lt_trans (hScaledBounds tx.1 tx.2).2 haSigma⟩⟩
      continuous_toFun := hRadialContinuous.subtype_mk _ }
  let downMap : C(I × Ua, Ua) :=
    { toFun := fun tx =>
        ⟨(C ((q tx.2).1, scaledRadius tx)).val,
          ⟨((q tx.2).1, scaledRadius tx), (hScaledBounds tx.1 tx.2).2, rfl⟩⟩
      continuous_toFun :=
        (continuous_subtype_val.comp
          (C.continuous.comp
            ((continuous_fst.comp (q.continuous.comp continuous_snd)).prodMk
              scaledRadius.continuous))).subtype_mk _ }
  have hScaledZero (x : Ua) : scaledRadius (0, x) = (q x).2 := by
    apply Subtype.ext
    change (1 - ((0 : I) : ℝ)) * (q x).2.val = (q x).2.val
    simp
  have hScaledOne (x : Ua) : scaledRadius (1, x) = zero := by
    apply Subtype.ext
    change (1 - ((1 : I) : ℝ)) * (q x).2.val = 0
    simp
  have hDownZero (x : Ua) : downMap (0, x) = x := by
    apply Subtype.ext
    change (C ((q x).1, scaledRadius (0, x))).val = x.val
    rw [hScaledZero x]
    exact hCq x
  have hDownOne (x : Ua) : downMap (1, x) = (incl.comp retr) x := by
    apply Subtype.ext
    change (C ((q x).1, scaledRadius (1, x))).val = (b (q x).1).val
    rw [hScaledOne x]
    exact hC0 (q x).1
  have hDownFix (t : I) (x : A) : downMap (t, incl x) = incl x := by
    have hz : scaledRadius (t, incl x) = zero := by
      apply Subtype.ext
      change (1 - (t : ℝ)) * (q (incl x)).2.val = 0
      rw [hqIncl x]
      simp [zero]
    apply Subtype.ext
    change (C ((q (incl x)).1, scaledRadius (t, incl x))).val = x.val
    rw [hz, hqIncl x]
    simpa only [b.apply_symm_apply] using hC0 (b.symm x)
  let down : ContinuousMap.Homotopy (ContinuousMap.id Ua) (incl.comp retr) :=
    { toContinuousMap := downMap
      map_zero_left := hDownZero
      map_one_left := hDownOne }
  change ∃ hAua : A ⊆ Ua,
    IsOpen Ua ∧ IsCompact Uaᶜ ∧
    ∃ retr : C(Ua, A),
      (∀ x : A, retr (ContinuousMap.inclusion hAua x) = x) ∧
      ∃ H : ContinuousMap.Homotopy
          ((ContinuousMap.inclusion hAua).comp retr) (ContinuousMap.id Ua),
        ∀ (t : I) (x : A),
          H (t, ContinuousMap.inclusion hAua x) = ContinuousMap.inclusion hAua x
  refine ⟨hAua, hUaOpen, hCoreCompact, retr, hRetrIncl, down.symm, ?_⟩
  intro t x
  change downMap (unitInterval.symm t, incl x) = incl x
  exact hDownFix (unitInterval.symm t) x

end M766CollarCompactCoreFragment
namespace M766RelativePairIsoFragment

private def m766SubsetMap
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U) :
    TopCat.of ↥A ⟶ TopCat.of ↥U :=
  TopCat.ofHom
    ⟨fun a : ↥A => (⟨a.1, hAU a.2⟩ : ↥U),
      continuous_subtype_val.subtype_mk (fun a : ↥A => hAU a.2)⟩

private theorem m766SubsetMap_comp_inclusion
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U) :
    m766SubsetMap X A U hAU ≫ actualSubsetInclusion X U =
      actualSubsetInclusion X A := by
  ext a
  rfl

private def m766PairMap
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U) :
    actualSingularPair X A ⟶ actualSingularPair X U :=
  SSetPair.homMk
    (TopCat.toSSet.map (m766SubsetMap X A U hAU))
    (𝟙 (TopCat.toSSet.obj (TopCat.of X))) (by
      change
        TopCat.toSSet.map (m766SubsetMap X A U hAU) ≫
            TopCat.toSSet.map (actualSubsetInclusion X U) =
          TopCat.toSSet.map (actualSubsetInclusion X A) ≫
            𝟙 (TopCat.toSSet.obj (TopCat.of X))
      simp only [← Functor.map_comp, m766SubsetMap_comp_inclusion,
        Category.comp_id])

private abbrev m766LeftChains
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ) :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
    (m766SubsetMap X A U hAU)

private abbrev m766RelativeChains
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ) :=
  SSetPair.chainComplexMap (m766PairMap X A U hAU) R

private def m766ShortComplexMap
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplexShortComplex R ⟶
      (actualSingularPair X U).chainComplexShortComplex R :=
  let f := m766PairMap X A U hAU
  ShortComplex.homMk
    (SSet.chainComplexMap f.left R)
    (SSet.chainComplexMap f.right R)
    (SSetPair.chainComplexMap f R)
    (((SSetPair.chainComplexFunctorLeftToRight (ModuleCat.{u} ℚ)).app R).naturality f)
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app R).naturality f)

private theorem m766RelativeChains_projection
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplexπ R ≫ m766RelativeChains X A U hAU R =
      (actualSingularPair X U).chainComplexπ R := by
  let f := m766PairMap X A U hAU
  have hn :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app R).naturality f
  change SSet.chainComplexMap f.right R ≫
      (actualSingularPair X U).chainComplexπ R =
    (actualSingularPair X A).chainComplexπ R ≫
      SSetPair.chainComplexMap f R at hn
  have hr : SSet.chainComplexMap f.right R = 𝟙 _ := by
    change ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _
  rw [hr, Category.id_comp] at hn
  exact hn.symm

/-- Internal comparison for a fixed literal inclusion. The two homology-map
inputs are for the LEFT subtype inclusion, not the desired relative map. -/
private theorem m766RelativeComparison
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ)
    (h2 : IsIso (HomologicalComplex.homologyMap (m766LeftChains X A U hAU R) 2))
    (h3 : IsIso (HomologicalComplex.homologyMap (m766LeftChains X A U hAU R) 3)) :
    ∃ J : (actualSingularPair X A).chainComplex R ⟶
        (actualSingularPair X U).chainComplex R,
      (actualSingularPair X A).chainComplexπ R ≫ J =
        (actualSingularPair X U).chainComplexπ R ∧
      IsIso (HomologicalComplex.homologyMap J 3) ∧
      IsIso (HomologicalComplex.homologyMap (m766LeftChains X A U hAU R) 2) ∧
      HomologicalComplex.homologyMap J 3 ≫
          (actualSingularPair X U).homologyδ R 3 2 =
        (actualSingularPair X A).homologyδ R 3 2 ≫
          HomologicalComplex.homologyMap (m766LeftChains X A U hAU R) 2 := by
  let φ := m766ShortComplexMap X A U hAU R
  let J := m766RelativeChains X A U hAU R
  have hτ1 : φ.τ₁ = m766LeftChains X A U hAU R := rfl
  have hτ2 : φ.τ₂ = 𝟙 _ := by
    change ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _
  have hτ3 : φ.τ₃ = J := rfl
  have hleft2 : IsIso (HomologicalComplex.homologyMap φ.τ₁ 2) := by
    simpa only [hτ1] using h2
  have hleft3 : IsIso (HomologicalComplex.homologyMap φ.τ₁ 3) := by
    simpa only [hτ1] using h3
  have hmid (n : ℕ) : IsIso (HomologicalComplex.homologyMap φ.τ₂ n) := by
    rw [hτ2, HomologicalComplex.homologyMap_id]
    infer_instance
  have hnext : ∀ j, (ComplexShape.down ℕ).Rel 3 j →
      IsIso (HomologicalComplex.homologyMap φ.τ₁ j) := by
    intro j hj
    have heq : j + 1 = 2 + 1 := by
      simpa only [ComplexShape.down_Rel] using hj
    have hj2 : j = 2 := Nat.add_right_cancel heq
    subst j
    exact hleft2
  have hmono : ∀ j, (ComplexShape.down ℕ).Rel 3 j →
      Mono (HomologicalComplex.homologyMap φ.τ₂ j) := by
    intro j _
    letI := hmid j
    infer_instance
  have hepi : Epi (HomologicalComplex.homologyMap φ.τ₁ 3) := by
    letI := hleft3
    infer_instance
  have hJ3 : IsIso (HomologicalComplex.homologyMap J 3) := by
    simpa only [hτ3] using
      (HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃ φ
        ((actualSingularPair X A).shortExact_chainComplexShortComplex R)
        ((actualSingularPair X U).shortExact_chainComplexShortComplex R)
        3 hepi (hmid 3) hnext hmono)
  refine ⟨J, m766RelativeChains_projection X A U hAU R, hJ3, h2, ?_⟩
  have hn :=
    (HomologicalComplex.HomologySequence.δ_naturality φ
      ((actualSingularPair X A).shortExact_chainComplexShortComplex R)
      ((actualSingularPair X U).shortExact_chainComplexShortComplex R)
      (3 : ℕ) (2 : ℕ) (by decide)).symm
  change HomologicalComplex.homologyMap φ.τ₃ 3 ≫
      (actualSingularPair X U).homologyδ R 3 2 =
    (actualSingularPair X A).homologyδ R 3 2 ≫
      HomologicalComplex.homologyMap φ.τ₁ 2 at hn
  simpa only [hτ1, hτ3] using hn

private abbrev m766CoeffQ : ModuleCat.{u} ℚ :=
  ModuleCat.of ℚ (ULift.{u} ℚ)

private theorem m766ActualULiftQComparison
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (h2 : IsIso (HomologicalComplex.homologyMap
      (m766LeftChains X A U hAU m766CoeffQ.{u}) 2))
    (h3 : IsIso (HomologicalComplex.homologyMap
      (m766LeftChains X A U hAU m766CoeffQ.{u}) 3)) :
    ∃ J : (actualSingularPair X A).chainComplex m766CoeffQ.{u} ⟶
        (actualSingularPair X U).chainComplex m766CoeffQ.{u},
      (actualSingularPair X A).chainComplexπ m766CoeffQ.{u} ≫ J =
        (actualSingularPair X U).chainComplexπ m766CoeffQ.{u} ∧
      IsIso (HomologicalComplex.homologyMap J 3) ∧
      IsIso (HomologicalComplex.homologyMap
        (m766LeftChains X A U hAU m766CoeffQ.{u}) 2) ∧
      HomologicalComplex.homologyMap J 3 ≫
          (actualSingularPair X U).homologyδ m766CoeffQ.{u} 3 2 =
        (actualSingularPair X A).homologyδ m766CoeffQ.{u} 3 2 ≫
          HomologicalComplex.homologyMap
            (m766LeftChains X A U hAU m766CoeffQ.{u}) 2 :=
  m766RelativeComparison X A U hAU m766CoeffQ.{u} h2 h3

end M766RelativePairIsoFragment

namespace M766RelativePairIsoFragment

open CategoryTheory AlgebraicTopology

private theorem m766SubsetMap_eq_literalInclusion
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U) :
    m766SubsetMap X A U hAU = TopCat.ofHom (ContinuousMap.inclusion hAU) := by
  ext a
  rfl

private theorem m766LeftChains_homologyMap_eq_functor
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ) (n : ℕ) :
    HomologicalComplex.homologyMap (m766LeftChains X A U hAU R) n =
      ((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R).map
        (TopCat.ofHom (ContinuousMap.inclusion hAU)) := by
  change HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
        (m766SubsetMap X A U hAU)) n = _
  rw [m766SubsetMap_eq_literalInclusion]
  rfl

private theorem m766LeftChains_homologyMap_eq_sset
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ) (n : ℕ) :
    HomologicalComplex.homologyMap (m766LeftChains X A U hAU R) n =
      SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hAU))) R n := by
  change HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map
        (m766SubsetMap X A U hAU)) n = _
  rw [m766SubsetMap_eq_literalInclusion]
  rfl

/-- The inverse on homology is the map induced by the ACTUAL continuous retr.
The retraction identity and displayed homotopy are geometric inputs to
this internal helper, not new premises on the original public theorem. -/
private theorem m766LeftChains_isIso_of_actualHomotopyRetraction
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ) (retr : ContinuousMap ↥U ↥A)
    (hRetr : ∀ a : ↥A, retr (ContinuousMap.inclusion hAU a) = a)
    (H : ContinuousMap.Homotopy
      ((ContinuousMap.inclusion hAU).comp retr) (ContinuousMap.id ↥U))
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (m766LeftChains X A U hAU R) n) := by
  rw [m766LeftChains_homologyMap_eq_functor X A U hAU R n]
  let F : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
    (singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R
  let f : TopCat.of ↥A ⟶ TopCat.of ↥U :=
    TopCat.ofHom (ContinuousMap.inclusion hAU)
  let g : TopCat.of ↥U ⟶ TopCat.of ↥A := TopCat.ofHom retr
  change IsIso (F.map f)
  have hcomp : retr.comp (ContinuousMap.inclusion hAU) = ContinuousMap.id ↥A := by
    apply ContinuousMap.ext
    intro a
    exact hRetr a
  have hfg : f ≫ g = 𝟙 (TopCat.of ↥A) := by
    change TopCat.ofHom (retr.comp (ContinuousMap.inclusion hAU)) =
      TopCat.ofHom (ContinuousMap.id ↥A)
    exact congrArg (fun k : ContinuousMap ↥A ↥A => TopCat.ofHom k) hcomp
  have hA : F.map f ≫ F.map g = 𝟙 (F.obj (TopCat.of ↥A)) := by
    rw [← Functor.map_comp, hfg, CategoryTheory.Functor.map_id]
  have Hcat : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of ↥U)) := H
  have hmaps := Hcat.congr_homologyMap_singularChainComplexFunctor R n
  change F.map (g ≫ f) = F.map (𝟙 (TopCat.of ↥U)) at hmaps
  have hU : F.map g ≫ F.map f = 𝟙 (F.obj (TopCat.of ↥U)) := by
    simpa only [Functor.map_comp, CategoryTheory.Functor.map_id] using hmaps
  exact IsIso.mk ⟨F.map g, hA, hU⟩

private theorem m766SSet_inclusion_homologyMap_isIso_of_actualHomotopyRetraction
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (R : ModuleCat.{u} ℚ) (retr : ContinuousMap ↥U ↥A)
    (hRetr : ∀ a : ↥A, retr (ContinuousMap.inclusion hAU a) = a)
    (H : ContinuousMap.Homotopy
      ((ContinuousMap.inclusion hAU).comp retr) (ContinuousMap.id ↥U))
    (n : ℕ) :
    IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hAU))) R n) := by
  rw [← m766LeftChains_homologyMap_eq_sset X A U hAU R n]
  exact m766LeftChains_isIso_of_actualHomotopyRetraction X A U hAU R retr hRetr H n

private theorem m766ActualULiftQ_left_h2_h3_of_actualHomotopyRetraction
    (X : Type u) [TopologicalSpace X] (A U : Set X) (hAU : A ⊆ U)
    (retr : ContinuousMap ↥U ↥A)
    (hRetr : ∀ a : ↥A, retr (ContinuousMap.inclusion hAU a) = a)
    (H : ContinuousMap.Homotopy
      ((ContinuousMap.inclusion hAU).comp retr) (ContinuousMap.id ↥U)) :
    IsIso (HomologicalComplex.homologyMap
      (m766LeftChains X A U hAU m766CoeffQ.{u}) 2) ∧
    IsIso (HomologicalComplex.homologyMap
      (m766LeftChains X A U hAU m766CoeffQ.{u}) 3) :=
  ⟨m766LeftChains_isIso_of_actualHomotopyRetraction
      X A U hAU m766CoeffQ.{u} retr hRetr H 2,
    m766LeftChains_isIso_of_actualHomotopyRetraction
      X A U hAU m766CoeffQ.{u} retr hRetr H 3⟩

end M766RelativePairIsoFragment

namespace M766SelectedPageCollarAdapter

universe v w

private def m766CollarZero (sigma : ℝ) (hsigma : 0 < sigma) :
    ↥(Set.Ico (0 : ℝ) sigma) := ⟨0, le_rfl, hsigma⟩

/-- The literal radial parameter path a ↦ a*t inside the same half-open collar. -/
private def m766CollarRadialParameter (sigma : ℝ) (hsigma : 0 < sigma)
    (t : ↥(Set.Ico (0 : ℝ) sigma)) :
    Path (m766CollarZero sigma hsigma) t where
  toFun a := ⟨a.val * t.val,
    mul_nonneg a.property.1 t.property.1,
    lt_of_le_of_lt
      (calc a.val * t.val ≤ 1 * t.val :=
        mul_le_mul_of_nonneg_right a.property.2 t.property.1
        _ = t.val := one_mul _) t.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.mul continuous_const
  source' := by
    apply Subtype.ext
    change (0 : ℝ) * t.val = 0
    exact zero_mul _
  target' := by
    apply Subtype.ext
    change (1 : ℝ) * t.val = t.val
    exact one_mul _

/-- The actual radial path in W obtained by applying the given collar. -/
private def m766CollarRadialPath
    {B : Type v} {W : Type w} [TopologicalSpace B] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma) (V : TopologicalSpace.Opens W)
    (C : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥V)
    (p : B) (t : ↥(Set.Ico (0 : ℝ) sigma)) :
    Path ((C (p, m766CollarZero sigma hsigma)).val) ((C (p,t)).val) :=
  ((Path.refl p).prod (m766CollarRadialParameter sigma hsigma t)).map
    (continuous_subtype_val.comp C.continuous)

private theorem m766CollarCoordinate_mem_component
    {B : Type v} {W : Type w} [TopologicalSpace B] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma) (V : TopologicalSpace.Opens W)
    (C : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥V)
    (C0 : Set W)
    (hcomponent : ∀ p : B,
      C0 = connectedComponent ((C (p, m766CollarZero sigma hsigma)).val))
    (z : B × ↥(Set.Ico (0 : ℝ) sigma)) : (C z).val ∈ C0 := by
  rw [hcomponent z.1]
  apply pathComponent_subset_component
  exact (show Joined ((C (z.1, m766CollarZero sigma hsigma)).val) ((C z).val) from
    ⟨m766CollarRadialPath sigma hsigma V C z.1 z.2⟩)

/-- No connectedness of B and no clopen hypothesis is needed for this restriction. -/
private theorem m766CollarOpen_subset_component
    {B : Type v} {W : Type w} [TopologicalSpace B] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma) (V : TopologicalSpace.Opens W)
    (C : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥V)
    (C0 : Set W)
    (hcomponent : ∀ p : B,
      C0 = connectedComponent ((C (p, m766CollarZero sigma hsigma)).val)) :
    (V : Set W) ⊆ C0 := by
  intro x hx
  have h := m766CollarCoordinate_mem_component sigma hsigma V C C0 hcomponent
    (C.symm (⟨x,hx⟩ : ↥V))
  change (C (C.symm (⟨x,hx⟩ : ↥V))).val ∈ C0 at h
  simpa only [C.apply_symm_apply] using h

/-- Literal preimage of the original open V in the fixed component subtype. -/
private def m766ComponentCollarOpen
    {W : Type w} [TopologicalSpace W]
    (V : TopologicalSpace.Opens W) (C0 : Set W) :
    TopologicalSpace.Opens ↥C0 :=
  ⟨{q : ↥C0 | q.val ∈ (V : Set W)},
    V.isOpen.preimage continuous_subtype_val⟩

/-- Only subtype bookkeeping: the ambient point is unchanged in both directions. -/
private def m766OpenIntoComponentHomeomorph
    {W : Type w} [TopologicalSpace W]
    (V : TopologicalSpace.Opens W) (C0 : Set W) (hVC : (V : Set W) ⊆ C0) :
    ↥V ≃ₜ ↥(m766ComponentCollarOpen V C0) where
  toFun x := ⟨⟨x.val, hVC x.property⟩, x.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.subtype_mk (fun x => hVC x.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

/-- Natural collar in the fixed component: same parameter and same ambient point. -/
private def m766RestrictedCollar
    {B : Type v} {W : Type w} [TopologicalSpace B] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma) (V : TopologicalSpace.Opens W)
    (C : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥V)
    (C0 : Set W)
    (hcomponent : ∀ p : B,
      C0 = connectedComponent ((C (p, m766CollarZero sigma hsigma)).val)) :
    (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥(m766ComponentCollarOpen V C0) :=
  C.trans (m766OpenIntoComponentHomeomorph V C0
    (m766CollarOpen_subset_component sigma hsigma V C C0 hcomponent))

private theorem m766RestrictedCollar_same_point
    {B : Type v} {W : Type w} [TopologicalSpace B] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma) (V : TopologicalSpace.Opens W)
    (C : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥V)
    (C0 : Set W)
    (hcomponent : ∀ p : B,
      C0 = connectedComponent ((C (p, m766CollarZero sigma hsigma)).val))
    (z : B × ↥(Set.Ico (0 : ℝ) sigma)) :
    ((m766RestrictedCollar sigma hsigma V C C0 hcomponent z).val).val =
      (C z).val := rfl

/-- The caller's already fixed boundary map bC is retained from its actual zero equation. -/
private theorem m766RestrictedCollar_zero
    {B : Type v} {W : Type w} [TopologicalSpace B] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma) (V : TopologicalSpace.Opens W)
    (C : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥V)
    (C0 : Set W)
    (hcomponent : ∀ p : B,
      C0 = connectedComponent ((C (p, m766CollarZero sigma hsigma)).val))
    (bC : B → ↥C0)
    (hzero : ∀ p : B, (C (p, m766CollarZero sigma hsigma)).val = (bC p).val)
    (p : B) :
    (m766RestrictedCollar sigma hsigma V C C0 hcomponent
      (p, m766CollarZero sigma hsigma)).val = bC p := by
  apply Subtype.ext
  exact hzero p

/-- Open preimage in the literal W = ULift.{v} S, with no new W selection.
Here B : Type v, matching the actual Sigma and the main caller's lift level. -/
private def m766FixedULiftCollarOpen
    {S : Type u} [TopologicalSpace S] (U : Set S) (hU : IsOpen U) :
    TopologicalSpace.Opens (ULift.{v} S) :=
  ⟨{q : ULift.{v} S | q.down ∈ U}, hU.preimage continuous_uliftDown⟩

/-- Explicit fixed-ULift transport of the SAME physical collar Cpage. -/
private def m766FixedULiftCollar
    {B : Type v} {S : Type u} [TopologicalSpace B] [TopologicalSpace S]
    (sigma : ℝ) (U : Set S) (hU : IsOpen U)
    (Cpage : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥U) :
    (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ
      ↥(m766FixedULiftCollarOpen U hU : TopologicalSpace.Opens (ULift.{v} S)) where
  toFun z := ⟨ULift.up (Cpage z).val, (Cpage z).property⟩
  invFun x := Cpage.symm ⟨x.val.down, x.property⟩
  left_inv z := by
    change Cpage.symm (Cpage z) = z
    exact Cpage.symm_apply_apply z
  right_inv x := by
    apply Subtype.ext
    apply ULift.ext
    change (Cpage (Cpage.symm (⟨x.val.down,x.property⟩ : ↥U))).val = x.val.down
    exact congrArg Subtype.val (Cpage.apply_symm_apply (⟨x.val.down,x.property⟩ : ↥U))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_uliftUp.comp (continuous_subtype_val.comp Cpage.continuous)
  continuous_invFun := by
    apply Continuous.comp Cpage.symm.continuous
    exact (continuous_uliftDown.comp continuous_subtype_val).subtype_mk
      (fun x => x.property)

private theorem m766FixedULiftCollar_down
    {B : Type v} {S : Type u} [TopologicalSpace B] [TopologicalSpace S]
    (sigma : ℝ) (U : Set S) (hU : IsOpen U)
    (Cpage : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥U)
    (z : B × ↥(Set.Ico (0 : ℝ) sigma)) :
    (m766FixedULiftCollar sigma U hU Cpage z).val.down = (Cpage z).val := rfl

/-- Physical ambient-value equality gives equality with the existing lifted
boundaryMap by Subtype.ext and ULift.ext; no new boundary map is selected. -/
private theorem m766FixedULiftCollar_zero_of_physical_value
    {B : Type v} {E : Type u} [TopologicalSpace B] [TopologicalSpace E]
    (S : Set E) (sigma : ℝ) (hsigma : 0 < sigma)
    (U : Set ↥S) (hU : IsOpen U)
    (Cpage : (B × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥U)
    (b : B → ULift.{v} ↥S)
    (hphysical : ∀ p : B,
      ((Cpage (p, m766CollarZero sigma hsigma)).val).val = (b p).down.val)
    (p : B) :
    (m766FixedULiftCollar sigma U hU Cpage
      (p, m766CollarZero sigma hsigma)).val = b p := by
  apply ULift.ext
  apply Subtype.ext
  exact hphysical p

end M766SelectedPageCollarAdapter



namespace M766ActualCoreComparison

open M766CollarCompactCoreFragment M766RelativePairIsoFragment

/-- Internal closed comparison; all collar inputs are supplied by the actual caller. -/
private theorem m766_actual_compact_core_pair_comparison_of_collar
    {W : Type u} {Sigma : Type u}
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace Sigma]
    (A : Set W) (sigma : ℝ) (hSigma : 0 < sigma)
    (V : Set W) (hV : IsOpen V) (b : Sigma ≃ₜ ↥A)
    (C : (Sigma × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ ↥V)
    (hC0 : ∀ p : Sigma,
      (C (p,⟨0,le_rfl,hSigma⟩)).val = (b p).val) :
    let coeffQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let pairBoundary := actualSingularPair W A
    ∃ Kcore : Set W, IsCompact Kcore ∧
      ∃ hBoundaryUa : A ⊆ Kcoreᶜ,
        let iAU : TopCat.of ↥A ⟶ TopCat.of ↥(Kcoreᶜ) :=
          TopCat.ofHom ⟨(fun x : ↥A => (⟨x.val,hBoundaryUa x.property⟩ : ↥(Kcoreᶜ))),
            continuous_subtype_val.subtype_mk (fun x => hBoundaryUa x.property)⟩
        let pairCore := actualSingularPair W (Kcoreᶜ)
        ∃ J : pairBoundary.chainComplex (C := ModuleCat.{u} ℚ) coeffQ ⟶
            pairCore.chainComplex (C := ModuleCat.{u} ℚ) coeffQ,
          pairBoundary.chainComplexπ (C := ModuleCat.{u} ℚ) coeffQ ≫ J =
            pairCore.chainComplexπ (C := ModuleCat.{u} ℚ) coeffQ ∧
          IsIso (HomologicalComplex.homologyMap J 3) ∧
          IsIso (SSet.homologyMap (TopCat.toSSet.map iAU) coeffQ 2) ∧
          HomologicalComplex.homologyMap J 3 ≫ pairCore.homologyδ coeffQ 3 2 (by decide) =
            pairBoundary.homologyδ coeffQ 3 2 (by decide) ≫
              SSet.homologyMap (TopCat.toSSet.map iAU) coeffQ 2 := by
  classical
  let Ua : Set W := collarHalfNeighborhood sigma V C
  obtain ⟨hAua,hUaOpen,hCoreCompact,retr,hRetr,H,_hFixed⟩ :=
    actual_collar_half_core_strong_retract sigma hSigma A V hV b C hC0
  obtain ⟨h2,h3⟩ :=
    m766ActualULiftQ_left_h2_h3_of_actualHomotopyRetraction W A Ua hAua retr hRetr H
  obtain ⟨J,hPi,hJ,hLeft,hDelta⟩ :=
    m766ActualULiftQComparison W A Ua hAua h2 h3
  have hS2 : IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hAua)))
        m766CoeffQ.{u} 2) := by
    rw [← m766LeftChains_homologyMap_eq_sset W A Ua hAua m766CoeffQ.{u} 2]
    exact hLeft
  have hDeltaS : HomologicalComplex.homologyMap J 3 ≫
      (actualSingularPair W Ua).homologyδ m766CoeffQ.{u} 3 2 =
    (actualSingularPair W A).homologyδ m766CoeffQ.{u} 3 2 ≫
      SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hAua)))
          m766CoeffQ.{u} 2 := by
    rw [← m766LeftChains_homologyMap_eq_sset W A Ua hAua m766CoeffQ.{u} 2]
    exact hDelta
  let Result : Set W → Prop := fun U =>
    ∃ hAU : A ⊆ U,
      let iAU : TopCat.of ↥A ⟶ TopCat.of ↥U :=
        TopCat.ofHom ⟨(fun x : ↥A => (⟨x.val,hAU x.property⟩ : ↥U)),
          continuous_subtype_val.subtype_mk (fun x => hAU x.property)⟩
      ∃ J : (actualSingularPair W A).chainComplex m766CoeffQ.{u} ⟶
          (actualSingularPair W U).chainComplex m766CoeffQ.{u},
        (actualSingularPair W A).chainComplexπ m766CoeffQ.{u} ≫ J =
          (actualSingularPair W U).chainComplexπ m766CoeffQ.{u} ∧
        IsIso (HomologicalComplex.homologyMap J 3) ∧
        IsIso (SSet.homologyMap (TopCat.toSSet.map iAU) m766CoeffQ.{u} 2) ∧
        HomologicalComplex.homologyMap J 3 ≫
            (actualSingularPair W U).homologyδ m766CoeffQ.{u} 3 2 =
          (actualSingularPair W A).homologyδ m766CoeffQ.{u} 3 2 ≫
            SSet.homologyMap (TopCat.toSSet.map iAU) m766CoeffQ.{u} 2
  have hResult : Result Ua := ⟨hAua,J,hPi,hJ,hS2,hDeltaS⟩
  refine ⟨Uaᶜ,hCoreCompact,?_⟩
  change Result ((Uaᶜ)ᶜ)
  exact Eq.mpr (congrArg Result (compl_compl Ua)) hResult

end M766ActualCoreComparison

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOriginalW0CompactCoreComparison

theorem ball_safe_packet_actual_original_w0_compact_core_comparison :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
            ) ∧
          ∃ hClosedK : IsClosed P.K,
          let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
          let Csmall : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
          let S : Set O := {x | x.val ∈ Csmall}
          let N : Set O := {x | ∃ hx : x.val ∈ (T '' D),
            ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
          IsCompact Csmall ∧ IsClosed Csmall ∧ Csmall ⊆ (T '' D) ∧
          IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S ∧
          ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
            (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N ∧
          ∃ a : C(O,ℂ),
            ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ a ∧
            (∀ x : O, dist (a x) (PsiPolar (ULift.up x) : ℂ) < (1/4 : ℝ)) ∧
            EqOn a (fun x : O => (PsiPolar (ULift.up x) : ℂ)) S ∧
            (∀ x : O, a x ≠ 0) ∧
          ∃ PsiSmooth : C(Z,Circle),
            ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
              (fun x : O => PsiSmooth (ULift.up x)) ∧
            (∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧
            (∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 8 → PsiSmooth (Ejoint rv) = psi rv.2) ∧
          ∃ homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth,
            (∀ sx : I × Z, (homSmooth sx : ℂ) =
              (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
                ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ)))) ∧
            (∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x) ∧
           let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
           let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
           ∃ outIncl : C(Outside,Z),
             (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
           ∃ L : C(Outside,ℝ),
             (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
           ∃ push : C(Contact,Outside),
             (∀ p : Contact,
               (push p).down.val = (1 + epsilonTube / 8) • P.iSigma p.val) ∧
           ∃ angleInfinity : P.Sigma → ℝ,
             ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
             (∀ p : Contact,
               |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
             let nuInward : P.Sigma → SphereChart.E4 := fun p =>
               Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                 Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
             ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
             (∀ p : P.Sigma,
               nuInward p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nuInward p‖ = 1) ∧
             (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 → ⟪P.iSigma p,nuInward p⟫_ℝ < 0) ∧
             ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
               (∀ p : P.Sigma, ∀ t : ℝ, 0 < t → t < delta →
                 ‖P.iSigma p + t • nuInward p‖ < 1) ∧
             let ExteriorClosed : Type := {x : O // 1 ≤ ‖x.val‖}
             ∃ Lbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed, (Lbar x : AddCircle (1 : ℝ)) =
                 Gpolar (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, ∀ y : Outside,
                 (outIncl y).down = x.val → Lbar x = L y) ∧
             ∃ Mbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Mbar x : AddCircle (1 : ℝ)) = PsiSmooth (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, x.val ∈ S → Mbar x = Lbar x) ∧
             ∃ rho : ℝ, 0 < rho ∧ rho < delta / 2 ∧ rho < epsilonTube / 32 ∧
             let Cprotect : Set SphereChart.E4 :=
               (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                 {z : P.Sigma × SphereChart.E4 |
                   z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
             ∃ gauge : SphereChart.E4 → ℝ,
               ContDiff ℝ ∞ gauge ∧
               (∀ p : P.Sigma, ∀ v : SphereChart.E4,
                 v ∈ normalPlane P.Sigma P.iSigma p → ‖v‖ ≤ epsilonTube / 16 →
                   gauge (P.iSigma p + v) = angleInfinity p) ∧
               (∀ x : SphereChart.E4, x ∉ Csmall → gauge x = 0) ∧
             ∃ dSmooth : O → ℝ,
               ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ) ∞ dSmooth ∧
               (∀ x : O, x.val ∈ Cprotect → dSmooth x = 0) ∧
             ∃ PsiRot : C(Z,Circle),
               (∀ x : Z, PsiRot x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSmooth x) ∧
             ∃ PsiSafe : C(Z,Circle),
               ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                 (fun x : O => PsiSafe (ULift.up x)) ∧
               (∀ x : Z, PsiSafe x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((dSmooth x.down - gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth x) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho → PsiSafe (Ejoint rv) =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho →
                   (PsiSafe (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
               (∀ x : O, 1 ≤ ‖x.val‖ → PsiSafe (ULift.up x) ≠ 1) ∧
             ∃ Lsafe : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Lsafe x : AddCircle (1 : ℝ)) = PsiSafe (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed,
                 -(63 / 64 : ℝ) < Lsafe x ∧ Lsafe x < -(1 / 64 : ℝ)) ∧
             ∃ homRotate : ContinuousMap.Homotopy PsiSmooth PsiRot,
               (∀ tx : I × Z, homRotate tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-(tx.1 : ℝ) * gauge tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth tx.2) ∧
             ∃ homSafe : ContinuousMap.Homotopy PsiRot PsiSafe,
               (∀ tx : I × Z, homSafe tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (((tx.1 : ℝ) * dSmooth tx.2.down : ℝ) : AddCircle (1 : ℝ)) *
                     PsiRot tx.2) ∧
               (∀ (t : I) (x : Z), x.down.val ∈ Cprotect → homSafe (t,x) = PsiRot x) ∧
               ∃ sigmaProtect : ℝ, 0 < sigmaProtect ∧ 2 * sigmaProtect < rho ∧
               let Csigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ sigmaProtect}
               let Usigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ < sigmaProtect}
               IsCompact Csigma ∧ IsClosed Csigma ∧ IsOpen Usigma ∧
               ∃ kappa : SphereChart.E4 → ℝ,
                 ContDiff ℝ ∞ kappa ∧ HasCompactSupport kappa ∧
                 tsupport kappa ⊆ {x : SphereChart.E4 | ‖x‖ < 1 ∧ x ∉ Csigma} ∧
                 (∀ x : SphereChart.E4, 1 ≤ ‖x‖ → kappa x = 0) ∧
                 (∀ x : SphereChart.E4, x ∈ Usigma → kappa x = 0) ∧
               ∃ PsiReg : C(Z,Circle),
                 ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                   (fun x : O => PsiReg (ULift.up x)) ∧
                 (∀ x : Z, PsiReg x =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-kappa x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSafe x) ∧
                 (∀ x : Z, (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   PsiReg x = PsiSafe x) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect → PsiReg (Ejoint rv) =
                     AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                       ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect →
                     (PsiReg (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
                 (∀ x : O, 1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
               ∃ homReg : ContinuousMap.Homotopy PsiSafe PsiReg,
                 (∀ tx : I × Z, homReg tx =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-(tx.1 : ℝ) * kappa tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                       PsiSafe tx.2) ∧
                 (∀ (t : I) (x : Z), (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   homReg (t,x) = PsiSafe x) ∧
               ∃ (V : Set SphereChart.E4) (hV : IsOpen V) (hVO : V ⊆ P.Kᶜ),
                 (∀ x : O, PsiReg (ULift.up x) = 1 → x.val ∈ V) ∧
               ∃ fReg : SphereChart.E4 → ℝ,
                 ContDiffOn ℝ ∞ fReg V ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     (fReg x : AddCircle (1 : ℝ)) =
                       PsiReg (ULift.up (⟨x,hVO hx⟩ : O))) ∧
                 (∀ x : SphereChart.E4, x ∈ V → |fReg x| < (1/4 : ℝ)) ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   fReg x = 0 ↔ PsiReg (ULift.up (⟨x,hVO hx⟩ : O)) = 1) ∧
                 (∀ x : SphereChart.E4, x ∈ V → fReg x = 0 →
                   fderiv ℝ fReg x ≠ 0) ∧
                 let S : Set SphereChart.E4 :=
                   P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
                     PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
                 let W : Type u := ULift.{u} ↥S
                 let incl : W → SphereChart.E4 := fun w => w.down.val
                 IsClosed S ∧ IsCompact S ∧
                 S ⊆ Metric.closedBall (0 : SphereChart.E4) 1 ∧
                 CompactSpace W ∧ _root_.Topology.IsEmbedding incl ∧
                 ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
                   letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                   IsManifold (𝓡∂ 3) ∞ W ∧
                   ContMDiff (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) ∞ incl ∧
                   ModelWithCorners.boundary («I» := (𝓡∂ 3)) W =
                     {w : W | incl w ∈ P.K} ∧
                   ∃ b : P.Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W),
                     (∀ p : P.Sigma, incl (b p).val = P.iSigma p) ∧
                     ∃ ePage : ↥S → OpenPartialHomeomorph ↥S (EuclideanHalfSpace 3),
                     ∃ Fd : ↥S → SphereChart.E4 → EuclideanSpace ℝ (Fin 3),
                     ∃ Gd : ↥S → Set SphereChart.E4,
                       (∀ x : ↥S, x ∈ (ePage x).source) ∧
                       (∀ x : ↥S, IsOpen (Gd x)) ∧
                       (∀ x : ↥S, ContDiffOn ℝ ∞ (Fd x) (Gd x)) ∧
                       (∀ x : ↥S,
                         (Subtype.val : ↥S → SphereChart.E4) '' (ePage x).source ⊆ Gd x) ∧
                       (∀ x y : ↥S, y ∈ (ePage x).source →
                         (𝓡∂ 3) ((ePage x) y) = Fd x y.val) ∧
                       let eLift : W → OpenPartialHomeomorph W (EuclideanHalfSpace 3) :=
                         fun w => (Homeomorph.ulift : W ≃ₜ ↥S).toOpenPartialHomeomorph.trans
                           (ePage w.down)
                       csW.atlas = Set.range eLift ∧
                       csW.chartAt = eLift ∧
                       let R : W → SphereChart.E4 → EuclideanSpace ℝ (Fin 3) :=
                         fun w => Fd w.down
                       (∀ w : W, ContDiffAt ℝ ∞ (R w) (incl w)) ∧
                       (∀ w : W, ∀ᶠ w' in 𝓝 w,
                         R w (incl w') = (extChartAt (𝓡∂ 3) w) w') ∧
                       ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (b p).val) ∧
                       ∃ (C0 : Set W) (hC0 : IsClopen C0),
                         (∀ p : P.Sigma, C0 = connectedComponent ((b p).val)) ∧
                         ModelWithCorners.boundary («I» := (𝓡∂ 3)) W ⊆ C0 ∧
                         IsCompact C0 ∧ IsPathConnected C0 ∧
                         let W0 : Type u := ↥C0
                         let incl0 : W0 → SphereChart.E4 := fun z => incl z.val
                         CompactSpace W0 ∧ PathConnectedSpace W0 ∧
                         Topology.IsEmbedding incl0 ∧
                         (∀ z : W0, ‖incl0 z‖ ≤ 1) ∧
                         let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                           TopologicalSpace.Opens.instChartedSpace
                             (H := EuclideanHalfSpace 3)
                             (s := (⟨C0, hC0.isOpen⟩ : TopologicalSpace.Opens W))
                         letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                         IsManifold (𝓡∂ 3) ∞ W0 ∧
                         ContMDiff (𝓡∂ 3) (𝓡 4) ∞ incl0 ∧
                         ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                           (Subtype.val : W0 → W) ⁻¹'
                             ModelWithCorners.boundary («I» := (𝓡∂ 3)) W ∧
                         ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                           {z : W0 | incl0 z ∈ P.K} ∧
                         ∃ bC : P.Sigma ≃ₜ
                             ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0),
                           (∀ p : P.Sigma, ((bC p).val).val = (b p).val) ∧
                           (∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p) ∧
                           ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (bC p).val) ∧
                           (∀ p : W, Function.Injective
                             (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl p)) ∧
                           (∀ z : W0, Function.Injective
                             (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl0 z)) ∧
                           ∃ alpha : W → (SphereChart.E4 →L[ℝ] ℝ),
                             Continuous alpha ∧ (∀ w : W, alpha w ≠ 0) ∧
                             (∀ w : W, (alpha w).comp
                               (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl w) = 0) ∧
                             (∀ p : P.Sigma,
                               0 < alpha ((b p).val) (quarterTurn p (nuInward p))) ∧
                             let ambient : Basis (Fin 4) ℝ SphereChart.E4 :=
                               (((PiLp.basisFun 2 ℝ (Fin 2)).prod
                                 (PiLp.basisFun 2 ℝ (Fin 2))).reindex
                                   (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv
                             let std3 : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
                               PiLp.basisFun 2 ℝ (Fin 3)
                             ∃ Cw : Set (OpenPartialHomeomorph W (EuclideanHalfSpace 3)),
                               Cw ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W ∧
                               (∀ p : W, ∃ d ∈ Cw, p ∈ d.source) ∧
                               (∀ d1 ∈ Cw, ∀ d2 ∈ Cw,
                                 ∀ y ∈ (d1.symm.trans d2).source,
                                   0 < LinearMap.det
                                     (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
                               (∀ d ∈ Cw, ∀ p ∈ d.source, ∀ n : SphereChart.E4,
                                 0 < alpha p n →
                                   0 < ambient.det (Fin.cons n
                                     (fun j : Fin 3 =>
                                       (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4)
                                         (incl ∘ d.symm) (d p)) (std3 j)))) ∧
                               let alpha0 : W0 → (SphereChart.E4 →L[ℝ] ℝ) :=
                                 fun z => alpha z.val
                               Continuous alpha0 ∧ (∀ z : W0, alpha0 z ≠ 0) ∧
                               (∀ z : W0, (alpha0 z).comp
                                 (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl0 z) = 0) ∧
                               (∀ p : P.Sigma,
                                 0 < alpha0 (bC p).val (quarterTurn p (nuInward p))) ∧
                               ∃ Cw0 : Set (OpenPartialHomeomorph W0 (EuclideanHalfSpace 3)),
                                 Cw0 ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W0 ∧
                                 (∀ z : W0, ∃ d ∈ Cw0, z ∈ d.source) ∧
                                 (∀ d1 ∈ Cw0, ∀ d2 ∈ Cw0,
                                   ∀ y ∈ (d1.symm.trans d2).source,
                                     0 < LinearMap.det
                                       (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
                                 (∀ d ∈ Cw0, ∀ z ∈ d.source, ∀ n : SphereChart.E4,
                                   0 < alpha0 z n →
                                     0 < ambient.det (Fin.cons n
                                       (fun j : Fin 3 =>
                                         (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4)
                                           (incl0 ∘ d.symm) (d z)) (std3 j)))) ∧
                                 (let coeffQ : ModuleCat.{u} ℚ :=
                                    ModuleCat.of ℚ (ULift.{u} ℚ)
                                  let boundaryW0 : Set W0 :=
                                    ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0
                                  let pairBoundary :=
                                    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
                                      W0 boundaryW0
                                  ∃ Kcore : Set W0, IsCompact Kcore ∧
                                    ∃ hBoundaryUa : boundaryW0 ⊆ Kcoreᶜ,
                                      let iAU : TopCat.of ↥boundaryW0 ⟶ TopCat.of ↥(Kcoreᶜ) :=
                                        TopCat.ofHom
                                          ⟨(fun x : ↥boundaryW0 =>
                                              (⟨x.val,hBoundaryUa x.property⟩ : ↥(Kcoreᶜ))),
                                            continuous_subtype_val.subtype_mk
                                              (fun x => hBoundaryUa x.property)⟩
                                      let pairCore :=
                                        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
                                          W0 (Kcoreᶜ)
                                      ∃ J : pairBoundary.chainComplex (C := ModuleCat.{u} ℚ) coeffQ ⟶
                                          pairCore.chainComplex (C := ModuleCat.{u} ℚ) coeffQ,
                                        pairBoundary.chainComplexπ (C := ModuleCat.{u} ℚ) coeffQ ≫ J =
                                          pairCore.chainComplexπ (C := ModuleCat.{u} ℚ) coeffQ ∧
                                        IsIso (HomologicalComplex.homologyMap J 3) ∧
                                        IsIso (SSet.homologyMap (TopCat.toSSet.map iAU) coeffQ 2) ∧
                                        HomologicalComplex.homologyMap J 3 ≫
                                            pairCore.homologyδ coeffQ 3 2 (by decide) =
                                          pairBoundary.homologyδ coeffQ 3 2 (by decide) ≫
                                            SSet.homologyMap (TopCat.toSSet.map iAU) coeffQ 2)
) := by
  classical
  intro e c m hm h2 w P
  have hParent :=
    Task0304ActualRecoveredFactoryPositiveAtlas.ball_safe_packet_actual_recovered_factory_positive_atlas
      e c m hm h2 w P
  as_aux_lemma =>
    rcases hParent with ⟨cSigma,hParent⟩
    letI : ChartedSpace Plane P.Sigma := cSigma
    refine ⟨cSigma,?_⟩
    as_aux_lemma =>
      rcases hParent with ⟨hM,hParent⟩
      letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
      refine ⟨hM,?_⟩
      as_aux_lemma =>
        rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
        refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
        refine ⟨hAgree,mu,F,?_⟩
        rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
        refine ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,?_⟩
        refine ⟨muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,?_⟩
        as_aux_lemma =>
          rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
          refine ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,?_⟩
          refine ⟨hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,?_⟩
          rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
          refine ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,?_⟩
          refine ⟨hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,?_⟩
          as_aux_lemma =>
            rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
            refine ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,?_⟩
            refine ⟨hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,?_⟩
            rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
            refine ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,?_⟩
            refine ⟨hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,?_⟩
            as_aux_lemma =>
              rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
              refine ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,?_⟩
              refine ⟨aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,?_⟩
              rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
              refine ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,?_⟩
              refine ⟨hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,?_⟩
              as_aux_lemma =>
                rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
                refine ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,?_⟩
                refine ⟨Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,?_⟩
                rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
                refine ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,?_⟩
                refine ⟨PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,?_⟩
                as_aux_lemma =>
                  rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
                    sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
                    hKappaSupport,hParent⟩
                  refine ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,sigmaProtect,hSigma,?_⟩
                  refine ⟨hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,hKappaSupport,?_⟩
                  rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
                    hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
                  refine ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,hRegGerm,hRegRay,?_⟩
                  refine ⟨hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,?_⟩
                  as_aux_lemma =>
                    rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,hParent⟩
                    refine ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,?_⟩
                    as_aux_lemma =>
                      let S : Set SphereChart.E4 := P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
                        PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
                      let W : Type u := ULift.{u} ↥S
                      let incl : W → SphereChart.E4 := fun w => w.down.val
                      rcases hParent with ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hParent⟩
                      letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                      letI : CompactSpace W := hCompactW
                      refine ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,?_⟩
                      rcases hParent with ⟨hManifoldW,hSmoothIncl,hBoundaryW,boundaryMap,hBoundaryMap,hParent⟩
                      letI : IsManifold (𝓡∂ 3) ∞ W := hManifoldW
                      refine ⟨hManifoldW,hSmoothIncl,hBoundaryW,boundaryMap,hBoundaryMap,?_⟩
                      rcases hParent with ⟨ePage,Fd,Gd,hPageCover,hGdOpen,hFdSmooth,hAmbient,hForwardPage,hParent⟩
                      refine ⟨ePage,Fd,Gd,hPageCover,hGdOpen,hFdSmooth,hAmbient,hForwardPage,?_⟩
                      let eLift : W → OpenPartialHomeomorph W (EuclideanHalfSpace 3) :=
                        fun w => (Homeomorph.ulift : W ≃ₜ ↥S).toOpenPartialHomeomorph.trans (ePage w.down)
                      rcases hParent with ⟨hAtlas,hChosen,hParent⟩
                      refine ⟨hAtlas,hChosen,?_⟩
                      let Rambient : W → SphereChart.E4 → EuclideanSpace ℝ (Fin 3) := fun w => Fd w.down
                      rcases hParent with ⟨hRAt,hRLocal,hSmoothBoundary,C0,hC0,hComponentAt,hAllBoundary,
                        hCompactC0,hPathC0,hParent⟩
                      refine ⟨hRAt,hRLocal,hSmoothBoundary,C0,hC0,hComponentAt,hAllBoundary,hCompactC0,hPathC0,?_⟩
                      let W0 : Type u := ↥C0
                      let incl0 : W0 → SphereChart.E4 := fun z => incl z.val
                      rcases hParent with ⟨hCompactW0,hPathW0,hEmbedding0,hBall0,hParent⟩
                      refine ⟨hCompactW0,hPathW0,hEmbedding0,hBall0,?_⟩
                      let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                        TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                          (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                      letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                      rcases hParent with ⟨hM0,hSmooth0,hBoundary0,hBoundaryPhysical0,bC,hDoubleVal,
                        hPhysical0,hSmoothBoundary0,hParent⟩
                      letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                      refine ⟨hM0,hSmooth0,hBoundary0,hBoundaryPhysical0,bC,hDoubleVal,hPhysical0,hSmoothBoundary0,?_⟩
                      as_aux_lemma =>
                        rcases hParent with ⟨hImmW,hImm0,alpha,hContAlpha,hNZAlpha,hAlphaAnn,hAlphaBoundary,hParent⟩
                        refine ⟨hImmW,hImm0,alpha,hContAlpha,hNZAlpha,hAlphaAnn,hAlphaBoundary,?_⟩
                        rcases hParent with ⟨Cw,hCwMax,hCwCover,hCwPositive,hCwAmbient,hParent⟩
                        refine ⟨Cw,hCwMax,hCwCover,hCwPositive,hCwAmbient,?_⟩
                        rcases hParent with ⟨hContAlpha0,hNZAlpha0,hAlphaAnn0,hAlphaBoundary0,
                          Cw0,hCw0Max,hCw0Cover,hCw0Positive,hCw0Ambient⟩
                        refine ⟨hContAlpha0,hNZAlpha0,hAlphaAnn0,hAlphaBoundary0,
                          Cw0,hCw0Max,hCw0Cover,hCw0Positive,hCw0Ambient,?_⟩
                        as_aux_lemma =>
                          letI : CompactSpace W0 := hCompactW0
                          let Y := unitNormalTotalSpace P.Sigma P.iSigma
                          let Np : P.Sigma → Submodule ℝ SphereChart.E4 :=
                            normalPlane P.Sigma P.iSigma
                          let Nt := normalTotalSpace P.Sigma P.iSigma
                          let T : Nt → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
                          let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
                          let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
                          let nuInward : P.Sigma → SphereChart.E4 := fun p =>
                            Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                              Real.sin (2 * Real.pi * angleInfinity p) • quarterTurn p (sInfinity p)
                          let psiReg : C(↥(P.Kᶜ),Circle) :=
                            ⟨fun x => PsiReg (ULift.up x),PsiReg.continuous.comp continuous_uliftUp⟩
                          have hRange : Set.range P.iSigma = P.K := by
                            ext x
                            constructor
                            · rintro ⟨p,rfl⟩
                              exact p.down.property
                            · intro hx
                              exact ⟨ULift.up (⟨x,hx⟩ : ↥P.K),rfl⟩
                          have hSigmaEps : sigmaProtect < epsilonTube := by
                            have hrho : rho < epsilonTube := by linarith
                            linarith
                          have hRay : ∀ (p : P.Sigma) (r : ℝ), 0 < r → r < sigmaProtect →
                              ∀ v : SphereChart.E4, v ∈ Np p → ‖v‖ = 1 →
                              ∀ hx : P.iSigma p + r • v ∈ P.Kᶜ,
                                psiReg ⟨P.iSigma p + r • v,hx⟩ = 1 ↔ v = nuInward p := by
                            intro p r hr hrs v hv hvNorm hx
                            let vY : Y := ⟨(p,v),hv,hvNorm⟩
                            let rv : Set.Ioo (0 : ℝ) epsilonTube × Y :=
                              (⟨r,hr,hrs.trans hSigmaEps⟩,vY)
                            have heq : Ejoint rv =
                                ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ)) := by
                              apply ULift.ext
                              apply Subtype.ext
                              exact hJointFormula rv
                            change PsiReg (ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ))) = 1 ↔ _
                            rw [← heq]
                            exact hRegRay rv hrs
                          obtain ⟨hCollarOpen,_hKSmall,Cpage,hCpage,hCzero,_hCKpage,_hInverseCoords⟩ :=
                            actual_positive_page_collar P.iSigma Np P.K psiReg nuInward
                              hiSmooth.continuous hNuSmooth.continuous
                              (fun p => (hNuNormal p).1) (fun p => (hNuNormal p).2)
                              hRange epsilonTube sigmaProtect hSigma hSigmaEps U H hForward
                              hOffK hUsigma hRay
                          let Us : Set ↥S := {x : ↥S | x.val ∈
                            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                              {z | z.2 ∈ Np z.1 ∧ ‖z.2‖ < sigmaProtect}}
                          have hUsOpen : IsOpen Us := hCollarOpen
                          let Vw : TopologicalSpace.Opens W :=
                            M766SelectedPageCollarAdapter.m766FixedULiftCollarOpen Us hUsOpen
                          let CwCollar : (P.Sigma × ↥(Set.Ico (0 : ℝ) sigmaProtect)) ≃ₜ ↥Vw :=
                            M766SelectedPageCollarAdapter.m766FixedULiftCollar
                              sigmaProtect Us hUsOpen Cpage
                          have hCwZero (p : P.Sigma) :
                              (CwCollar (p,⟨0,le_rfl,hSigma⟩)).val = (boundaryMap p).val := by
                            apply hEmbeddingW.injective
                            calc
                              incl (CwCollar (p,⟨0,le_rfl,hSigma⟩)).val = P.iSigma p := hCzero p
                              _ = incl (boundaryMap p).val := (hBoundaryMap p).symm
                          have hComponentCollar : ∀ p : P.Sigma,
                              C0 = connectedComponent
                                ((CwCollar (p,M766SelectedPageCollarAdapter.m766CollarZero
                                  sigmaProtect hSigma)).val) := by
                            intro p
                            change C0 = connectedComponent ((CwCollar (p,⟨0,le_rfl,hSigma⟩)).val)
                            rw [hCwZero p]
                            exact hComponentAt p
                          let V0 : TopologicalSpace.Opens W0 :=
                            M766SelectedPageCollarAdapter.m766ComponentCollarOpen Vw C0
                          let C0Collar : (P.Sigma × ↥(Set.Ico (0 : ℝ) sigmaProtect)) ≃ₜ ↥V0 :=
                            M766SelectedPageCollarAdapter.m766RestrictedCollar
                              sigmaProtect hSigma Vw CwCollar C0 hComponentCollar
                          let boundary0 : Set W0 :=
                            ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0
                          have hC0Zero (p : P.Sigma) :
                              (C0Collar (p,⟨0,le_rfl,hSigma⟩)).val = (bC p).val := by
                            apply Subtype.ext
                            calc
                              ((C0Collar (p,⟨0,le_rfl,hSigma⟩)).val).val =
                                  (CwCollar (p,⟨0,le_rfl,hSigma⟩)).val := rfl
                              _ = (boundaryMap p).val := hCwZero p
                              _ = ((bC p).val).val := (hDoubleVal p).symm
                          exact M766ActualCoreComparison.m766_actual_compact_core_pair_comparison_of_collar
                            boundary0 sigmaProtect hSigma (V0 : Set W0) V0.isOpen bC C0Collar hC0Zero

end KnotHolonomy.ProofExecution20261021.Task0304ActualOriginalW0CompactCoreComparison
