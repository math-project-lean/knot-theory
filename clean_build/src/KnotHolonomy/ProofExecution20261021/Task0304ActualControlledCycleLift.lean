import KnotHolonomy.ProofExecution20261021.Task0304ActualControlledGridRounding
import KnotHolonomy.ProofExecution20261021.Task0304ActualIteratedSubdivisionChainSmallness
import KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour
import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness
import Mathlib.Algebra.Module.LinearMap.End
import Batteries.Tactic.OpenPrivate

/-! M709 source-only actual controlled cycle lift. ONE M708 package is retained.
No original chain is assumed to lie in the controlled subcomplex image.
Verification status is separate from this unelaborated source draft. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

open private M566SmallChainIntersection.actualSimplexSubsetMap
  M566SmallChainIntersection.actualSimplexSubsetMap_eval
  M566SmallChainIntersection.actualSimplexSubsetMap_range_iff
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness

namespace M709SubdivisionSupport

private abbrev actualDelta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))
private abbrev actualCoefficient : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev actualChainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj actualCoefficient.{u}
private abbrev actualChains (X : Type u) [TopologicalSpace X] :=
  actualChainFunctor.obj (TopCat.of X)
private def actualIota (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : C(actualDelta n, X)) : (actualChains X).X n :=
  (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := actualCoefficient.{u})
    ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom
      (ULift.up (1 : ℚ)))

private theorem subdivision_pow_preserves_cycle
    {V₂ : Type u} {V₃ : Type u}
    [AddCommGroup V₂] [Module ℚ V₂] [AddCommGroup V₃] [Module ℚ V₃]
    (d : V₃ →ₗ[ℚ] V₂) (B₂ : Module.End ℚ V₂) (B₃ : Module.End ℚ V₃)
    (hB : d.comp B₃ = B₂.comp d) (a : V₃) (ha : d a = 0) (N : ℕ) :
    d ((B₃ ^ N) a) = 0 := by
  have h := Module.End.commute_pow_left_of_commute hB.symm N
  calc
    d ((B₃ ^ N) a) = (B₂ ^ N) (d a) := (LinearMap.congr_fun h a).symm
    _ = 0 := by rw [ha, map_zero]

private theorem cycle_subdivision_difference_is_boundary
    {V₂ : Type u} {V₃ : Type u} {V₄ : Type u}
    [AddCommGroup V₂] [Module ℚ V₂] [AddCommGroup V₃] [Module ℚ V₃]
    [AddCommGroup V₄] [Module ℚ V₄]
    (d₃ : V₃ →ₗ[ℚ] V₂) (d₄ : V₄ →ₗ[ℚ] V₃)
    (B₂ : Module.End ℚ V₂) (B₃ : Module.End ℚ V₃)
    (P₂ : V₂ →ₗ[ℚ] V₃) (P₃ : V₃ →ₗ[ℚ] V₄)
    (hB : d₃.comp B₃ = B₂.comp d₃)
    (hP : d₄.comp P₃ + P₂.comp d₃ = LinearMap.id - B₃)
    (a : V₃) (ha : d₃ a = 0) (N : ℕ) :
    ∃ b : V₄, d₄ b = a - (B₃ ^ N) a := by
  have hcycle (k : ℕ) : d₃ ((B₃ ^ k) a) = 0 :=
    subdivision_pow_preserves_cycle d₃ B₂ B₃ hB a ha k
  have hstep (k : ℕ) :
      d₄ (P₃ ((B₃ ^ k) a)) = (B₃ ^ k) a - (B₃ ^ (k + 1)) a := by
    have hp := LinearMap.congr_fun hP ((B₃ ^ k) a)
    have hp' : d₄ (P₃ ((B₃ ^ k) a)) = (B₃ ^ k) a - B₃ ((B₃ ^ k) a) := by
      simpa only [LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.id_apply, hcycle k, map_zero, add_zero] using hp
    simpa only [pow_succ', Module.End.mul_apply] using hp'
  induction N with
  | zero =>
      refine ⟨0, ?_⟩
      simp only [map_zero, pow_zero, Module.End.one_apply, sub_self]
  | succ N ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + P₃ ((B₃ ^ N) a), ?_⟩
      rw [map_add, hb, hstep N]
      abel

/-- An actual rational singular 3-cycle has a homologous representative in the
span of simplices subordinate to an arbitrary open cover.  All subdivision and
homotopy data are selected internally from ONE actual M664 package. -/
private theorem actual_cycle_has_small_representative
    (T : Type u) [TopologicalSpace T] (𝒰 : Set (Set T))
    (hOpen : ∀ U ∈ 𝒰, IsOpen U) (hCover : ∀ x : T, ∃ U ∈ 𝒰, x ∈ U)
    (a : (actualChains T).X 3) (ha : ((actualChains T).d 3 2).hom a = 0) :
    ∃ aSmall : (actualChains T).X 3,
      ((actualChains T).d 3 2).hom aSmall = 0 ∧
      aSmall ∈ Submodule.span ℚ ((actualIota T 3) ''
        Set.ofPred (fun σ : C(actualDelta 3, T) => ∃ U ∈ 𝒰, Set.range σ ⊆ U)) ∧
      ∃ b : (actualChains T).X 4,
        ((actualChains T).d 4 3).hom b = a - aSmall := by
  classical
  have hPackage :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour.actual_subdivision_degree_four_extension.{u}
  dsimp only at hPackage
  obtain ⟨β, hβ, B, hBformula, hBzero, hBchain, hBnatural, hBsupport, hBrange,
      P, hPzero, hPbase, hPhigher, hPnatural, hPsupport, hSmall,
      B4, hB4formula, hB4chain, hB4natural, hB4support, hB4pow, hSmall4,
      P3, hP3hom, hP3natural, hP3support⟩ := hPackage
  obtain ⟨N, hN⟩ := hSmall T 𝒰 hOpen hCover 3 (by decide) a
  have hB : (((actualChains T).d 3 2).hom).comp (B T 3) =
      (B T 2).comp (((actualChains T).d 3 2).hom) :=
    hBchain T 2 (by decide)
  refine ⟨((B T 3) ^ N) a, ?_, ?_, ?_⟩
  · exact subdivision_pow_preserves_cycle
      ((actualChains T).d 3 2).hom (B T 2) (B T 3) hB a ha N
  · exact hN N le_rfl
  · exact cycle_subdivision_difference_is_boundary
      ((actualChains T).d 3 2).hom ((actualChains T).d 4 3).hom
      (B T 2) (B T 3) (P T 2) (P3 T) hB (hP3hom T) a ha N

end M709SubdivisionSupport
namespace M709ControlledCycleSource

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 : Type u := ULift.{u} E3
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ.{u}
private abbrev chains (Y : Type u) [TopologicalSpace Y] :=
  chainFunctor.obj (TopCat.of Y)

/-- Canonical subtraction across the two definitionally equal actual chain presentations. -/
private instance singular_simplicial_hsub (Y : TopCat.{u}) (n : ℕ) :
    HSub ((chainFunctor.obj Y).X n)
      (((TopCat.toSSet.obj Y).chainComplex RQ).X n) ((chainFunctor.obj Y).X n) where
  hSub a b := a - (show (chainFunctor.obj Y).X n from b)
private abbrev delta (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev singular (Y : Type u) [TopologicalSpace Y] :=
  TopCat.toSSet.obj (TopCat.of Y)
private def unitS (A : SSet.{u}) (n : ℕ) (σ : A.obj (Opposite.op ⦋n⦌)) :
    (SSet.chainComplex A RQ).X n :=
  (A.ιChainComplex (R := RQ) σ).hom (ULift.up (1 : ℚ))
private abbrev unitTop (Y : Type u) [TopologicalSpace Y] (n : ℕ)
    (σ : (singular Y).obj (Opposite.op ⦋n⦌)) : (chains Y).X n :=
  unitS (singular Y) n σ
private def iota (Y : Type u) [TopologicalSpace Y] (n : ℕ) (σ : C(delta n, Y)) :
    (chains Y).X n :=
  unitTop Y n ((TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋n⦌)).symm σ)

private theorem unitS_map {A B : SSet.{u}} (g : A ⟶ B) (n : ℕ)
    (σ : A.obj (Opposite.op ⦋n⦌)) :
    ((SSet.chainComplexMap g RQ).f n).hom (unitS A n σ) =
      unitS B n (g.app (Opposite.op ⦋n⦌) σ) := by
  have h := congrArg
    (fun k : RQ ⟶ (SSet.chainComplex B RQ).X n => k.hom (ULift.up (1 : ℚ)))
    (SSet.ι_chainComplexMap_f A B g RQ σ)
  exact h

private theorem sset_degree_injective {A B : SSet.{u}} (g : A ⟶ B) [Mono g] (n : ℕ) :
    Function.Injective (((SSet.chainComplexMap g RQ).f n).hom) := by
  apply (ModuleCat.mono_iff_injective ((SSet.chainComplexMap g RQ).f n)).mp
  exact inferInstanceAs
    (Mono ((sigmaConst.obj RQ).map (g.app (Opposite.op ⦋n⦌))))

private theorem subset_degree_injective
    (Y : Type u) [TopologicalSpace Y] (T : Set Y) (n : ℕ) :
    Function.Injective (((chainFunctor.map
      (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion Y T)).f n).hom) := by
  let j := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion Y T
  haveI : Mono j := (TopCat.mono_iff_injective j).mpr Subtype.val_injective
  haveI : Mono (TopCat.toSSet.map j) := inferInstance
  exact sset_degree_injective (TopCat.toSSet.map j) n

private theorem cycle_of_image_cycle
    {A B : ChainComplex (ModuleCat.{u} ℚ) ℕ} (g : A ⟶ B)
    (h2 : Function.Injective (g.f 2).hom) (a : A.X 3)
    (ha : (B.d 3 2).hom ((g.f 3).hom a) = 0) : (A.d 3 2).hom a = 0 := by
  apply h2
  rw [map_zero]
  have h := congrArg (fun k : A.X 3 ⟶ B.X 2 => k.hom a) (g.comm 3 2)
  exact h.symm.trans ha

private def finiteCarrier (Y : Type u) [TopologicalSpace Y]
    (F : Finset ((singular Y).obj (Opposite.op ⦋3⦌))) : Set Y :=
  ⋃ σ ∈ F, Set.range (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋3⦌) σ)

/-- The original finite generator span lies in the ACTUAL chain image of its
carrier. This constructs the range witness, rather than assuming support. -/
private theorem finite_carrier_chain_range
    (Y : Type u) [TopologicalSpace Y]
    (F : Finset ((singular Y).obj (Opposite.op ⦋3⦌)))
    (z : (chains Y).X 3)
    (hz : z ∈ Submodule.span ℚ ((unitTop Y 3) '' (F : Set ((singular Y).obj (Opposite.op ⦋3⦌))))) :
    z ∈ LinearMap.range ((chainFunctor.map
      (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
        Y (finiteCarrier Y F))).f 3).hom := by
  apply (show Submodule.span ℚ ((unitTop Y 3) '' (F : Set ((singular Y).obj (Opposite.op ⦋3⦌)))) ≤ _ from ?_) hz
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, hσ, rfl⟩
  have hLand : ∀ w : delta 3,
      (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋3⦌) σ) w ∈ finiteCarrier Y F := by
    intro w
    exact Set.mem_iUnion₂.mpr ⟨σ, hσ, w, rfl⟩
  obtain ⟨τ, hτ⟩ :=
    (M566SmallChainIntersection.actualSimplexSubsetMap_range_iff
      Y (finiteCarrier Y F) (Opposite.op ⦋3⦌) σ).mpr hLand
  refine ⟨unitTop ↥(finiteCarrier Y F) 3 τ, ?_⟩
  change ((SSet.chainComplexMap
      (TopCat.toSSet.map
        (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
          Y (finiteCarrier Y F))) RQ).f 3).hom (unitTop ↥(finiteCarrier Y F) 3 τ) = _
  rw [unitS_map]
  exact congrArg (unitTop Y 3) hτ

private def carrierBall (O : Set X3.{u}) (T : Set ↥O) (ε : ℝ) (t : ↥T) : Set ↥T :=
  (fun p : ↥T => p.val.val.down) ⁻¹' Metric.ball t.val.val.down (ε / 4)

private theorem carrierBall_open (O : Set X3.{u}) (T : Set ↥O) (ε : ℝ) (t : ↥T) :
    IsOpen (carrierBall O T ε t) := by
  have hc : Continuous (fun p : ↥T => p.val.val.down) :=
    continuous_uliftDown.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact Metric.isOpen_ball.preimage hc

private theorem carrierBall_covers (O : Set X3.{u}) (T : Set ↥O) (ε : ℝ) (hε : 0 < ε) :
    ∀ t : ↥T, ∃ U ∈ Set.range (carrierBall O T ε), t ∈ U := by
  intro t
  refine ⟨carrierBall O T ε t, ⟨t, rfl⟩, ?_⟩
  change dist t.val.val.down t.val.val.down < ε / 4
  rw [dist_self]
  exact div_pos hε (by norm_num)

/-- Push an actual chain subordinate to the carrier's relative ε/4-ball cover
into the image of the SAME controlled S. The carrier characterization is the
literal M708 output, used at degree3 only. -/
private theorem controlled_small_chain_range
    (O : Set X3.{u})
    (F : Finset ((singular ↥O).obj (Opposite.op ⦋3⦌))) (ε : ℝ) (hε : 0 < ε)
    (hClear : ∀ (σ : ↥F) (w : delta 3),
      Metric.closedBall
        ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val) w).val.down ε ⊆
          (fun x : E3 => (ULift.up x : X3)) ⁻¹' O)
    (S : (singular ↥O).Subcomplex)
    (hS : ∀ σ : (singular ↥O).obj (Opposite.op ⦋3⦌),
      σ ∈ S.obj (Opposite.op ⦋3⦌) ↔
        ∃ (c : E3) (r : ℝ),
          (∀ w : delta 3,
            ‖((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ) w).val.down - c‖ ≤ r) ∧
          Metric.closedBall c (r + 3 * (ε / 12)) ⊆
            (fun x : E3 => (ULift.up x : X3)) ⁻¹' O)
    (a : (chains ↥(finiteCarrier ↥O F)).X 3)
    (ha : a ∈ Submodule.span ℚ ((iota ↥(finiteCarrier ↥O F) 3) ''
      Set.ofPred (fun σ : C(delta 3, ↥(finiteCarrier ↥O F)) =>
        ∃ U ∈ Set.range (carrierBall O (finiteCarrier ↥O F) ε), Set.range σ ⊆ U))) :
    ((chainFunctor.map
      (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion
        ↥O (finiteCarrier ↥O F))).f 3).hom a ∈
      LinearMap.range ((SSet.chainComplexMap S.ι RQ).f 3).hom := by
  classical
  let T : Set ↥O := finiteCarrier ↥O F
  let j := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion ↥O T
  let j3 := ((chainFunctor.map j).f 3).hom
  have hSpan : Submodule.span ℚ ((iota ↥T 3) ''
      Set.ofPred (fun σ : C(delta 3, ↥T) =>
        ∃ U ∈ Set.range (carrierBall O T ε), Set.range σ ⊆ U)) ≤
      (LinearMap.range ((SSet.chainComplexMap S.ι RQ).f 3).hom).comap j3 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨U, hU, hσU⟩ := hσ
    obtain ⟨center, rfl⟩ := hU
    let τ := (TopCat.toSSetObjEquiv (TopCat.of ↥T) (Opposite.op ⦋3⦌)).symm σ
    let σY := (TopCat.toSSet.map j).app (Opposite.op ⦋3⦌) τ
    have hEval (w : delta 3) :
        (TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σY) w = (σ w).val := by
      change (TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌)
        (M566SmallChainIntersection.actualSimplexSubsetMap ↥O T (Opposite.op ⦋3⦌) τ)) w = _
      rw [M566SmallChainIntersection.actualSimplexSubsetMap_eval]
      exact congrArg (fun f : C(delta 3, ↥T) => (f w).val)
        ((TopCat.toSSetObjEquiv (TopCat.of ↥T) (Opposite.op ⦋3⦌)).apply_symm_apply σ)
    have hCenterClear : Metric.closedBall center.val.val.down ε ⊆
        (fun x : E3 => (ULift.up x : X3)) ⁻¹' O := by
      rcases Set.mem_iUnion₂.mp center.property with ⟨ρ, hρ, w, hw⟩
      have h := hClear ⟨ρ, hρ⟩ w
      simpa only [hw] using h
    have hRadius : ε / 4 + 3 * (ε / 12) ≤ ε := by linarith
    have hσS : σY ∈ S.obj (Opposite.op ⦋3⦌) := by
      apply (hS σY).mpr
      refine ⟨center.val.val.down, ε / 4, ?_, ?_⟩
      · intro w
        rw [hEval]
        have h := hσU (Set.mem_range_self w)
        change dist (σ w).val.val.down center.val.val.down < ε / 4 at h
        exact le_of_lt (by simpa only [dist_eq_norm] using h)
      · intro p hp
        apply hCenterClear
        exact Metric.mem_closedBall.mpr
          (le_trans (Metric.mem_closedBall.mp hp) hRadius)
    let σS : S.toSSet.obj (Opposite.op ⦋3⦌) := ⟨σY, hσS⟩
    refine ⟨unitS S.toSSet 3 σS, ?_⟩
    calc
      ((SSet.chainComplexMap S.ι RQ).f 3).hom (unitS S.toSSet 3 σS) =
          unitS (singular ↥O) 3 σY := unitS_map S.ι 3 σS
      _ = j3 (iota ↥T 3 σ) := (unitS_map (TopCat.toSSet.map j) 3 τ).symm
  exact hSpan ha

private theorem actual_controlled_cycle_lift_from_carrier
    (O : Set X3.{u})
    (F : Finset ((singular ↥O).obj (Opposite.op ⦋3⦌))) (ε : ℝ) (hε : 0 < ε)
    (z : (chains ↥O).X 3)
    (hzF : z ∈ Submodule.span ℚ ((unitTop ↥O 3) '' (F : Set ((singular ↥O).obj (Opposite.op ⦋3⦌)))))
    (hClear : ∀ (σ : ↥F) (w : delta 3),
      Metric.closedBall
        ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val) w).val.down ε ⊆
          (fun x : E3 => (ULift.up x : X3)) ⁻¹' O)
    (S : (singular ↥O).Subcomplex)
    (hS : ∀ σ : (singular ↥O).obj (Opposite.op ⦋3⦌),
      σ ∈ S.obj (Opposite.op ⦋3⦌) ↔
        ∃ (c : E3) (r : ℝ),
          (∀ w : delta 3,
            ‖((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ) w).val.down - c‖ ≤ r) ∧
          Metric.closedBall c (r + 3 * (ε / 12)) ⊆
            (fun x : E3 => (ULift.up x : X3)) ⁻¹' O)
    (hz : ((chains ↥O).d 3 2).hom z = 0) :
    ∃ zS : (SSet.chainComplex S.toSSet RQ).X 3,
      ((SSet.chainComplex S.toSSet RQ).d 3 2).hom zS = 0 ∧
      ∃ b4 : (chains ↥O).X 4,
        ((chains ↥O).d 4 3).hom b4 =
          z - ((SSet.chainComplexMap S.ι RQ).f 3).hom zS := by
  classical
  let T : Set ↥O := finiteCarrier ↥O F
  let jTop := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion ↥O T
  let j : chains ↥T ⟶ chains ↥O := chainFunctor.map jTop
  obtain ⟨zT, hzT⟩ := finite_carrier_chain_range ↥O F z hzF
  have hzTcycle : ((chains ↥T).d 3 2).hom zT = 0 := by
    apply cycle_of_image_cycle j (subset_degree_injective ↥O T 2) zT
    rw [hzT, hz]
  let 𝒰 : Set (Set ↥T) := Set.range (carrierBall O T ε)
  have hOpen : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨center, rfl⟩
    exact carrierBall_open O T ε center
  have hCover : ∀ t : ↥T, ∃ U ∈ 𝒰, t ∈ U := carrierBall_covers O T ε hε
  obtain ⟨aSmall, hSmallCycle, hSmall, bT, hbT⟩ :=
    M709SubdivisionSupport.actual_cycle_has_small_representative ↥T 𝒰 hOpen hCover zT hzTcycle
  have hRange := controlled_small_chain_range O F ε hε hClear S hS aSmall hSmall
  obtain ⟨zS, hzS⟩ := hRange
  let iS := SSet.chainComplexMap S.ι RQ
  have hImageCycle : ((chains ↥O).d 3 2).hom ((iS.f 3).hom zS) = 0 := by
    rw [hzS]
    have h := congrArg
      (fun f : (chains ↥T).X 3 ⟶ (chains ↥O).X 2 => f.hom aSmall) (j.comm 3 2)
    change ((chains ↥O).d 3 2).hom ((j.f 3).hom aSmall) =
      (j.f 2).hom (((chains ↥T).d 3 2).hom aSmall) at h
    rw [hSmallCycle, map_zero] at h
    exact h
  have hzScycle := cycle_of_image_cycle iS (sset_degree_injective S.ι 2) zS hImageCycle
  refine ⟨zS, hzScycle, (j.f 4).hom bT, ?_⟩
  have h := congrArg
    (fun f : (chains ↥T).X 4 ⟶ (chains ↥O).X 3 => f.hom bT) (j.comm 4 3)
  calc
    ((chains ↥O).d 4 3).hom ((j.f 4).hom bT) =
        (j.f 3).hom (((chains ↥T).d 4 3).hom bT) := h
    _ = (j.f 3).hom (zT - aSmall) := by rw [hbT]
    _ = z - ((iS.f 3).hom zS) := by rw [map_sub, hzT, ← hzS]

end M709ControlledCycleSource

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualControlledCycleLift
open M709ControlledCycleSource

/-- Retains ONE actual M708 rounding package and adds an actual controlled
cycle homologous to the original 3-cycle by an ambient 4-chain. -/
theorem actual_controlled_cycle_lift :
let E := EuclideanSpace ℝ (Fin 3)
let X : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
∀ (O : Set X), IsOpen O →
let Y : TopCat.{u} := TopCat.of ↥O
let Sing := TopCat.toSSet.obj Y
let gen : Sing.obj (Opposite.op ⦋3⦌) → (C.obj Y).X 3 := fun σ =>
  (Sing.ιChainComplex (R := R) σ).hom (ULift.up (1 : ℚ) : ULift.{u} ℚ)
∀ z : (C.obj Y).X 3,
∃ (F : Finset (Sing.obj (Opposite.op ⦋3⦌))) (ε : ℝ), 0 < ε ∧
  z ∈ Submodule.span ℚ (gen '' (F : Set (Sing.obj (Opposite.op ⦋3⦌)))) ∧
  (∀ (σ : ↥F) (w : StdSimplex ℝ (Fin 4)),
    Metric.closedBall ((Y.toSSetObjEquiv (Opposite.op ⦋3⦌) σ.val) w).val.down ε ⊆
      (fun x : E => (ULift.up x : X)) ⁻¹' O) ∧
  ∃ (S : Sing.Subcomplex) (B : S.toSSet ⟶ Sing),
    (∀ (n : ℕ) (σ : Sing.obj (Opposite.op ⦋n⦌)),
      σ ∈ S.obj (Opposite.op ⦋n⦌) ↔
        ∃ (c : E) (r : ℝ),
          (∀ w : StdSimplex ℝ (Fin (n + 1)),
            ‖((Y.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) w).val.down - c‖ ≤ r) ∧
          Metric.closedBall c (r + 3 * (ε / 12)) ⊆
            (fun x : E => (ULift.up x : X)) ⁻¹' O) ∧
    (∀ (n : ℕ) (σ : ↥(S.obj (Opposite.op ⦋n⦌)))
        (w : StdSimplex ℝ (Fin (n + 1))),
      ((Y.toSSetObjEquiv (Opposite.op ⦋n⦌) (B.app (Opposite.op ⦋n⦌) σ)) w).val.down =
        ∑ i : Fin (n + 1), w.weights i •
          WithLp.toLp 2 (fun j : Fin 3 => (ε / 12) *
            (Int.floor
              ((((Y.toSSetObjEquiv (Opposite.op ⦋n⦌) σ.val)
                (StdSimplex.single i)).val.down j) / (ε / 12)) : ℝ))) ∧
    ∃ P : _root_.Homotopy
      (SSet.chainComplexMap S.ι R) (SSet.chainComplexMap B R),
      (∀ (zS : (SSet.chainComplex S.toSSet R).X 3),
        ((SSet.chainComplex S.toSSet R).d 3 2).hom zS = 0 →
        ∃ b : (C.obj Y).X 4,
          ((C.obj Y).d 4 3).hom b =
            ((SSet.chainComplexMap S.ι R).f 3).hom zS -
            ((SSet.chainComplexMap B R).f 3).hom zS) ∧
      (((C.obj Y).d 3 2).hom z = 0 →
        ∃ zS : (SSet.chainComplex S.toSSet R).X 3,
          ((SSet.chainComplex S.toSSet R).d 3 2).hom zS = 0 ∧
          ∃ b4 : (C.obj Y).X 4,
            ((C.obj Y).d 4 3).hom b4 =
              z - ((SSet.chainComplexMap S.ι R).f 3).hom zS)
 := by
  dsimp only
  intro O hO z
  obtain ⟨F, ε, hε, hzF, hClear, S, B, hS, hB, P, hP⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualControlledGridRounding.actual_controlled_grid_rounding.{u} O hO z
  refine ⟨F, ε, hε, hzF, hClear, S, B, hS, hB, P, hP, ?_⟩
  intro hz
  exact actual_controlled_cycle_lift_from_carrier O F ε hε z hzF hClear S (hS 3) hz

end KnotHolonomy.ProofExecution20261021.Task0304ActualControlledCycleLift
