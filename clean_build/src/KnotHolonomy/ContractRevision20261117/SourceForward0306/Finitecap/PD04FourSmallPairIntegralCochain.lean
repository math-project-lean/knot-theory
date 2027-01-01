import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCupSmallDenominator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 PD05
abbrev small4 := smallIntersectionPair (blockZero false) (blockZero true)
abbrev ambient4D := ambientSmallDenominator (X:=TopCat.of (V 4)) (blockZero false) (blockZero true)
theorem small4_projection_kills (k : ℕ) (s : integralSingularSimplex k (V 4)) (hs : s ∈ ambient4D.obj _) :
    (((small4.chainComplexπ CZ).f k).hom) (integralSimplexChain k s) = 0 := by
  unfold ambient4D at hs
  rw [←smallDenominator_ambientRange] at hs
  obtain ⟨t,rfl⟩ := hs
  have h := SSet.ι_chainComplexMap_f small4.left small4.right small4.hom CZ t
  have v := ConcreteCategory.congr_hom h (ULift.up (1:ℤ))
  have z := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f k) (small4.cokernelCoforkChainComplex CZ).condition) ((small4.left.ιChainComplex t (R:=CZ)).hom (ULift.up (1:ℤ)))
  exact (congrArg ((small4.chainComplexπ CZ).f k).hom v.symm).trans z
theorem small4_descends (L : planePointChains.X 2 →ₗ[ℤ] ℤ) :
    ∃ Z : (small4.chainComplex CZ).X 4 →ₗ[ℤ] ℤ, ∀ v : Chain 4 (V 4),
      Z (((small4.chainComplexπ CZ).f 4).hom v) = fourClosedCup L v := by
  let F : (small4.right.chainComplex CZ).X 4 ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (fourClosedCup L)
  have vanish : (SSet.chainComplexMap small4.hom CZ).f 4 ≫ F = 0 := by
    apply SSet.chainComplex_hom_ext;intro t
    rw [←Category.assoc,SSet.ι_chainComplexMap_f,comp_zero]
    let s : integralSingularSimplex 4 (V 4) := small4.hom.app _ t
    have hs : s ∈ ambient4D.obj _ := by unfold ambient4D; rw [←smallDenominator_ambientRange];exact ⟨t,rfl⟩
    let H := small4.right.ιChainComplex (R:=CZ) s ≫ F
    have one : H.hom (ULift.up (1:ℤ)) = 0 := fourClosedCup_small_generator L s hs
    apply ModuleCat.hom_ext;ext x
    change H.hom x = 0
    have ex : x = x.down • (ULift.up (1:ℤ) : ULift ℤ) := ULift.ext (by simp)
    calc
      _ = H.hom (x.down • (ULift.up (1:ℤ) : ULift ℤ)) := congrArg H.hom ex
      _ = 0 := by rw [map_zsmul,one,smul_zero]
  obtain ⟨g,hg⟩ := CokernelCofork.IsColimit.desc' (small4.isColimitCokernelCoforkChainComplexX CZ 4) F vanish
  exact ⟨g.hom,fun v => ConcreteCategory.congr_hom hg v⟩
#print axioms small4_projection_kills
#print axioms small4_descends
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
