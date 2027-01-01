import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightCupSmallDenominator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 PD05
abbrev small8 := smallIntersectionPair (blockZero44 false) (blockZero44 true)
abbrev ambient8D := ambientSmallDenominator (X:=TopCat.of (V 8)) (blockZero44 false) (blockZero44 true)
theorem small8_projection_kills (k : ℕ) (s : integralSingularSimplex k (V 8)) (hs : s ∈ ambient8D.obj _) :
    (((small8.chainComplexπ CZ).f k).hom) (integralSimplexChain k s) = 0 := by
  unfold ambient8D at hs
  rw [←smallDenominator_ambientRange] at hs
  obtain ⟨t,rfl⟩ := hs
  have h := SSet.ι_chainComplexMap_f small8.left small8.right small8.hom CZ t
  have v := ConcreteCategory.congr_hom h (ULift.up (1:ℤ))
  have z := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f k) (small8.cokernelCoforkChainComplex CZ).condition) ((small8.left.ιChainComplex t (R:=CZ)).hom (ULift.up (1:ℤ)))
  exact (congrArg ((small8.chainComplexπ CZ).f k).hom v.symm).trans z
theorem small8_descends (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) :
    ∃ Z : (small8.chainComplex CZ).X 8 →ₗ[ℤ] ℤ, ∀ v : Chain 8 (V 8),
      Z (((small8.chainComplexπ CZ).f 8).hom v) = eightClosedCup L v := by
  let F : (small8.right.chainComplex CZ).X 8 ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (eightClosedCup L)
  have vanish : (SSet.chainComplexMap small8.hom CZ).f 8 ≫ F = 0 := by
    apply SSet.chainComplex_hom_ext;intro t
    rw [←Category.assoc,SSet.ι_chainComplexMap_f,comp_zero]
    let s : integralSingularSimplex 8 (V 8) := small8.hom.app _ t
    have hs : s ∈ ambient8D.obj _ := by unfold ambient8D; rw [←smallDenominator_ambientRange];exact ⟨t,rfl⟩
    let H := small8.right.ιChainComplex (R:=CZ) s ≫ F
    have one : H.hom (ULift.up (1:ℤ)) = 0 := eightClosedCup_small_generator L s hs
    apply ModuleCat.hom_ext;ext x
    change H.hom x = 0
    have ex : x = x.down • (ULift.up (1:ℤ) : ULift ℤ) := ULift.ext (by simp)
    calc
      _ = H.hom (x.down • (ULift.up (1:ℤ) : ULift ℤ)) := congrArg H.hom ex
      _ = 0 := by rw [map_zsmul,one,smul_zero]
  obtain ⟨g,hg⟩ := CokernelCofork.IsColimit.desc' (small8.isColimitCokernelCoforkChainComplexX CZ 8) F vanish
  exact ⟨g.hom,fun v => ConcreteCategory.congr_hom hg v⟩
#print axioms small8_projection_kills
#print axioms small8_descends
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
