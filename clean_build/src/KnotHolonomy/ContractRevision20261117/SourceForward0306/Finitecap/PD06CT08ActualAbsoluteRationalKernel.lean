import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ActualRelativeHomologyLocalization
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap PD04
variable {X : Type} [TopologicalSpace X]

/-- Integral to rational coefficients on the actual unnormalized absolute
complex, not a rank comparison or a new chain model. -/
def ct08ActualAbsoluteZQ (n : ℕ) :
    (integralSingularChains X).homology n ⟶
      asIntegerModule.obj ((awQChains (TopCat.of X)).homology n) :=
  HomologicalComplex.homologyMap (basisCoefficientChain X) n ≫
    ((asIntegerHomologyNat n).app (awQChains (TopCat.of X))).hom

theorem ct08_actual_absolute_coefficient_torsion_kernel (n : ℕ) :
    TorsionKernel (ct08ActualAbsoluteZQ (X:=X) n) := by
  let f := basisCoefficientChain X
  have den (k : ℕ) : Clears (f.f k) := by
    intro y
    obtain ⟨m,hm,b,hb⟩ := absolute_chain_denominator k y
    refine ⟨m,hm,b,?_⟩
    change m • y = (fromIntegerBasis (X:=X) k) b
    exact (Nat.cast_smul_eq_nsmul ℚ m (show (awQChains (TopCat.of X)).X k from y)).symm.trans hb
  have ker (k : ℕ) : TorsionKernel (f.f k) := by
    intro b hb
    refine ⟨1,by decide,?_⟩
    rw [one_nsmul]
    apply integer_coefficient_injective (X:=X) k
    exact hb.trans (map_zero _).symm
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map f
  have H : TorsionKernel (HomologicalComplex.homologyMap f n) := torsion_kernel_homology φ (den _) (ker _)
  let e := (asIntegerHomologyNat n).app (awQChains (TopCat.of X))
  intro v hv
  apply H v
  apply e.toLinearEquiv.injective
  exact hv.trans (map_zero _).symm

theorem ct08_actual_absolute_coefficient_clears (n : ℕ) :
    Clears (ct08ActualAbsoluteZQ (X:=X) n) := by
  let f := basisCoefficientChain X
  have den (k : ℕ) : Clears (f.f k) := by
    intro y
    obtain ⟨m,hm,b,hb⟩ := absolute_chain_denominator k y
    refine ⟨m,hm,b,?_⟩
    change m • y = (fromIntegerBasis (X:=X) k) b
    exact (Nat.cast_smul_eq_nsmul ℚ m (show (awQChains (TopCat.of X)).X k from y)).symm.trans hb
  have ker (k : ℕ) : TorsionKernel (f.f k) := by
    intro b hb
    refine ⟨1,by decide,?_⟩
    rw [one_nsmul]
    apply integer_coefficient_injective (X:=X) k
    exact hb.trans (map_zero _).symm
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map f

  have H : Clears (HomologicalComplex.homologyMap f n) := clears_homology φ (den _) (ker _)
  let e := (asIntegerHomologyNat n).app (awQChains (TopCat.of X))
  intro y
  obtain ⟨m,hm,b,hb⟩ := H (e.inv.hom y)
  refine ⟨m,hm,b,?_⟩
  have q := congrArg e.hom.hom hb
  rw [map_nsmul,show e.hom.hom (e.inv.hom y) = y from ConcreteCategory.congr_hom e.inv_hom_id y] at q
  exact q

theorem ct08_actual_absolute_ZQ_injective_of_no_torsion (n : ℕ)
    (nt : ∀ v : (integralSingularChains X).homology n, ∀ m : ℕ, 0 < m → m • v = 0 → v = 0) :
    Function.Injective (ct08ActualAbsoluteZQ (X:=X) n).hom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨m,hm,z⟩ := ct08_actual_absolute_coefficient_torsion_kernel (X:=X) n v hv
  exact nt v m hm z

theorem ct08_actual_absolute_ZQ_natural {Y : Type} [TopologicalSpace Y]
    (f : C(X,Y)) (n : ℕ) :
    HomologicalComplex.homologyMap (integralSingularChainMap f) n ≫
      ct08ActualAbsoluteZQ (X:=Y) n =
        ct08ActualAbsoluteZQ (X:=X) n ≫ asIntegerModule.map
          (HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) n) := by
  let H := integerHomology n
  have h := congrArg H.map (basisCoefficientChain_natural f)
  simp only [Functor.map_comp] at h
  change H.map _ ≫ H.map _ ≫ _ = (H.map _ ≫ _) ≫ _
  rw [←Category.assoc,h,Category.assoc,Category.assoc]
  exact congrArg (fun m => H.map (basisCoefficientChain X) ≫ m)
    ((asIntegerHomologyNat n).hom.naturality (qPush (TopCat.ofHom f)))

#print axioms ct08ActualAbsoluteZQ
#print axioms ct08_actual_absolute_coefficient_torsion_kernel
#print axioms ct08_actual_absolute_coefficient_clears
#print axioms ct08_actual_absolute_ZQ_injective_of_no_torsion
#print axioms ct08_actual_absolute_ZQ_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
