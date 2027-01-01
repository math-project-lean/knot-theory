import CT01LiteralRationalChainDenominators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000
set_option maxRecDepth 1024
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralRationalLocalization
open CT01LiteralIntegralRationalAbsolute
section Generic
def Clears {P Q : ModuleCat ℤ} (f : P ⟶ Q) := ∀ y : Q,∃ m : ℕ,0 < m ∧ ∃ x : P,m • y = f.hom x
def TorsionKernel {P Q : ModuleCat ℤ} (f : P ⟶ Q) := ∀ x : P, f.hom x=0 → ∃ m : ℕ,0<m ∧ m • x=0
variable {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
theorem clears_homology (d2 : Clears φ.τ₂) (k3 : TorsionKernel φ.τ₃) : Clears (ShortComplex.homologyMap φ) := by
  intro y
  obtain ⟨u,rfl⟩ := moduleHomologyClass_surjective T y
  obtain ⟨m,hm,x,hx⟩ := d2 u.val
  have hu : T.g.hom u.val = 0 := u.property
  have z : φ.τ₃.hom (S.g.hom x) = 0 := by
    rw [show φ.τ₃.hom (S.g.hom x) = T.g.hom (φ.τ₂.hom x) from (ConcreteCategory.congr_hom φ.comm₂₃ x).symm,
      ← hx,map_nsmul,hu,smul_zero]
  obtain ⟨l,hl,hh⟩ := k3 _ z
  let w : S.g.hom.ker := ⟨l • x,by change S.g.hom (l • x) = 0; rw [map_nsmul,hh]⟩
  refine ⟨l*m,Nat.mul_pos hl hm,moduleHomologyClass S w,?_⟩
  rw [moduleHomologyClass_map,← map_nsmul]
  apply congrArg (moduleHomologyClass T)
  apply Subtype.ext
  change (l*m) • u.val = φ.τ₂.hom (l • x)
  rw [map_nsmul,mul_smul,hx]
theorem torsion_kernel_homology (d1 : Clears φ.τ₁) (k2 : TorsionKernel φ.τ₂) : TorsionKernel (ShortComplex.homologyMap φ) := by
  intro y
  obtain ⟨u,rfl⟩ := moduleHomologyClass_surjective S y
  intro eq
  rw [moduleHomologyClass_map] at eq
  obtain ⟨b,hb⟩ := (moduleHomologyClass_eq_zero_iff T _).mp eq
  obtain ⟨m,hm,a,ha⟩ := d1 b
  have h : φ.τ₂.hom (m • u.val - S.f.hom a) = 0 := by
    rw [map_sub,map_nsmul,sub_eq_zero]
    change m • (moduleCycleMap φ u).val = _
    rw [← hb,← map_nsmul,ha]
    exact ConcreteCategory.congr_hom φ.comm₁₂ a
  obtain ⟨l,hl,hh⟩ := k2 _ h
  refine ⟨l*m,Nat.mul_pos hl hm,?_⟩
  rw [← map_nsmul]
  apply (moduleHomologyClass_eq_zero_iff S _).mpr
  refine ⟨l • a,?_⟩
  change S.f.hom (l • a) = (l*m) • u.val
  rw [map_nsmul,mul_smul]
  rw [smul_sub,sub_eq_zero] at hh
  exact hh.symm
end Generic
variable {X : Type} [TopologicalSpace X]
theorem actual_relative_integer_to_rational (A : Set X) (n : ℕ) :
    Clears (integerToRationalRelativeH A n) ∧ TorsionKernel (integerToRationalRelativeH A n) := by
  let Q := (qSubsetPair A).chainComplex coeff
  let f := rationalizeRelative A
  have den (j : ℕ) : Clears (f.f j) := by
    intro y
    obtain ⟨m,hm,b,hb⟩ := relative_chain_denominator A j y
    refine ⟨m,hm,b,?_⟩
    change m • y = ((rationalizeRelative A).f j).hom b
    exact (Nat.cast_smul_eq_nsmul ℚ m (show ((qSubsetPair A).chainComplex coeff).X j from y)).symm.trans hb
  have tors (j : ℕ) : TorsionKernel (f.f j) := relative_coefficient_kernel_torsion A j
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map f
  have d : Clears (HomologicalComplex.homologyMap f n) := clears_homology φ (den _) (tors _)
  have k : TorsionKernel (HomologicalComplex.homologyMap f n) := torsion_kernel_homology φ (den _) (tors _)
  let e := (asIntegerHomologyNat n).app Q
  constructor
  · intro y
    obtain ⟨m,hm,b,hb⟩ := d (e.inv.hom y)
    refine ⟨m,hm,b,?_⟩
    have q := congrArg e.hom.hom hb
    rw [map_nsmul,show e.hom.hom (e.inv.hom y) = y from ConcreteCategory.congr_hom e.inv_hom_id y] at q
    exact q
  · intro b hb
    apply k b
    apply e.toLinearEquiv.injective
    exact hb.trans (map_zero _).symm
theorem absolute_homology_clears_denominators (n : ℕ) :
    Clears (integerToRationalAbsoluteH X n) := by
  let Q := awQChains (TopCat.of X)
  let f := basisCoefficientChain X
  have den (j : ℕ) : Clears (f.f j) := by
    intro y
    obtain ⟨m,hm,b,hb⟩ := absolute_chain_denominator j y
    refine ⟨m,hm,b,?_⟩
    change m • y = fromIntegerBasis j b
    exact (Nat.cast_smul_eq_nsmul ℚ m (show Q.X j from y)).symm.trans hb
  have tors (j : ℕ) : TorsionKernel (f.f j) := by
    intro y hy
    have h : fromIntegerBasis j y = fromIntegerBasis j 0 := hy.trans (map_zero _).symm
    exact ⟨1,by decide,by rw [integer_coefficient_injective j h,one_smul]⟩
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map f
  have d : Clears (HomologicalComplex.homologyMap f n) := clears_homology φ (den _) (tors _)
  let e := (asIntegerHomologyNat n).app Q
  intro y
  obtain ⟨m,hm,b,hb⟩ := d (e.inv.hom y)
  refine ⟨m,hm,b,?_⟩
  have q := congrArg e.hom.hom hb
  rw [map_nsmul,show e.hom.hom (e.inv.hom y) = y from ConcreteCategory.congr_hom e.inv_hom_id y] at q
  exact q

#print axioms absolute_homology_clears_denominators
#print axioms clears_homology
#print axioms torsion_kernel_homology
#print axioms actual_relative_integer_to_rational
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralRationalLocalization
