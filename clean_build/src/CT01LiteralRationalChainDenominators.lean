import CT01LiteralIntegralRationalRelative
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
variable {C V : Type*} [AddCommGroup C] [AddCommGroup V] [Module ℚ V]
def fractionSpan (f : C →+ V) : Submodule ℚ V where
  carrier := {v | ∃ m : ℕ,0 < m ∧ ∃ c : C, (m:ℚ) • v = f c}
  zero_mem' := ⟨1,by decide,0,by simp⟩
  add_mem' := by
    rintro a b ⟨m,hm,c,ec⟩ ⟨n,hn,d,ed⟩
    refine ⟨m*n,Nat.mul_pos hm hn,n • c + m • d,?_⟩
    rw [map_add,map_nsmul,map_nsmul,Nat.cast_mul,smul_add,mul_comm (m:ℚ),mul_smul,ec,
      mul_comm (n:ℚ),mul_smul,ed]
    simp only [Nat.cast_smul_eq_nsmul]
  smul_mem' := by
    rintro q v ⟨m,hm,c,ec⟩
    refine ⟨q.den*m,Nat.mul_pos q.den_pos hm,q.num • c,?_⟩
    rw [Nat.cast_mul,smul_smul,map_zsmul,← ec,← Int.cast_smul_eq_zsmul ℚ,smul_smul]
    congr 1
    calc
      (q.den : ℚ) * m * q = (q * q.den) * m := by ring
      _ = (q.num : ℚ) * m := by rw [Rat.mul_den_eq_num]
theorem fromInteger_fraction (f : C →+ V) (c : C) : f c ∈ fractionSpan f := ⟨1,by decide,c,by simp⟩
variable {X : Type} [TopologicalSpace X]
def rationalValueArrow (q : ℚ) : coeff ⟶ coeff :=
  ModuleCat.ofHom (q • (LinearMap.id : coeff →ₗ[ℚ] coeff))
def rationalCochainOnIntegral (k : ℕ) (φ : Chain k X →+ ULift.{0} ℚ) : (awQChains (TopCat.of X)).X k ⟶ coeff :=
  Sigma.desc (fun σ : integralSingularSimplex k X => rationalValueArrow (φ (integralSimplexChain k σ)).down)

theorem rationalCochainOnIntegral_unit (k : ℕ) (φ : Chain k X →+ ULift.{0} ℚ) (σ : integralSingularSimplex k X) :
    (rationalCochainOnIntegral k φ).hom (unitQ k σ) = φ (integralSimplexChain k σ) := by
  have h : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ rationalCochainOnIntegral k φ =
      rationalValueArrow (φ (integralSimplexChain k σ)).down := by simp [rationalCochainOnIntegral,SSet.ιChainComplex]
  apply (ConcreteCategory.congr_hom h (ULift.up (1:ℚ))).trans
  apply ULift.ext
  change _ * 1 = _
  rw [mul_one]

theorem rationalCochainOnIntegral_readback (k : ℕ) (φ : Chain k X →+ ULift.{0} ℚ) (c : Chain k X) :
    (rationalCochainOnIntegral k φ).hom (fromIntegerBasis k c) = φ c := by
  let L := (rationalCochainOnIntegral k φ).hom.toAddMonoidHom.comp (fromIntegerBasis k)
  have e : L = φ := integerBasis_ext _ _ (fun σ => by
    change (rationalCochainOnIntegral k φ).hom (fromIntegerBasis k (integralSimplexChain k σ)) = _
    rw [fromIntegerBasis_simplex,rationalCochainOnIntegral_unit])
  exact DFunLike.congr_fun e c

theorem integer_coefficient_injective (k : ℕ) : Injective (fromIntegerBasis (X:=X) k) := by
  intro a b eq
  let B := integralSingularChainBasis k X
  apply B.repr.injective
  ext σ
  let φ : Chain k X →+ ULift.{0} ℚ :=
    { toFun := fun v => ULift.up ((B.repr v σ : ℤ) : ℚ)
      map_zero' := ULift.ext (by simp)
      map_add' := fun x y => ULift.ext (by simp) }
  have e := congrArg (rationalCochainOnIntegral k φ).hom eq
  rw [rationalCochainOnIntegral_readback,rationalCochainOnIntegral_readback] at e
  have ee := congrArg ULift.down e
  change ((B.repr a σ : ℤ) : ℚ) = ((B.repr b σ : ℤ) : ℚ) at ee
  exact_mod_cast ee
theorem absolute_chain_denominator (n : ℕ) (v : (awQChains (TopCat.of X)).X n) :
    ∃ m : ℕ,0 < m ∧ ∃ c : Chain n X, (m:ℚ) • v = fromIntegerBasis n c := by
  let D := fractionSpan (fromIntegerBasis (X:=X) n)
  let V := (awQChains (TopCat.of X)).X n
  let π : V ⟶ ModuleCat.of ℚ (V ⧸ D) := ModuleCat.ofHom D.mkQ
  have eq : π = 0 := by
    apply (TopCat.toSSet.obj (TopCat.of X)).chainComplex_hom_ext
    intro σ
    ext a
    have h : (unitQ n σ) ∈ D := (fromIntegerBasis_simplex n σ) ▸ (fromInteger_fraction (fromIntegerBasis n) (integralSimplexChain n σ))
    let i : coeff ⟶ V := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ
    have ha : i.hom a = a.down • unitQ n σ := by
      change i.hom a = a.down • i.hom (ULift.up (1:ℚ))
      rw [← map_smul]
      apply congrArg i.hom
      apply ULift.ext
      change a.down = a.down * 1
      simp
    change D.mkQ (i.hom a) = 0
    rw [ha]
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact D.smul_mem _ h
  have hv : v ∈ D := by
    have hv := ConcreteCategory.congr_hom eq v
    change D.mkQ v = 0 at hv
    have hk := LinearMap.mem_ker.mpr hv
    rwa [Submodule.ker_mkQ] at hk
  exact hv
theorem relative_chain_denominator (A : Set X) (n : ℕ) (v : ((qSubsetPair A).chainComplex coeff).X n) :
    ∃ m : ℕ,0 < m ∧ ∃ c : (integralRelativeChains A).X n, (m:ℚ) • v = ((rationalizeRelative A).f n).hom c := by
  let π := (qSubsetπ A).f n
  obtain ⟨u,rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance v
  obtain ⟨m,hm,b,hb⟩ := absolute_chain_denominator n u
  refine ⟨m,hm,((integralRelativeChainSequence A).g.f n).hom b,?_⟩
  have h := congrArg (fun f : integralSingularChains X ⟶ asIntegerComplex.obj ((qSubsetPair A).chainComplex coeff) =>
    (f.f n).hom b) (rationalizeRelative_proj A)
  exact ((π.hom.map_smul _ _).symm.trans (congrArg π.hom hb)).trans h.symm
theorem actual_q_rel_zero (A : Set X) (n : ℕ) (b : (awQChains (TopCat.of X)).X n)
    (hb : ((qSubsetπ A).f n).hom b = 0) :
    ∃ c, ((qPush (TopCat.ofHom (singularSubspaceInclusion A))).f n).hom c = b := by
  let S := (qSubsetPair A).chainComplexShortComplex coeff
  let F := HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) n
  have h := ((qSubsetPair A).shortExact_chainComplexShortComplex coeff).map F
  exact (ShortComplex.moduleCat_exact_iff _).mp h.exact b hb
theorem relative_coefficient_kernel_torsion (A : Set X) (n : ℕ) (v : (integralRelativeChains A).X n)
    (hv : ((rationalizeRelative A).f n).hom v = 0) :
    ∃ m : ℕ,0 < m ∧ m • v = 0 := by
  let i := singularSubspaceInclusion A
  let π := (integralRelativeChainSequence A).g.f n
  obtain ⟨b,rfl⟩ := chainCokernelπ_surjective (integralSingularChainMap i) n v
  have hb := congrArg (fun f : integralSingularChains X ⟶ asIntegerComplex.obj ((qSubsetPair A).chainComplex coeff) =>
    (f.f n).hom b) (rationalizeRelative_proj A)
  have hz : ((qSubsetπ A).f n).hom (fromIntegerBasis n b) = 0 := hb.symm.trans hv
  obtain ⟨u,hu⟩ := actual_q_rel_zero A n _ hz
  obtain ⟨m,hm,c,hc⟩ := absolute_chain_denominator n u
  let f := ((qPush (TopCat.ofHom i)).f n).hom
  have h : fromIntegerBasis n (m • b) = fromIntegerBasis n (((integralSingularChainMap i).f n).hom c) := by
    rw [map_nsmul,← fromIntegerBasis_natural]
    change m • fromIntegerBasis n b = f (fromIntegerBasis n c)
    rw [← hc,f.map_smul,show f u = _ from hu,Nat.cast_smul_eq_nsmul]
  have eq := integer_coefficient_injective n h
  refine ⟨m,hm,?_⟩
  change m • π.hom b = 0
  rw [← map_nsmul π.hom,eq]
  exact ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f n) (integralRelativeChainSequence A).zero) c
#print axioms integer_coefficient_injective
#print axioms absolute_chain_denominator
#print axioms relative_chain_denominator
#print axioms relative_coefficient_kernel_torsion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralRationalLocalization
