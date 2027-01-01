import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04HigherIntegralCycleSplitting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04GenuinePlaneIntegralCocycle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
theorem original_integral_dual_lift {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (proj : ∀ j, Module.Projective R (C.X j)) (conn : ∀ j,j ≤ k → Subsingleton (C.sc j).homology)
    (F : C.homology (k+1) →ₗ[R] R) : ∃ L : C.X (k+1) →ₗ[R] R,
    (∀ w,L ((C.d (k+2) (k+1)).hom w) = 0) ∧ ∀ z : (C.sc (k+1)).g.hom.ker, L z.val = F (moduleHomologyClass _ z) := by
  letI : Subsingleton (C.sc 0).homology := conn 0 (by omega)
  have ker (n : ℕ) (v : C.X (n+1)) : (C.d (n+1) n).hom v = 0 ↔ v ∈ (C.sc (n+1)).g.hom.ker := by
    change _ ↔ (C.dFrom (n+1)).hom v = 0
    rw [C.dFrom_eq (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)]
    let e := C.xNextIso (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)
    change _ ↔ e.inv.hom ((C.d (n+1) n).hom v) = 0
    constructor
    · intro h; rw [h,map_zero]
    · intro h; exact e.toLinearEquiv.symm.injective (h.trans (map_zero _).symm)
  have ran (n : ℕ) (v : C.X n) : (∃ w,(C.sc n).f.hom w = v) ↔ (∃ w,(C.d (n+1) n).hom w = v) := by
    change (∃ w,(C.dTo n).hom w = v) ↔ _
    let e := C.xPrevIso (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)
    rw [C.dTo_eq (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)]
    change (∃ w,(C.d (n+1) n).hom (e.hom.hom w) = v) ↔ _
    constructor
    · rintro ⟨w,h⟩; exact ⟨_,h⟩
    · rintro ⟨w,h⟩; exact ⟨e.inv.hom w,by rwa [show e.hom.hom (e.inv.hom w) = w from ConcreteCategory.congr_hom e.inv_hom_id w]⟩
  have sur : Surjective (C.d 1 0).hom := by
    intro v
    have hz : (C.sc 0).g.hom v = 0 := by
      change (C.d 0 ((ComplexShape.down ℕ).next 0)).hom v = 0
      rw [C.shape 0 _ (by change ¬ _ + 1 = 0; omega)]; rfl
    let z : (C.sc 0).g.hom.ker := ⟨v,hz⟩
    exact (ran _ _).1 ((moduleHomologyClass_eq_zero_iff _ z).1 (Subsingleton.elim _ _))
  have rangeP (j : ℕ) (hj : j ≤ k) : Module.Projective R (C.d (j+1) j).hom.range := by
    induction j with
    | zero =>
      have h := LinearMap.range_eq_top.mpr sur
      letI := proj 0
      let top : (⊤ : Submodule R (C.X 0)) ≃ₗ[R] C.X 0 := Submodule.topEquiv
      let T := (LinearEquiv.ofEq _ _ h).trans top
      exact Module.Projective.of_split T.toLinearMap T.symm.toLinearMap (by ext x;simp)
    | succ j ih =>
      letI := ih (by omega)
      letI := proj (j+1)
      letI : Subsingleton (C.sc (j+1)).homology := conn _ hj
      apply projective_range_step _ (C.d (j+1) j).hom
      ext v;constructor
      · rintro ⟨x,rfl⟩; exact ConcreteCategory.congr_hom (C.d_comp_d (j+2) (j+1) j) x
      · intro hv
        let z : (C.sc (j+1)).g.hom.ker := ⟨v,(ker j _).1 hv⟩
        exact (ran _ _).1 ((moduleHomologyClass_eq_zero_iff _ z).1 (Subsingleton.elim _ _))
  letI := rangeP k le_rfl
  letI := proj (k+1)
  obtain ⟨pr,hpr⟩ := (kernel_split_of_range_projective (C.d (k+1) k).hom).2
  let inc := Submodule.inclusion (show (C.d (k+1) k).hom.ker ≤ (C.sc (k+1)).g.hom.ker from fun v hv => (ker k v).1 hv)
  let L := F.comp ((moduleHomologyClass (C.sc (k+1))).comp (inc.comp pr))
  have ev (z : (C.sc (k+1)).g.hom.ker) : L z.val = F (moduleHomologyClass _ z) := by
    let z' : (C.d (k+1) k).hom.ker := ⟨_,(ker k _).2 z.property⟩
    have hz := LinearMap.congr_fun hpr z'
    change F (moduleHomologyClass _ (inc (pr z.val))) = _
    apply congrArg F;apply congrArg (moduleHomologyClass _);apply Subtype.ext;exact congrArg (fun w : (C.d (k+1) k).hom.ker => w.val) hz
  refine ⟨L,?_,ev⟩
  intro w
  let z : (C.sc (k+1)).g.hom.ker := ⟨(C.d (k+2) (k+1)).hom w,(ker k _).1 (ConcreteCategory.congr_hom (C.d_comp_d _ _ _) w)⟩
  have h0 := (moduleHomologyClass_eq_zero_iff _ z).2 ((ran _ _).2 ⟨w,rfl⟩)
  exact (ev z).trans ((congrArg F h0).trans (map_zero _))
#print axioms original_integral_dual_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
