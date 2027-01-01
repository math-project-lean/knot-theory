import P029PairConnecting

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029PairConnecting
open SC01 SC20Actual P022Homological

variable {P Q : SSetPair.{0}} (f : P ⟶ Q)

theorem restriction_natural (q : ℕ) (a : Cochains (rightChains Q) q) :
    restriction P q (cochainMap (SSet.chainComplexMap f.right rationalCoeff) q a)=
      cochainMap (SSet.chainComplexMap f.left rationalCoeff) q (restriction Q q a) := by
  let T := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  have hw := congrArg T.map f.w
  simp only [Functor.map_comp] at hw
  have hc := congrArg (fun g => g.f q) hw
  simp only [HomologicalComplex.comp_f] at hc
  change (SSet.chainComplexMap f.left rationalCoeff).f q ≫
      (SSet.chainComplexMap Q.hom rationalCoeff).f q =
    (SSet.chainComplexMap P.hom rationalCoeff).f q ≫
      (SSet.chainComplexMap f.right rationalCoeff).f q at hc
  change (SSet.chainComplexMap P.hom rationalCoeff).f q ≫
      ((SSet.chainComplexMap f.right rationalCoeff).f q ≫ a)=
    (SSet.chainComplexMap f.left rationalCoeff).f q ≫
      ((SSet.chainComplexMap Q.hom rationalCoeff).f q ≫ a)
  rw [←Category.assoc,←hc,Category.assoc]

theorem relativeForget_natural (q : ℕ) (a : Cochains (relativeChains Q) q) :
    relativeForget P q (cochainMap (SSetPair.chainComplexMap f rationalCoeff) q a)=
      cochainMap (SSet.chainComplexMap f.right rationalCoeff) q (relativeForget Q q a) := by
  have hc := congrArg (fun g => g.f q) (SSetPair.chainComplexπ_naturality rationalCoeff f)
  simp only [HomologicalComplex.comp_f] at hc
  change (P.chainComplexπ rationalCoeff).f q ≫
      ((SSetPair.chainComplexMap f rationalCoeff).f q ≫ a)=
    (SSet.chainComplexMap f.right rationalCoeff).f q ≫ ((Q.chainComplexπ rationalCoeff).f q ≫ a)
  rw [←Category.assoc,←hc,Category.assoc]

theorem cochainMap_d {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ} (g : C ⟶ D)
    (q : ℕ) (a : Cochains D q) :
    differential C q (cochainMap g q a)=cochainMap g (q+1) (differential D q a) :=
  LinearMap.congr_fun (cochainMap_chain g q) a

/-- Naturality of the genuine connecting homomorphism for a literal map of
original simplicial pairs. The proof uses a real extension representative,
so it is independent of the auxiliary linear section. -/
theorem connecting_natural (q : ℕ) (b : HC (leftChains Q) q) :
    connecting P q (mapH (SSet.chainComplexMap f.left rationalCoeff) q b)=
      mapH (SSetPair.chainComplexMap f rationalCoeff) (q+1) (connecting Q q b) := by
  refine Quotient.inductionOn' b ?_
  intro z
  let bp : Cycles (differential (leftChains P)) q :=
    cycleMap (differential (leftChains Q)) (differential (leftChains P))
      (cochainMap (SSet.chainComplexMap f.left rationalCoeff))
      (cochainMap_chain (SSet.chainComplexMap f.left rationalCoeff)) q z
  let a := sectionMap Q q z.val
  let r := P029Connecting.cycles (data Q) q z
  let rp : Cycles (differential (relativeChains P)) (q+1) :=
    cycleMap (differential (relativeChains Q)) (differential (relativeChains P))
      (cochainMap (SSetPair.chainComplexMap f rationalCoeff))
      (cochainMap_chain (SSetPair.chainComplexMap f rationalCoeff)) (q+1) r
  have ha : restriction P q (cochainMap (SSet.chainComplexMap f.right rationalCoeff) q a)=bp.val := by
    rw [restriction_natural]
    change cochainMap (SSet.chainComplexMap f.left rationalCoeff) q (restriction Q q a)=
      cochainMap (SSet.chainComplexMap f.left rationalCoeff) q z.val
    congr 1
    exact P029Connecting.project_section (data Q) q z.val
  have hr : relativeForget P (q+1) rp.val=
      differential (rightChains P) q (cochainMap (SSet.chainComplexMap f.right rationalCoeff) q a) := by
    change relativeForget P (q+1)
        (cochainMap (SSetPair.chainComplexMap f rationalCoeff) (q+1) r.val)=_
    rw [relativeForget_natural,cochainMap_d]
    congr 1
    exact P029Connecting.cycles_inclusion (data Q) q z
  exact connecting_mk_of_lift P q bp
    (cochainMap (SSet.chainComplexMap f.right rationalCoeff) q a) ha rp hr

/-- The same genuine pair connecting map in the categorical cohomology
objects used by the original AD06 ordinary comparison. -/
def categorical (P : SSetPair.{0}) (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (leftChains P)).homology q →ₗ[ℂ]
      (coefficientDualComplex ℂ complexCoeff (relativeChains P)).homology (q+1) :=
  (P029Categorical.cohomologyEquiv (coefficientDualComplex ℂ complexCoeff (relativeChains P)) (q+1)).toLinearMap.comp
    ((connecting P q).comp
      (P029Categorical.cohomologyEquiv (coefficientDualComplex ℂ complexCoeff (leftChains P)) q).symm.toLinearMap)

theorem categorical_mk (P : SSetPair.{0}) (q : ℕ) (b : HC (leftChains P) q) :
    categorical P q (P029Categorical.cohomologyEquiv (coefficientDualComplex ℂ complexCoeff (leftChains P)) q b)=
      P029Categorical.cohomologyEquiv (coefficientDualComplex ℂ complexCoeff (relativeChains P)) (q+1)
        (connecting P q b) := by
  exact congrArg (fun z => P029Categorical.cohomologyEquiv
    (coefficientDualComplex ℂ complexCoeff (relativeChains P)) (q+1) (connecting P q z))
    ((P029Categorical.cohomologyEquiv
      (coefficientDualComplex ℂ complexCoeff (leftChains P)) q).symm_apply_apply b)

theorem categorical_natural (q : ℕ)
    (b : (coefficientDualComplex ℂ complexCoeff (leftChains Q)).homology q) :
    categorical P q ((HomologicalComplex.homologyMap
      (coefficientDualMap ℂ complexCoeff (SSet.chainComplexMap f.left rationalCoeff)) q).hom b)=
    (HomologicalComplex.homologyMap
      (coefficientDualMap ℂ complexCoeff (SSetPair.chainComplexMap f rationalCoeff)) (q+1)).hom
      (categorical Q q b) := by
  obtain ⟨b,rfl⟩ := (P029Categorical.cohomologyEquiv
    (coefficientDualComplex ℂ complexCoeff (leftChains Q)) q).surjective b
  let EB := P029Categorical.cohomologyEquiv (coefficientDualComplex ℂ complexCoeff (leftChains P)) q
  let ER := P029Categorical.cohomologyEquiv (coefficientDualComplex ℂ complexCoeff (relativeChains P)) (q+1)
  have hb := P029Categorical.cohomologyEquiv_natural
    (coefficientDualMap ℂ complexCoeff (SSet.chainComplexMap f.left rationalCoeff)) q b
  have hr := P029Categorical.cohomologyEquiv_natural
    (coefficientDualMap ℂ complexCoeff (SSetPair.chainComplexMap f rationalCoeff)) (q+1) (connecting Q q b)
  calc
    _ = categorical P q (EB (mapH (SSet.chainComplexMap f.left rationalCoeff) q b)) :=
      congrArg (categorical P q) hb.symm
    _ = ER (connecting P q (mapH (SSet.chainComplexMap f.left rationalCoeff) q b)) :=
      categorical_mk P q _
    _ = ER (mapH (SSetPair.chainComplexMap f rationalCoeff) (q+1) (connecting Q q b)) :=
      congrArg ER (connecting_natural f q b)
    _ = _ := hr.trans (congrArg
      (HomologicalComplex.homologyMap
        (coefficientDualMap ℂ complexCoeff (SSetPair.chainComplexMap f rationalCoeff)) (q+1)).hom
      (categorical_mk Q q b).symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029PairConnecting
