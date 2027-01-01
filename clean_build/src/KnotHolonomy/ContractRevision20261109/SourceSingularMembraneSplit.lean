import KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision

/-! The exact lower/upper strips of the same actual square and the actual
three-chain relating their sum to the original membrane. Adjacent split
membranes give the same original singular H2 class, not merely a formal
new cycle. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Convexity
open scoped Simplicial Topology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceSingularMembraneSplit
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open SourceFreeLoopMembrane SourceSingularSquareSubdivision
variable {X : Type u} [TopologicalSpace X]

theorem vertexSimplex_triangle_face_zero (H : C(unitInterval × unitInterval,X))
    (a b c : unitInterval × unitInterval) :
    (singularSet X).δ 0 (vertexSimplex H ![a,b,c])=vertexSimplex H ![b,c] := by
  rw [vertexSimplex_face]
  rfl

theorem vertexSimplex_triangle_face_one (H : C(unitInterval × unitInterval,X))
    (a b c : unitInterval × unitInterval) :
    (singularSet X).δ 1 (vertexSimplex H ![a,b,c])=vertexSimplex H ![a,c] := by
  rw [vertexSimplex_face]
  rfl

theorem vertexSimplex_triangle_face_two (H : C(unitInterval × unitInterval,X))
    (a b c : unitInterval × unitInterval) :
    (singularSet X).δ 2 (vertexSimplex H ![a,b,c])=vertexSimplex H ![a,b] := by
  rw [vertexSimplex_face]
  rfl

def squareLevelLoop (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (a : unitInterval) : Path (H (a,0)) (H (a,0)) where
  toFun t := H (a,t)
  continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := (hside a).symm

theorem simplexSquare_level (a : unitInterval) (p : StdSimplex ℝ (Fin 2)) :
    simplexSquare ![(a,(0:unitInterval)),(a,1)] p=(a,oneSimplexHomeomorph p) := by
  apply Prod.ext <;> apply Subtype.ext
  · change (∑ i : Fin 2,p.weights i*a.val)=a.val
    rw [←Finset.sum_mul,p.total_of_fintype,one_mul]
  · change (∑ i : Fin 2,p.weights i*(![0,1] i : ℝ))=(oneSimplexHomeomorph p).val
    simp [Fin.sum_univ_two,oneSimplexHomeomorph,StdSimplex.homeomorphI_apply_coe]

theorem vertexSimplex_level (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (a : unitInterval) :
    vertexSimplex H ![(a,(0:unitInterval)),(a,1)]=pathSimplex (squareLevelLoop H hside a) := by
  unfold vertexSimplex pathSimplex
  congr 1
  ext p
  exact congrArg H (simplexSquare_level a p)

theorem vertexSimplex_side_edge (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (a b : unitInterval) :
    vertexSimplex H ![(a,(0:unitInterval)),(b,0)]=vertexSimplex H ![(a,(1:unitInterval)),(b,1)] := by
  unfold vertexSimplex
  congr 1
  ext p
  let t := simplexInterval ![a,b] p
  have h0 : simplexSquare ![(a,(0:unitInterval)),(b,0)] p=(t,0) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (∑ i : Fin 2,p.weights i*(0:ℝ))=0
      simp
  have h1 : simplexSquare ![(a,(1:unitInterval)),(b,1)] p=(t,1) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (∑ i : Fin 2,p.weights i*(1:ℝ))=1
      simpa only [mul_one] using p.total_of_fintype
  change H (simplexSquare _ p)=H (simplexSquare _ p)
  rw [h0,h1]
  exact hside t

theorem vertexStrip_boundary (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (a b : unitInterval) :
    vertexStrip H a b ≫ (chainComplexQ X).d 2 1=
      pathChain (squareLevelLoop H hside b)-pathChain (squareLevelLoop H hside a) := by
  rw [vertexStrip,Preadditive.sub_comp,SSet.ιChainComplex_d,SSet.ιChainComplex_d]
  simp [Fin.sum_univ_three,vertexSimplex_triangle_face_zero,vertexSimplex_triangle_face_one,
    vertexSimplex_triangle_face_two,vertexSimplex_level H hside,
    vertexSimplex_side_edge H hside,pathChain]
  abel

def splitMembrane (H : C(unitInterval × unitInterval,X)) (e : X) (a : unitInterval) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).X 2 :=
  vertexStrip H 0 a+vertexStrip H a 1+
    (singularSet X).ιChainComplex (constantSimplex 2 e)

theorem splitMembrane_sub_original (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (e : X) (a : unitInterval) :
    splitMembrane H e a-freeLoopMembrane H e=
      squareSubdivisionChain H a ≫ (chainComplexQ X).d 3 2 := by
  rw [squareSubdivisionChain_boundary H hside,vertexStrip_full]
  unfold splitMembrane freeLoopMembrane
  abel

def splitMembraneDifference (H K : C(unitInterval × unitInterval,X)) (e f : X)
    (a : unitInterval) : rationalCoefficient.{u} ⟶ (chainComplexQ X).X 2 :=
  splitMembrane K f a-splitMembrane H e a

theorem splitMembraneDifference_sub_original (H K : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (kside : ∀ t,K (t,0)=K (t,1))
    (e f : X) (a : unitInterval) :
    splitMembraneDifference H K e f a-freeMembraneDifference H K e f=
      (squareSubdivisionChain K a-squareSubdivisionChain H a) ≫ (chainComplexQ X).d 3 2 := by
  rw [Preadditive.sub_comp,←splitMembrane_sub_original K kside f a,
    ←splitMembrane_sub_original H hside e a]
  unfold splitMembraneDifference freeMembraneDifference
  abel

theorem splitMembraneDifference_cycle
    (H K : C(unitInterval × unitInterval,X)) (e f : X) {b : X} (γ : Path b b)
    (hzero : ∀ t,H (0,t)=e) (hone : ∀ t,H (1,t)=γ t) (hside : ∀ t,H (t,0)=H (t,1))
    (kzero : ∀ t,K (0,t)=f) (kone : ∀ t,K (1,t)=γ t) (kside : ∀ t,K (t,0)=K (t,1))
    (a : unitInterval) :
    splitMembraneDifference H K e f a ≫ (chainComplexQ X).d 2 1=0 := by
  have h := splitMembraneDifference_sub_original H K hside kside e f a
  have hd := congrArg (fun q => q ≫ (chainComplexQ X).d 2 1) h
  rw [Preadditive.sub_comp,freeMembraneDifference_cycle H K e f γ hzero hone hside kzero kone kside,
    sub_zero,Category.assoc,HomologicalComplex.d_comp_d] at hd
  simpa using hd

def splitMembraneDifferenceCycle
    (H K : C(unitInterval × unitInterval,X)) (e f : X) {b : X} (γ : Path b b)
    (hzero : ∀ t,H (0,t)=e) (hone : ∀ t,H (1,t)=γ t) (hside : ∀ t,H (t,0)=H (t,1))
    (kzero : ∀ t,K (0,t)=f) (kone : ∀ t,K (1,t)=γ t) (kside : ∀ t,K (t,0)=K (t,1))
    (a : unitInterval) : rationalCoefficient.{u} ⟶ (chainComplexQ X).cycles 2 :=
  (chainComplexQ X).liftCycles (splitMembraneDifference H K e f a) 1 (by simp)
    (splitMembraneDifference_cycle H K e f γ hzero hone hside kzero kone kside a)

theorem homology_eq_of_cycle_difference_boundary
    (k l : rationalCoefficient.{u} ⟶ (chainComplexQ X).cycles 2)
    (W : rationalCoefficient.{u} ⟶ (chainComplexQ X).X 3)
    (h : k ≫ (chainComplexQ X).iCycles 2-l ≫ (chainComplexQ X).iCycles 2=
      W ≫ (chainComplexQ X).d 3 2) :
    k ≫ (chainComplexQ X).homologyπ 2=l ≫ (chainComplexQ X).homologyπ 2 := by
  let q := k ≫ (chainComplexQ X).iCycles 2-l ≫ (chainComplexQ X).iCycles 2
  have hd : q ≫ (chainComplexQ X).d 2 1=0 := by
    simp [q,Preadditive.sub_comp,Category.assoc]
  have he : k-l=(chainComplexQ X).liftCycles q 1 (by simp) hd := by
    apply (cancel_mono ((chainComplexQ X).iCycles 2)).mp
    simp [q,Preadditive.sub_comp]
  have hz := HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary
    (chainComplexQ X) q 1 (by simp) W h
  rw [←he,Preadditive.sub_comp] at hz
  exact sub_eq_zero.mp hz

theorem splitMembraneDifference_homology
    (H K : C(unitInterval × unitInterval,X)) (e f : X) {b : X} (γ : Path b b)
    (hzero : ∀ t,H (0,t)=e) (hone : ∀ t,H (1,t)=γ t) (hside : ∀ t,H (t,0)=H (t,1))
    (kzero : ∀ t,K (0,t)=f) (kone : ∀ t,K (1,t)=γ t) (kside : ∀ t,K (t,0)=K (t,1))
    (a : unitInterval) :
    splitMembraneDifferenceCycle H K e f γ hzero hone hside kzero kone kside a ≫
      (chainComplexQ X).homologyπ 2=
      freeMembraneDifferenceClassMap H K e f γ hzero hone hside kzero kone kside := by
  apply homology_eq_of_cycle_difference_boundary _ _
    (squareSubdivisionChain K a-squareSubdivisionChain H a)
  simp only [splitMembraneDifferenceCycle,HomologicalComplex.liftCycles_i,
    freeMembraneDifferenceCycle_iCycles]
  exact splitMembraneDifference_sub_original H K hside kside e f a

#print axioms vertexStrip_boundary
#print axioms splitMembraneDifference_homology
end KnotHolonomy.ContractRevision20261109.SourceSingularMembraneSplit
