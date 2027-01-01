import KnotHolonomy.ContractRevision20261109.SourceFreeLoopMembraneMap

/-!
An explicit THREE-simplex subdivision of the SAME literal singular square.
The side triangles cancel only AFTER composition with a free-loop square.
Thus time subdivision is a real chain boundary, not a reparametrization
assumption or a replacement homology class.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Convexity
open scoped Simplicial Topology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open SourceFreeLoopMembrane

def simplexInterval {ι : Type*} [Fintype ι] (a : ι → unitInterval) :
    C(StdSimplex ℝ ι,unitInterval) where
  toFun p := ⟨∑ i,p.weights i*(a i).val,
    Finset.sum_nonneg (fun i _ => mul_nonneg (p.weights_nonneg i) (a i).property.1),by
      calc
        _≤∑ i,p.weights i := Finset.sum_le_sum (fun i _ =>
          mul_le_of_le_one_right (p.weights_nonneg i) (a i).property.2)
        _=1 := p.total_of_fintype⟩
  continuous_toFun := (continuous_finset_sum Finset.univ (fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).mul_const (a i).val)).subtype_mk _

theorem simplexInterval_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → unitInterval) (f : ι → κ) (p : StdSimplex ℝ ι) :
    simplexInterval a (StdSimplex.map f p)=simplexInterval (a ∘ f) p := by
  apply Subtype.ext
  change (∑ j,(p.weights.mapDomain f) j*(a j).val)=∑ i,p.weights i*(a (f i)).val
  calc
    _=(p.weights.mapDomain f).sum (fun j m => m*(a j).val) :=
      (Finsupp.sum_fintype _ _ (fun _ => zero_mul _)).symm
    _=p.weights.sum (fun i m => m*(a (f i)).val) :=
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    _=_ := Finsupp.sum_fintype _ _ (fun _ => zero_mul _)

def simplexSquare {ι : Type*} [Fintype ι] (v : ι → unitInterval × unitInterval) :
    C(StdSimplex ℝ ι,unitInterval × unitInterval) :=
  (simplexInterval (fun i => (v i).1)).prodMk (simplexInterval (fun i => (v i).2))

theorem simplexSquare_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : κ → unitInterval × unitInterval) (f : ι → κ) (p : StdSimplex ℝ ι) :
    simplexSquare v (StdSimplex.map f p)=simplexSquare (v ∘ f) p :=
  Prod.ext (simplexInterval_map (fun i => (v i).1) f p)
    (simplexInterval_map (fun i => (v i).2) f p)

variable {X : Type u} [TopologicalSpace X]

def vertexSimplex (H : C(unitInterval × unitInterval,X)) {n : ℕ}
    (v : Fin (n+1) → unitInterval × unitInterval) : (singularSet X) _⦋n⦌ :=
  singularSimplex (H.comp (simplexSquare v))

theorem vertexSimplex_face (H : C(unitInterval × unitInterval,X)) {n : ℕ}
    (v : Fin (n+2) → unitInterval × unitInterval) (i : Fin (n+2)) :
    (singularSet X).δ i (vertexSimplex H v)=vertexSimplex H (v ∘ i.succAbove) := by
  rw [vertexSimplex,singularSimplex_face,vertexSimplex]
  congr 1
  ext p
  exact congrArg H (simplexSquare_map v i.succAbove p)

theorem vertexSimplex_face_zero (H : C(unitInterval × unitInterval,X))
    (a b c d : unitInterval × unitInterval) :
    (singularSet X).δ 0 (vertexSimplex H ![a,b,c,d])=vertexSimplex H ![b,c,d] := by
  rw [vertexSimplex_face]
  rfl

theorem vertexSimplex_face_one (H : C(unitInterval × unitInterval,X))
    (a b c d : unitInterval × unitInterval) :
    (singularSet X).δ 1 (vertexSimplex H ![a,b,c,d])=vertexSimplex H ![a,c,d] := by
  rw [vertexSimplex_face]
  rfl

theorem vertexSimplex_face_two (H : C(unitInterval × unitInterval,X))
    (a b c d : unitInterval × unitInterval) :
    (singularSet X).δ 2 (vertexSimplex H ![a,b,c,d])=vertexSimplex H ![a,b,d] := by
  rw [vertexSimplex_face]
  rfl

theorem vertexSimplex_face_three (H : C(unitInterval × unitInterval,X))
    (a b c d : unitInterval × unitInterval) :
    (singularSet X).δ 3 (vertexSimplex H ![a,b,c,d])=vertexSimplex H ![a,b,c] := by
  rw [vertexSimplex_face]
  rfl

theorem simplexSquare_A :
    simplexSquare ![((0:unitInterval),0),(0,1),(1,1)]=triangleSquareA := by
  apply ContinuousMap.ext
  intro p
  apply Prod.ext <;> apply Subtype.ext
  · change (∑ i : Fin 3,p.weights i*(![0,0,1] i : ℝ))=p.weights 2
    simp [Fin.sum_univ_three]
  · change (∑ i : Fin 3,p.weights i*(![0,1,1] i : ℝ))=p.weights 1+p.weights 2
    simp [Fin.sum_univ_three]

theorem simplexSquare_B :
    simplexSquare ![((0:unitInterval),0),(1,0),(1,1)]=triangleSquareB := by
  apply ContinuousMap.ext
  intro p
  apply Prod.ext <;> apply Subtype.ext
  · change (∑ i : Fin 3,p.weights i*(![0,1,1] i : ℝ))=p.weights 1+p.weights 2
    simp [Fin.sum_univ_three]
  · change (∑ i : Fin 3,p.weights i*(![0,0,1] i : ℝ))=p.weights 2
    simp [Fin.sum_univ_three]

def vertexStrip (H : C(unitInterval × unitInterval,X)) (a b : unitInterval) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).X 2 :=
  (singularSet X).ιChainComplex (vertexSimplex H ![(a,0),(b,0),(b,1)])-
    (singularSet X).ιChainComplex (vertexSimplex H ![(a,0),(a,1),(b,1)])

theorem vertexStrip_full (H : C(unitInterval × unitInterval,X)) :
    vertexStrip H 0 1=
      (singularSet X).ιChainComplex (freeSquareB H)-
        (singularSet X).ιChainComplex (freeSquareA H) := by
  unfold vertexStrip vertexSimplex freeSquareA freeSquareB
  rw [simplexSquare_B,simplexSquare_A]

theorem vertexSimplex_side (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (a : unitInterval) :
    vertexSimplex H ![((0:unitInterval),0),(a,0),(1,0)]=
      vertexSimplex H ![((0:unitInterval),1),(a,1),(1,1)] := by
  unfold vertexSimplex
  congr 1
  ext p
  let t := simplexInterval ![(0:unitInterval),a,1] p
  have h0 : simplexSquare ![((0:unitInterval),0),(a,0),(1,0)] p=(t,0) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (∑ i : Fin 3,p.weights i*(0:ℝ))=0
      simp
  have h1 : simplexSquare ![((0:unitInterval),1),(a,1),(1,1)] p=(t,1) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (∑ i : Fin 3,p.weights i*(1:ℝ))=1
      simpa only [mul_one] using p.total_of_fintype
  change H (simplexSquare _ p)=H (simplexSquare _ p)
  rw [h0,h1]
  exact hside t

def squareSubdivisionChain (H : C(unitInterval × unitInterval,X)) (a : unitInterval) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).X 3 :=
  (singularSet X).ιChainComplex (vertexSimplex H ![((0:unitInterval),0),(a,0),(1,0),(1,1)])-
    (singularSet X).ιChainComplex (vertexSimplex H ![((0:unitInterval),0),(a,0),(a,1),(1,1)])+
    (singularSet X).ιChainComplex (vertexSimplex H ![((0:unitInterval),0),(0,1),(a,1),(1,1)])

theorem squareSubdivisionChain_boundary (H : C(unitInterval × unitInterval,X))
    (hside : ∀ t,H (t,0)=H (t,1)) (a : unitInterval) :
    squareSubdivisionChain H a ≫ (chainComplexQ X).d 3 2=
      vertexStrip H 0 a+vertexStrip H a 1-vertexStrip H 0 1 := by
  rw [squareSubdivisionChain,Preadditive.add_comp,Preadditive.sub_comp,
    SSet.ιChainComplex_d,SSet.ιChainComplex_d,SSet.ιChainComplex_d]
  simp [Fin.sum_univ_four,vertexSimplex_face_zero,vertexSimplex_face_one,
    vertexSimplex_face_two,vertexSimplex_face_three]
  rw [vertexSimplex_side H hside a]
  simp only [vertexStrip]
  norm_num
  abel

#print axioms simplexInterval_map
#print axioms squareSubdivisionChain_boundary
end KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision
