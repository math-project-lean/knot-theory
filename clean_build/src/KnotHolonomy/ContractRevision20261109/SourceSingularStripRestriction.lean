import KnotHolonomy.ContractRevision20261109.SourceSingularMembraneSplit

/-! Exact affine restriction of the same square. This identifies the ordinary
two-triangle strip of a restricted square with the literal barycentric strip
in the original square. No invariance under an unspecified reparametrization
is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Convexity
open scoped Simplicial Topology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceSingularStripRestriction
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceFreeLoopMembrane SourceFreeLoopMembraneMap SourceSingularSquareSubdivision
open SourceSingularMembraneSplit

def affineTime (a b : unitInterval) : C(unitInterval,unitInterval) where
  toFun t := ⟨(1-t.val)*a.val+t.val*b.val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1)
      (mul_nonneg t.property.1 b.property.1),by
      have ha := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr t.property.2)
      have hb := mul_le_mul_of_nonneg_left b.property.2 t.property.1
      nlinarith⟩
  continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul_const a.val).add
    (continuous_subtype_val.mul_const b.val)).subtype_mk _

@[simp] theorem affineTime_zero (a b : unitInterval) : affineTime a b 0=a := by
  apply Subtype.ext
  change (1-0)*a.val+0*b.val=a.val
  ring

@[simp] theorem affineTime_one (a b : unitInterval) : affineTime a b 1=b := by
  apply Subtype.ext
  change (1-1)*a.val+1*b.val=b.val
  ring

theorem affineTime_mem_Icc (a b : unitInterval) (hab : a≤b) (t : unitInterval) :
    a≤affineTime a b t ∧ affineTime a b t≤b := by
  change a.val≤(1-t.val)*a.val+t.val*b.val ∧ (1-t.val)*a.val+t.val*b.val≤b.val
  have h0 := t.property.1
  have h1 := t.property.2
  change a.val≤b.val at hab
  constructor <;> nlinarith

theorem simplexInterval_affineTime {ι : Type*} [Fintype ι]
    (a b : unitInterval) (s : ι → unitInterval) (p : StdSimplex ℝ ι) :
    simplexInterval (fun i => affineTime a b (s i)) p=
      affineTime a b (simplexInterval s p) := by
  apply Subtype.ext
  change (∑ i,p.weights i*((1-(s i).val)*a.val+(s i).val*b.val))=
    (1-(∑ i,p.weights i*(s i).val))*a.val+(∑ i,p.weights i*(s i).val)*b.val
  calc
    _=∑ i,(p.weights i*a.val+(p.weights i*(s i).val)*(b.val-a.val)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=(∑ i,p.weights i)*a.val+(∑ i,p.weights i*(s i).val)*(b.val-a.val) := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
    _=_ := by rw [p.total_of_fintype]; ring

def squareTimeAffine (a b : unitInterval) :
    C(unitInterval × unitInterval,unitInterval × unitInterval) :=
  ((affineTime a b).comp ContinuousMap.fst).prodMk ContinuousMap.snd

theorem simplexSquare_affineTime {ι : Type*} [Fintype ι]
    (a b : unitInterval) (v : ι → unitInterval × unitInterval) :
    simplexSquare (fun i => squareTimeAffine a b (v i))=
      (squareTimeAffine a b).comp (simplexSquare v) := by
  apply ContinuousMap.ext
  intro p
  exact Prod.ext (simplexInterval_affineTime a b (fun i => (v i).1) p) rfl

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem vertexSimplex_affineTime (H : C(unitInterval × unitInterval,X))
    (a b : unitInterval) {n : ℕ} (v : Fin (n+1) → unitInterval × unitInterval) :
    vertexSimplex (H.comp (squareTimeAffine a b)) v=
      vertexSimplex H (fun i => squareTimeAffine a b (v i)) := by
  unfold vertexSimplex
  rw [simplexSquare_affineTime]
  rfl

theorem vertexStrip_affineTime (H : C(unitInterval × unitInterval,X))
    (a b : unitInterval) :
    vertexStrip (H.comp (squareTimeAffine a b)) 0 1=vertexStrip H a b := by
  unfold vertexStrip
  rw [vertexSimplex_affineTime,vertexSimplex_affineTime]
  have h0 : (fun i : Fin 3 => squareTimeAffine a b (![((0:unitInterval),0),(1,0),(1,1)] i))=
      ![(a,0),(b,0),(b,1)] := by
    funext i
    fin_cases i <;> simp [squareTimeAffine]
  have h1 : (fun i : Fin 3 => squareTimeAffine a b (![((0:unitInterval),0),(0,1),(1,1)] i))=
      ![(a,0),(a,1),(b,1)] := by
    funext i
    fin_cases i <;> simp [squareTimeAffine]
  rw [h0,h1]

theorem vertexSimplex_map (f : C(X,Y)) (H : C(unitInterval × unitInterval,X))
    {n : ℕ} (v : Fin (n+1) → unitInterval × unitInterval) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (vertexSimplex H v)=
      vertexSimplex (f.comp H) v := rfl

theorem vertexStrip_map (f : C(X,Y)) (H : C(unitInterval × unitInterval,X))
    (a b : unitInterval) :
    vertexStrip H a b ≫ (chainMap f).f 2=vertexStrip (f.comp H) a b := by
  rw [vertexStrip,Preadditive.sub_comp]
  simp only [chainMap,SSet.ι_chainComplexMap_f,vertexSimplex_map,vertexStrip]

#print axioms simplexInterval_affineTime
#print axioms vertexStrip_affineTime
#print axioms vertexStrip_map
end KnotHolonomy.ContractRevision20261109.SourceSingularStripRestriction
