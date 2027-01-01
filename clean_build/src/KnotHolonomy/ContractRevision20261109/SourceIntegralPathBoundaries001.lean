import KnotHolonomy.ContractRevision20261109.SourceSingularProductPrism001

/-! Actual integer boundaries needed to compare the signed square edges
with a genuine positively traversed loop. Reversal is supplied by a real
two-boundary; it is never an equality of the two singular one-simplices. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
open scoped Simplicial Topology
namespace KnotHolonomy.ContractRevision20261109.SourceIntegralPathBoundaries001
open DifferentialGeometry.Topology SourceFreeLoopMembrane
open KnotHolonomy.Topology.SingularLoopClass
universe u
variable {X:Type u} [TopologicalSpace X]

def pathChainI {a b:X} (p:Path a b) : (integralSingularChains X).X 1 :=
  integralSimplexChain 1 (pathSimplex p)

theorem pathChainI_boundary {a b:X} (p:Path a b) :
    (integralSingularChains X).d 1 0 (pathChainI p)=
      integralSimplexChain 0 (constantSimplex 0 b)-integralSimplexChain 0 (constantSimplex 0 a) := by
  simp only [pathChainI,integralSimplexChain_boundary_one,pathSimplex_face_zero,pathSimplex_face_one]

theorem pathChainI_loop_cycle {a:X} (p:Path a a) :
    (integralSingularChains X).d 1 0 (pathChainI p)=0 := by
  rw [pathChainI_boundary,sub_self]

theorem constantTriangleI_boundary (a:X) :
    (integralSingularChains X).d 2 1 (integralSimplexChain 2 (constantSimplex 2 a))=
      pathChainI (Path.refl a) := by
  have hp:pathSimplex (Path.refl a)=constantSimplex 1 a := rfl
  simp only [integralSimplexChain_boundary_two,constantSimplex_face,pathChainI,hp,
    sub_self,zero_add]

def concatenateChainI {a b c:X} (p:Path a b) (q:Path b c) :
    (integralSingularChains X).X 2 := integralSimplexChain 2 (concatenationSimplex p q)

theorem concatenateChainI_boundary {a b c:X} (p:Path a b) (q:Path b c) :
    (integralSingularChains X).d 2 1 (concatenateChainI p q)=
      pathChainI q-pathChainI (p.trans q)+pathChainI p := by
  simp [concatenateChainI,integralSimplexChain_boundary_two,pathChainI]

def homotopyChainI {a:X} {p q:Path a a} (H:Path.Homotopy p q) :
    (integralSingularChains X).X 2 :=
  integralSimplexChain 2 (homotopySimplexB H)-integralSimplexChain 2 (homotopySimplexA H)

theorem homotopyChainI_boundary {a:X} {p q:Path a a} (H:Path.Homotopy p q) :
    (integralSingularChains X).d 2 1 (homotopyChainI H)=pathChainI q-pathChainI p := by
  simp only [homotopyChainI,map_sub,integralSimplexChain_boundary_two,
    homotopySimplexA_face_zero,homotopySimplexA_face_one,homotopySimplexA_face_two,
    homotopySimplexB_face_zero,homotopySimplexB_face_one,homotopySimplexB_face_two,pathChainI]
  abel

def reversalChainI {a b:X} (p:Path a b) : (integralSingularChains X).X 2 :=
  concatenateChainI p p.symm+homotopyChainI (Path.Homotopy.reflTransSymm p)+
    integralSimplexChain 2 (constantSimplex 2 a)

theorem reversalChainI_boundary {a b:X} (p:Path a b) :
    (integralSingularChains X).d 2 1 (reversalChainI p)=pathChainI p.symm+pathChainI p := by
  rw [reversalChainI,map_add,map_add,concatenateChainI_boundary,homotopyChainI_boundary,
    constantTriangleI_boundary]
  abel

def fourEdgeConcatChainI {a b c d e:X}
    (p:Path a b) (q:Path b c) (r:Path c d) (s:Path d e) :
    (integralSingularChains X).X 2 :=
  concatenateChainI p q+concatenateChainI r s+concatenateChainI (p.trans q) (r.trans s)

theorem fourEdgeConcatChainI_boundary {a b c d e:X}
    (p:Path a b) (q:Path b c) (r:Path c d) (s:Path d e) :
    (integralSingularChains X).d 2 1 (fourEdgeConcatChainI p q r s)=
      pathChainI p+pathChainI q+pathChainI r+pathChainI s-
        pathChainI ((p.trans q).trans (r.trans s)) := by
  simp only [fourEdgeConcatChainI,map_add,concatenateChainI_boundary]
  abel

theorem signedSquareI_boundary {a b c d:X}
    (bottom:Path a b) (right:Path b c) (top:Path d c) (left:Path a d) :
    (integralSingularChains X).d 2 1
      (fourEdgeConcatChainI bottom right top.symm left.symm-
        reversalChainI top-reversalChainI left)=
      pathChainI bottom+pathChainI right-pathChainI top-pathChainI left-
        pathChainI ((bottom.trans right).trans (top.symm.trans left.symm)) := by
  rw [map_sub,map_sub,fourEdgeConcatChainI_boundary,reversalChainI_boundary,reversalChainI_boundary]
  abel

theorem freeSquare_initial_path (H:C(unitInterval×unitInterval,X))
    {a b:X} (p:Path a b) (hzero:∀t,H (0,t)=p t) :
    (singularSet X).δ 2 (freeSquareA H)=pathSimplex p := by
  rw [freeSquareA,singularSimplex_face,pathSimplex]
  congr 1
  apply ContinuousMap.ext
  intro t
  change H (triangleSquareA (faceMap 2 t))=p (oneSimplexHomeomorph t)
  rw [triangleSquareA_face_two]
  exact hzero _

def freeHomotopyChainI (H:C(unitInterval×unitInterval,X)) :
    (integralSingularChains X).X 2 :=
  integralSimplexChain 2 (freeSquareB H)-integralSimplexChain 2 (freeSquareA H)

theorem freeHomotopyChainI_boundary (H:C(unitInterval×unitInterval,X))
    {a b:X} (p:Path a a) (q:Path b b)
    (hzero:∀t,H (0,t)=p t) (hone:∀t,H (1,t)=q t) (hside:∀t,H (t,0)=H (t,1)) :
    (integralSingularChains X).d 2 1 (freeHomotopyChainI H)=pathChainI q-pathChainI p := by
  rw [freeHomotopyChainI,map_sub,integralSimplexChain_boundary_two,integralSimplexChain_boundary_two,
    freeSquare_final H q hone,freeSquare_initial_path H p hzero,
    freeSquare_shared_diagonal,freeSquare_shared_side H hside]
  change _=integralSimplexChain 1 (pathSimplex q)-integralSimplexChain 1 (pathSimplex p)
  abel

#print axioms signedSquareI_boundary
#print axioms freeHomotopyChainI_boundary
end KnotHolonomy.ContractRevision20261109.SourceIntegralPathBoundaries001
