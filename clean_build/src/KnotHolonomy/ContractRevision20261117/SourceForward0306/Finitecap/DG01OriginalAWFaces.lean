import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RelativeH2Naturality
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
def awFront (p q : ℕ) : ⦋p⦌ ⟶ ⦋p+q⦌ := SimplexCategory.mkHom
  ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => h⟩
def awBack (p q : ℕ) : ⦋q⦌ ⟶ ⦋p+q⦌ := SimplexCategory.mkHom
  ⟨fun i => ⟨p+i.val,by omega⟩,fun _ _ h => Nat.add_le_add_left h p⟩
abbrev simplex (X : TopCat.{0}) (k : ℕ) := (TopCat.toSSet.obj X).obj (Opposite.op ⦋k⦌)
def awFaces (X : TopCat.{0}) (p q : ℕ) (s : simplex X (p+q)) : simplex X p × simplex X q :=
  ((TopCat.toSSet.obj X).map (awFront p q).op s,(TopCat.toSSet.obj X).map (awBack p q).op s)
def pushSimplex {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) : simplex X k → simplex Y k :=
  (TopCat.toSSet.map f).app _
theorem awFaces_push {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ) (s : simplex X (p+q)) :
    awFaces Y p q (pushSimplex f _ s) =
      (pushSimplex f p (awFaces X p q s).1,pushSimplex f q (awFaces X p q s).2) := by
  apply Prod.ext
  · exact (ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality (awFront p q).op) s).symm
  · exact (ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality (awBack p q).op) s).symm
/-- Both the original degree-two scalar and the oriented output 2-simplex survive
the first-copy inclusion. No orientation of the second copy enters this identity. -/
theorem firstCopy_aw_generator
    (x : KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint)
    (d : KnotHolonomy.ContractRevision20261109.SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n)
    (a : simplex (doubleTop x d n hn) 2 → ℚ) (s : simplex (capTop x d n) 4) :
    let f := firstCopyTop x d n hn
    let t := awFaces (capTop x d n) 2 2 s
    let u := awFaces (doubleTop x d n hn) 2 2 (pushSimplex f 4 s)
    (a u.1,u.2) = (a (pushSimplex f 2 t.1),pushSimplex f 2 t.2) := by
  exact congrArg (fun b => (a b.1,b.2)) (awFaces_push (firstCopyTop x d n hn) 2 2 s)
#print axioms awFaces_push
#print axioms firstCopy_aw_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
