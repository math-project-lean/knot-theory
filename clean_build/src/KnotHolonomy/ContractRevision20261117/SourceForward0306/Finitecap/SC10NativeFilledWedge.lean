import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06NativeScalarWedge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC01 SC03 SC06
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "Sf" => (NativeSmooth (M:=M) I)

def smoothFirstConj (k : ℕ) (a : Sf k) : Sf k := by
  let J := Complex.conjCLE.toContinuousLinearMap
  refine ⟨fun p => J.compContinuousAlternatingMap (a.val p), ?_⟩
  intro p
  let f : (E [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ) :=
    { toFun := J.compContinuousAlternatingMap
      map_add' := fun A B => by ext v; exact J.map_add (A v) (B v)
      map_smul' := fun c A => by ext v; exact J.map_smul c (A v) }
  let L : (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ) :=
    f.mkContinuous ‖J‖ (fun A => J.norm_compContinuousAlternatingMap_le A)
  apply (L.contDiff.comp_contDiffOn (a.property p)).congr
  intro z _
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

def smoothOneWedge (k : ℕ) (a : Sf 1) (b : Sf k) : Sf (k+1) := by
  refine ⟨fun p => complexWedge₁ (E:=E) k (a.val p) (b.val p), ?_⟩
  intro p
  exact (complexWedge₁_smooth (a.property p) (b.property p)).congr
    (fun _ _ => complexWedge₁_comp (E:=E) (F:=E) _ _ _ _)

def smoothMiddleWedge (a b : Sf 2) : Sf 4 := by
  refine ⟨fun p => complexWedge₂₂ (a.val p) (b.val p), ?_⟩
  intro p
  exact (complexWedge₂₂_smooth (a.property p) (b.property p)).congr
    (fun _ _ => complexWedge₂₂_comp _ _ _)

def filledWedgeThree (p : Fin 4) : Sf p.val → Sf (3-p.val) → Sf 3 :=
  match p with
  | ⟨0,_⟩ => nativeScalarWedge I 3
  | ⟨1,_⟩ => smoothOneWedge I 2
  | ⟨2,_⟩ => fun a b => smoothOneWedge I 2 b a
  | ⟨3,_⟩ => fun a b => nativeScalarWedge I 3 b a
  | ⟨Nat.succ (Nat.succ (Nat.succ (Nat.succ j))),h⟩ => False.elim (by omega)

def filledWedgeFour (p : Fin 5) : Sf p.val → Sf (4-p.val) → Sf 4 :=
  match p with
  | ⟨0,_⟩ => nativeScalarWedge I 4
  | ⟨1,_⟩ => smoothOneWedge I 3
  | ⟨2,_⟩ => smoothMiddleWedge I
  | ⟨3,_⟩ => fun a b => -smoothOneWedge I 3 b a
  | ⟨4,_⟩ => fun a b => nativeScalarWedge I 4 b a
  | ⟨Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ j)))),h⟩ => False.elim (by omega)

#print axioms smoothFirstConj
#print axioms filledWedgeThree
#print axioms filledWedgeFour
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
